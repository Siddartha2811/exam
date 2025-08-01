// shamir.js - Cryptographically correct Shamir Secret Sharing Recovery
// Uses BigInt for large number handling and proper finite field arithmetic

const fs = require('fs');

/**
 * Computes modular multiplicative inverse using Extended Euclidean Algorithm with BigInt
 * @param {BigInt} a - Value to invert
 * @param {BigInt} p - Prime modulus
 * @returns {BigInt} - Inverse of a mod p
 */
function modInverse(a, p) {
    // Ensure a is positive and within the field
    a = ((a % p) + p) % p;
    
    if (a === 0n) {
        throw new Error("Cannot compute inverse of zero in finite field");
    }
    
    // Extended Euclidean Algorithm for BigInt
    let t = 0n, newT = 1n;
    let r = p, newR = a;
    
    while (newR !== 0n) {
        const quotient = r / newR;
        [t, newT] = [newT, t - quotient * newT];
        [r, newR] = [newR, r - quotient * newR];
    }
    
    // If r > 1, a is not invertible
    if (r > 1n) {
        throw new Error("Value is not invertible in this field");
    }
    
    // Ensure positive result
    return ((t % p) + p) % p;
}

/**
 * Decodes a string value from a given base to a BigInt
 * Handles arbitrarily large numbers without precision loss
 * @param {string} value - The value string
 * @param {string|number} base - Numeric base (2-36)
 * @returns {BigInt} - The decoded BigInt value
 */
function decodeValueToBigInt(value, base) {
    const baseNum = parseInt(base, 10);
    if (isNaN(baseNum) || baseNum < 2 || baseNum > 36) {
        throw new Error(`Invalid base: ${base}`);
    }
    
    let result = 0n;
    const baseBigInt = BigInt(baseNum);
    
    // Process each character in the value string
    for (let i = 0; i < value.length; i++) {
        const char = value[i].toLowerCase();
        let digit;
        
        if (char >= '0' && char <= '9') {
            digit = BigInt(char);
        } else if (char >= 'a' && char <= 'z') {
            digit = BigInt(10 + (char.charCodeAt(0) - 'a'.charCodeAt(0)));
        } else {
            throw new Error(`Invalid character '${char}' in value string`);
        }
        
        if (digit >= baseBigInt) {
            throw new Error(`Digit '${char}' exceeds base ${baseNum} limit`);
        }
        
        result = result * baseBigInt + digit;
    }
    
    return result;
}

/**
 * Performs Lagrange interpolation in finite field GF(p) using BigInt
 * @param {Array} points - Array of {x, y} points (y as BigInt)
 * @param {BigInt} p - Prime modulus
 * @returns {BigInt} - The interpolated value at x = 0 (the secret)
 */
function lagrangeInterpolateGF(points, p) {
    let total = 0n;
    
    for (let j = 0; j < points.length; j++) {
        const { x: xj, y: yj } = points[j];
        let numerator = 1n;  // ∏(0 - x_m) for m≠j
        let denominator = 1n;  // ∏(x_j - x_m) for m≠j
        
        for (let m = 0; m < points.length; m++) {
            if (m === j) continue;
            const { x: xm } = points[m];
            
            // Calculate (0 - xm) mod p and multiply to numerator
            const termNumerator = ((0n - BigInt(xm)) % p + p) % p;
            numerator = (numerator * termNumerator) % p;
            
            // Calculate (xj - xm) mod p and multiply to denominator
            const termDenominator = ((BigInt(xj) - BigInt(xm)) % p + p) % p;
            denominator = (denominator * termDenominator) % p;
        }
        
        // L_j(0) = numerator * denominator^(-1) mod p
        const denominatorInv = modInverse(denominator, p);
        const lj = (numerator * denominatorInv) % p;
        
        // Add y_j * L_j(0) to the total
        total = (total + yj * lj) % p;
    }
    
    // Ensure positive result within the field
    return ((total % p) + p) % p;
}

/**
 * Main function to recover the secret from a Shamir shares JSON file.
 * @param {string} filename - Path to the input JSON file
 */
function recoverSecret(filename) {
    let data;
    try {
        const fileContent = fs.readFileSync(filename, 'utf8');
        data = JSON.parse(fileContent);
    } catch (err) {
        if (err.code === 'ENOENT') {
            console.error(`Error: File '${filename}' not found.`);
        } else if (err instanceof SyntaxError) {
            console.error(`Error: Invalid JSON in file '${filename}'.`);
        } else {
            console.error(`Error reading file: ${err.message}`);
        }
        process.exit(1);
    }

    // Extract metadata
    const n = parseInt(data.keys?.n, 10);
    const k = parseInt(data.keys?.k, 10);

    if (isNaN(n) || isNaN(k)) {
        console.error("Error: 'keys.n' and 'keys.k' must be present and numeric.");
        process.exit(1);
    }

    // Collect and decode shares
    const shares = [];

    for (const [key, entry] of Object.entries(data)) {
        // Skip the 'keys' metadata
        if (key === 'keys') continue;

        const x = parseInt(key, 10);
        const { base, value } = entry;

        if (typeof base === 'undefined' || typeof value === 'undefined') {
            console.warn(`Warning: Invalid entry for key ${key}, missing base or value. Skipping.`);
            continue;
        }

        if (isNaN(x)) {
            console.warn(`Warning: Invalid key '${key}', must be an integer. Skipping.`);
            continue;
        }

        try {
            const y = decodeValueToBigInt(value.trim(), base);
            shares.push({ x, y });
        } catch (err) {
            console.warn(`Warning: Failed to decode value '${value}' in base '${base}' for key ${key}: ${err.message}`);
            continue;
        }
    }

    // Check if we have at least k shares
    if (shares.length < k) {
        console.error(`Error: Not enough valid shares. Required: ${k}, Found: ${shares.length}`);
        process.exit(1);
    }

    // Sort shares by x and take the first k (required for deterministic behavior)
    shares.sort((a, b) => a.x - b.x);
    const selectedShares = shares.slice(0, k);
    
    // Select an appropriate prime field - large enough for all values
    // For this problem, we need a prime larger than all x and y values
    // Using 2^89 - 1 (a known Mersenne prime: 618970019642690137449562111)
    const p = 618970019642690137449562111n;
    
    // Verify p is larger than all values
    let maxValue = 0n;
    for (const { x, y } of selectedShares) {
        maxValue = (maxValue > BigInt(x)) ? maxValue : BigInt(x);
        maxValue = (maxValue > y) ? maxValue : y;
    }
    
    if (p <= maxValue) {
        console.error(`Error: Selected prime ${p} is not large enough. Need prime > ${maxValue}.`);
        process.exit(1);
    }

    // Recover the secret using Lagrange interpolation at x = 0 in GF(p)
    const secret = lagrangeInterpolateGF(selectedShares, p);
    console.log(secret.toString());
}

/**
 * Helper function to find maximum of BigInt values
 */
function maxBigInt(...values) {
    return values.reduce((max, val) => (val > max ? val : max), 0n);
}

// === Main Execution ===
// Allow optional filename argument, default to 'input.json'
const filename = process.argv[2] || 'input.json';
recoverSecret(filename);