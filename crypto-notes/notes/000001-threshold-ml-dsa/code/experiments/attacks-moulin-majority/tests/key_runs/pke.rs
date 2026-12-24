//! K-PKE.Decrypt of FIPS 203 for ML-KEM-1024, by which a receiver reads the coins of a ciphertext.
const Q: i32 = 3_329;

fn power(e: usize) -> i32 {
    (0..e).fold(1, |x, _| x * 17 % Q)
}

fn reversed(i: usize) -> usize {
    (i as u8).reverse_bits() as usize >> 1
}

fn read(bytes: &[u8], bits: usize) -> Vec<i32> {
    let bit = |n: usize| i32::from(bytes[n / 8] >> (n % 8) & 1);
    (0..8 * bytes.len() / bits).map(|i| (0..bits).map(|j| bit(bits * i + j) << j).sum()).collect()
}

fn spread(bytes: &[u8], bits: usize) -> Vec<i32> {
    read(bytes, bits).iter().map(|y| (y * Q + (1 << (bits - 1))) >> bits).collect()
}

/// The transform and its inverse, by their definition on the even and the odd coefficients.
fn transform(f: &[i32], inverse: bool) -> Vec<i32> {
    let powers = Vec::from_iter((0..256).map(power));
    let weight = |i: usize, j: usize| match inverse {
        false => powers[(2 * reversed(i) + 1) * j % 256],
        true => powers[(256 - (2 * reversed(j) + 1) * i % 256) % 256] * 3_303 % Q,
    };
    (0..256).map(|n| (0..128).fold(0, |sum, j| (sum + weight(n / 2, j) * f[2 * j + n % 2]) % Q)).collect()
}

/// The 32 bytes inside a ciphertext, under the key of this seed.
pub fn coins(seed: &[u8; 64], ciphertext: &[u8]) -> [u8; 32] {
    let (key, mut sum) = (read(&kem::expanded_key(kem::Set::MlKem1024, seed)[..1_536], 12), vec![0; 256]);
    for k in 0..4 {
        let (s, u) = (&key[256 * k..], transform(&spread(&ciphertext[352 * k..352 * (k + 1)], 11), false));
        for i in 0..128 {
            let (a, b, c, d) = (s[2 * i], s[2 * i + 1], u[2 * i], u[2 * i + 1]);
            sum[2 * i] = (sum[2 * i] + a * c + b * d % Q * power(2 * reversed(i) + 1)) % Q;
            sum[2 * i + 1] = (sum[2 * i + 1] + a * d + b * c) % Q;
        }
    }
    let (v, su, mut out) = (spread(&ciphertext[1_408..], 5), transform(&sum, true), [0; 32]);
    for n in 0..256 {
        let w = (v[n] - su[n]).rem_euclid(Q);
        out[n / 8] |= u8::from(w > Q / 4 && w <= 3 * Q / 4) << (n % 8);
    }
    out
}
