//! The holder of a key of ML-KEM-1024 reads the coin m of a ciphertext, by K-PKE.Decrypt (FIPS 203, Algorithm 15).
const Q: i64 = 3329;

/// 256 values of d bits.
fn values(b: &[u8], d: usize) -> Vec<i64> {
    (0..256)
        .map(|i| (0..d).map(|x| i64::from(b[(d * i + x) / 8] >> ((d * i + x) % 8) & 1) << x).sum())
        .collect()
}
fn decompressed(b: &[u8], d: usize) -> Vec<i64> {
    values(b, d).iter().map(|y| (Q * y + (1 << (d - 1))) >> d).collect()
}
/// The inverse transform by its definition: 17 has the order 256, and 3303 is the inverse of 128.
fn inverse(hat: &[i64]) -> Vec<i64> {
    let powers: Vec<i64> = std::iter::successors(Some(1), |x| Some(x * 17 % Q)).take(256).collect();
    let root = |i: usize, j: usize| {
        powers[(256 - (2 * usize::from((i as u8).reverse_bits() >> 1) + 1) * j % 256) % 256]
    };
    (0..256)
        .map(|c| (0..128).map(|i| hat[2 * i + c % 2] * root(i, c / 2)).sum::<i64>() % Q * 3303 % Q)
        .collect()
}
/// The coin under the key of the seed d || z.
pub fn coin(dz: &[u8; 64], ct: &[u8]) -> [u8; 32] {
    let (dk, mut w) = (kem::expanded_key(kem::Set::MlKem1024, dz), decompressed(&ct[1408..], 5));
    for k in 0..4 {
        let (s, u) = (inverse(&values(&dk[384 * k..], 12)), decompressed(&ct[352 * k..], 11));
        for i in 0..256 {
            (0..256).for_each(|j| w[(i + j) % 256] -= if i + j < 256 { 1 } else { -1 } * s[i] * u[j]);
        }
    }
    let bit = |x: i64| ((4 * x.rem_euclid(Q) + Q) / (2 * Q) % 2) as u8;
    std::array::from_fn(|b| (0..8).map(|x| bit(w[8 * b + x]) << x).sum())
}
