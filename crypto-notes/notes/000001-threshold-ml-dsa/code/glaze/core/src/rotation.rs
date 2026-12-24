//! The random rotation of the latent: the toss's seed for a party and an attempt expands into Gaussian vectors of
//! lengths 257, 256, ..., 1, each rounded to 2^-28 and drawn again while its norm is below half the square root of its
//! length. Vector t, with s_t the sign of its first rounded entry and r_t its rounded norm, names the reflection H_t in
//! the integer vector v_t = x_t + s_t r_t e_1 on coordinates t..256. Then O = H_0 H_1 ... H_256 diag(-s_0, ..., -s_256),
//! which is Haar for exact Gaussians (Stewart 1980). A reflection in an integer vector is exactly orthogonal.
use crate::draw::Draw;
use crate::fixed;
use crate::quick;

/// The dimension of the latent.
pub const DIM: usize = 257;
/// Bits after the point of the Gaussian entries.
const ENTRY_BITS: u32 = 28;
/// Bits after the point of the rounded matrix.
pub const ROTATION_BITS: u32 = 14;

/// The reflections of one rotation.
pub struct Rotation {
    /// v_t on coordinates t..256, for t = 0..256.
    vectors: Vec<Vec<i64>>,
    /// <v_t, v_t>.
    squares: Vec<i128>,
    /// s_t.
    signs: Vec<i8>,
    /// The inputs of the hash that dithers the last rounding: toss seed, party and attempt.
    name: Vec<u8>,
}

impl Rotation {
    /// Expands the rotation of a party and an attempt from the toss's seed.
    pub fn expand(seed: &[u8], party: usize, attempt: usize) -> Rotation {
        let mut name = Vec::with_capacity(seed.len() + 24);
        for part in [seed, &(party as u64).to_le_bytes(), &(attempt as u64).to_le_bytes()] {
            name.extend_from_slice(&(part.len() as u64).to_le_bytes());
            name.extend_from_slice(part);
        }
        let mut d = Draw::new(
            "glaze/rotation",
            &[seed, &(party as u64).to_le_bytes(), &(attempt as u64).to_le_bytes()],
        );
        let mut vectors = Vec::with_capacity(DIM);
        let mut squares = Vec::with_capacity(DIM);
        let mut signs = Vec::with_capacity(DIM);
        let scale = 1i128 << ENTRY_BITS;
        for t in 0..DIM {
            let m = DIM - t;
            let x: Vec<i64> = loop {
                let mut x = Vec::with_capacity(m + 1);
                let mut norm2: i128 = 0;
                while x.len() < m {
                    let (a, b) = quick::pair(&mut d);
                    for g in [a, b] {
                        // Round to the nearest multiple of 2^-28.
                        let v = (g + (1i128 << (quick::BITS - ENTRY_BITS - 1))) >> (quick::BITS - ENTRY_BITS);
                        if x.len() < m {
                            norm2 += v * v;
                            x.push(v as i64);
                        }
                    }
                }
                // Keep the vector unless its norm is below sqrt(m) / 2.
                if 4 * norm2 >= (m as i128) * scale * scale {
                    break x;
                }
            };
            let s: i8 = if x[0] >= 0 { 1 } else { -1 };
            let mut n2: u128 = 0;
            for i in 0..m {
                n2 += (x[i] as i128 * x[i] as i128) as u128;
            }
            // The norm rounded to the nearest integer: floor(sqrt(n2) + 1/2) = floor(sqrt(4 n2) + 1) / 2.
            let r = (4 * n2).isqrt().div_ceil(2);
            let mut v = x;
            v[0] += s as i64 * r as i64;
            let mut sq: i128 = 0;
            for i in 0..m {
                sq += v[i] as i128 * v[i] as i128;
            }
            vectors.push(v);
            squares.push(sq);
            signs.push(s);
        }
        Rotation { vectors, squares, signs, name }
    }

    /// The vector v_t. Its first entry has the sign s_t.
    pub fn reflection(&self, t: usize) -> &[i64] {
        &self.vectors[t]
    }

    /// O y for a vector y with 80 bits after the point and norm at most 1, at the same precision: each reflection takes
    /// its coefficient to 40 bits more and rounds each entry once.
    pub fn apply(&self, y: &[i128]) -> Vec<i128> {
        debug_assert!(y.len() == DIM);
        let mut z = Vec::with_capacity(DIM);
        for i in 0..DIM {
            z.push(fixed::times(y[i], -(self.signs[i] as i128)));
        }
        for t in (0..DIM).rev() {
            let v = &self.vectors[t];
            // |v| < 2^36 and |z| < 2^81 in Euclidean norm, so |dot| < 2^117 and |alpha v_i| <= 2^41 |z| < 2^122.
            let mut dot: i128 = 0;
            for i in 0..v.len() {
                dot += fixed::times(v[i] as i128, z[t + i]);
            }
            // alpha = 2 <v, z> / <v, v>, with 40 more bits after the point than z.
            let alpha = fixed::mul_div(2 * dot, 1i128 << 40, self.squares[t]);
            for i in 0..v.len() {
                z[t + i] -= (fixed::times(alpha, v[i] as i128) + (1i128 << 39)) >> 40;
            }
        }
        z
    }

    /// The rounded matrix: entry (i, j) is 2^14 O_ij under a dithered rounding, by this fixed integer program, which applies the
    /// reflections in v_t / 2^3 (rounded to the nearest) to the columns of the identity with 40 bits after the point. Row-major.
    pub fn rounded(&self) -> Vec<i16> {
        const B: u32 = 40;
        const DOWN: u32 = 3;
        // Column j of O is -s_j H_0 ... H_j e_j, since H_t for t > j keeps e_j. Columns are kept contiguous.
        let mut cols = vec![[0i64; DIM]; DIM];
        for j in 0..DIM {
            cols[j][j] = -(self.signs[j] as i64) << B;
        }
        for t in (0..DIM).rev() {
            let len = DIM - t;
            let mut v = [0i64; DIM];
            let mut sq: i128 = 0;
            for i in 0..len {
                v[i] = (self.vectors[t][i] + (1 << (DOWN - 1))) >> DOWN;
                sq += v[i] as i128 * v[i] as i128;
            }
            if sq == 0 {
                continue;
            }
            for j in t..DIM {
                let col = &mut cols[j][t..];
                let mut dot: i128 = 0;
                for i in 0..len {
                    dot += v[i] as i128 * col[i] as i128;
                }
                let alpha = ((2 * dot) << 20) / sq;
                let alpha = alpha as i64;
                for i in 0..len {
                    col[i] -= (alpha * v[i] + (1 << 19)) >> 20;
                }
            }
        }
        // The last rounding is dithered: u_ij uniform in [0, 2^26), 4 bytes little-endian mod 2^26 each, row by row, so
        // that its errors are independent with mean zero given O.
        let mut d = Draw::new("glaze/rotation-round", &[&self.name]);
        let mut out = vec![0i16; DIM * DIM];
        let mut b4 = [0u8; 4];
        for i in 0..DIM {
            for j in 0..DIM {
                d.fill(&mut b4);
                let u = (u32::from_le_bytes(b4) & ((1 << (B - ROTATION_BITS)) - 1)) as i64;
                out[i * DIM + j] = ((cols[j][i] + u) >> (B - ROTATION_BITS)) as i16;
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::latent;
    use crate::latent::BITS;

    const ONE: i128 = 1 << BITS;

    #[test]
    fn rotation_is_orthogonal_and_matches_its_rounding() {
        let rot = Rotation::expand(&[7u8; 32], 0, 0);
        let mut d = Draw::new("glaze/test", &[b"rotation"]);
        let y = latent::fix(&mut d).direction.clone();
        let z = rot.apply(&y);
        let (ny, nz) = (fixed::norm(&y), fixed::norm(&z));
        assert!(ny.abs_diff(nz) < 1 << (BITS + 32 - 69), "norms {ny} {nz}");
        // The rounded matrix times y is close to O y.
        let o = rot.rounded();
        for i in 0..DIM {
            let mut s: i128 = 0;
            for j in 0..DIM {
                s += o[i * DIM + j] as i128 * y[j];
            }
            let approx = s >> ROTATION_BITS;
            assert!((approx - z[i]).abs() < ONE / 4096, "row {i}");
        }
        // Columns of the rounded matrix have norm near 2^14.
        for j in 0..DIM {
            let mut n: i64 = 0;
            for i in 0..DIM {
                n += o[i * DIM + j] as i64 * o[i * DIM + j] as i64;
            }
            assert!((n - (1 << 28)).abs() < 1 << 18, "column {j}: {n}");
        }
    }

    #[test]
    fn rounded_matrix_is_a_dithered_rounding_of_o() {
        // Entry by entry, the program's matrix differs from 2^14 O by less than one step and a small error, and the
        // dithered errors average to zero.
        for seed in [[1u8; 32], [2u8; 32]] {
            let rot = Rotation::expand(&seed, 0, 0);
            let o = rot.rounded();
            let mut worst = 0f64;
            let mut sum = 0f64;
            for j in 0..DIM {
                let mut e = vec![0i128; DIM];
                e[j] = ONE;
                let col = rot.apply(&e);
                for i in 0..DIM {
                    let exact = col[i] as f64 / ONE as f64 * (1u64 << ROTATION_BITS) as f64;
                    let dev = o[i * DIM + j] as f64 - exact;
                    worst = worst.max(dev.abs());
                    sum += dev;
                }
            }
            let mean = sum / (DIM * DIM) as f64;
            eprintln!("largest |O~ - 2^14 O| = {worst:.6}, mean error {mean:.6}");
            assert!(worst < 1.0 + 1e-3, "{worst}");
            // 66,049 errors of deviation about 0.41: the mean lies within five deviations of zero.
            assert!(mean.abs() < 5.0 * 0.41 / (DIM as f64), "{mean}");
        }
    }

    #[test]
    fn seeds_differ() {
        let a = Rotation::expand(&[1u8; 32], 0, 0).rounded();
        let b = Rotation::expand(&[2u8; 32], 0, 0).rounded();
        assert!(a != b);
        assert_eq!(a, Rotation::expand(&[1u8; 32], 0, 0).rounded());
    }
}
