//! What changes in an attempt at one signer: the rank has two limbs of 17 bits, and the matrix has 22 bits.
//!
//! Fix runs the base's Fix, whose u is not used, and then reads u_1 and u_2 from three bytes each, of which the low 17
//! bits serve. The shifts are the low 17 bits of the first two words under the base's label twist, and the rotation is
//! the base's. The matrix adds 2^17 to each entry of the base's matrix with 40 bits, and shifts by 18.
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::latent::Latent;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::latent;
use pingo::params::DIM;
use pingo::params::SHELLS;
use pingo::params::TAILS;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use zeroize::Zeroize;

/// Bits of a limb of the rank.
pub const LIMB_BITS: u32 = 17;
/// Bits after the point of the matrix.
pub const MATRIX_BITS: u32 = 22;
const LIMB: u32 = (1 << LIMB_BITS) - 1;

const fn limits() -> [[u32; SHELLS]; 2] {
    let mut out = [[2; SHELLS]; 2];
    let mut l = 0;
    while l < 13 {
        out[0][l] = (TAILS[l] >> 15) as u32;
        out[1][l] = 1 << LIMB_BITS;
        l += 1;
    }
    out[1][13] = 1 << 16;
    out[1][14] = 1 << 10;
    out
}

/// The limits of both limbs in each shell. Their product is 2^34 times the tail chance at which the shell begins.
pub const LIMITS: [[u32; SHELLS]; 2] = limits();

/// What a signer fixes for an attempt before the toss.
pub struct Fixed {
    /// The direction and its rounding.
    pub base: latent::Fixed,
    /// The limbs u_1 and u_2.
    pub u: [u32; 2],
}

impl Drop for Fixed {
    fn drop(&mut self) {
        self.u.zeroize();
    }
}

/// Draws a direction, its rounding and both limbs.
pub fn fix(d: &mut Draw) -> Fixed {
    let mut out = Fixed { base: latent::fix(d), u: [0; 2] };
    let mut b = [0u8; 6];
    d.fill(&mut b);
    for t in 0..2 {
        out.u[t] = (b[3 * t] as u32 | (b[3 * t + 1] as u32) << 8 | (b[3 * t + 2] as u32) << 16) & LIMB;
    }
    b.zeroize();
    out
}

/// What the toss gives for a signer and an attempt. All of it is public.
pub struct Twist {
    /// The shifts of both limbs.
    pub shifts: [u32; 2],
    /// The base's twist with no shift, which holds the rotation.
    pub rotation: latent::Twist,
}

/// The shifts and the rotation of a party for attempt k of block b.
pub fn twist(tr: &Digest, b: usize, k: usize, party: usize) -> Twist {
    let mut first = [0u8; 32];
    first.copy_from_slice(&tr[..32]);
    let mut input = [0u8; 38];
    input[..32].copy_from_slice(&tr[32..]);
    input[32..34].copy_from_slice(&number(b));
    input[34..36].copy_from_slice(&number(k));
    input[36..].copy_from_slice(&number(party));
    let mut four = Four::new(&Label::new("pingo/twist"), [&first; LANES], [0, 1, 2, 3], &input);
    let words = four.block()[0];
    let mut rotation = latent::twist(tr, b, k, party);
    rotation.shift = 0;
    Twist { shifts: [words[0] as u32 & LIMB, words[1] as u32 & LIMB], rotation }
}

impl Twist {
    /// Whether the rotation makes the attempt void.
    pub fn void(&self) -> bool {
        self.rotation.void()
    }

    /// The vectors w_t = round(v_t / 8), each at its coordinates t to 256 of a row, and their squared norms.
    fn rounded(&self) -> (Vec<i64>, Vec<i128>) {
        let (mut w, mut squares) = (vec![0i64; DIM * DIM], vec![0i128; DIM]);
        for t in 0..DIM {
            let v = self.rotation.rotation.reflection(t);
            for i in 0..v.len() {
                let x = (v[i] + 4) >> 3;
                w[t * DIM + t + i] = x;
                squares[t] += x as i128 * x as i128;
            }
        }
        (w, squares)
    }

    /// The matrix with 40 bits after the point, shifted down with rounding, row by row.
    fn shifted(&self, down: u32, parts: bool) -> Vec<i32> {
        let (w, squares) = self.rounded();
        let mut out = vec![0i32; DIM * DIM];
        for j in 0..DIM {
            let column = column(&w, &squares, j, parts);
            for i in 0..DIM {
                out[i * DIM + j] = (column[i].wrapping_add(1 << (down - 1)) >> down) as i32;
            }
        }
        out
    }

    /// The matrix of the relation: 2^22 times the computed rotation, rounded to nearest, row by row.
    pub fn matrix(&self) -> Vec<i32> {
        self.shifted(40 - MATRIX_BITS, cfg!(target_feature = "avx2"))
    }
}

/// Takes (alpha w + 2^19) >> 20 from y, and gives the inner product of the new y with next.
fn reflect(y: &mut [i64], w: &[i64], next: &[i64], alpha: i64) -> i128 {
    let (w, next, mut dot) = (&w[..y.len()], &next[..y.len()], 0i128);
    for i in 0..y.len() {
        y[i] = y[i].wrapping_sub(alpha.wrapping_mul(w[i]).wrapping_add(1 << 19) >> 20);
        dot = dot.wrapping_add((next[i] as i128).wrapping_mul(y[i] as i128));
    }
    dot
}

/// The product of the low 32 bits of a and b, as signed numbers.
#[inline(always)]
fn narrow(a: i64, b: i64) -> i64 {
    (a as i32 as i64).wrapping_mul(b as i32 as i64)
}

/// The same for processors with wide vectors. Both alpha and y act in two parts, cut at bit 20, so that each factor has
/// 32 bits: w lies below 2^31 in size, alpha below 2^40 and y below 2^42.
fn reflect_in_parts(y: &mut [i64], w: &[i64], next: &[i64], alpha: i64) -> i128 {
    let (w, next, high, low) = (&w[..y.len()], &next[..y.len()], alpha >> 20, alpha & 0xf_ffff);
    let (mut above, mut below) = (0i64, 0i64);
    for i in 0..y.len() {
        let part = narrow(low, w[i]).wrapping_add((1 << 60) + (1 << 19)) as u64 >> 20;
        y[i] = y[i].wrapping_sub(narrow(high, w[i])).wrapping_sub(part as i64).wrapping_add(1 << 40);
        above = above.wrapping_add(narrow((y[i] as u64 >> 20) as i64, next[i]));
        below = below.wrapping_add(narrow(y[i] & 0xf_ffff, next[i]));
    }
    ((above as i128) << 20) + below as i128
}

/// Column j. It starts at -s_j e_j, the reflections from j down to 0 act on it, and each takes
/// (alpha w_t + 2^19) >> 20 for alpha = 2^21 <w_t, y> / <w_t, w_t>, cut toward zero.
fn column(w: &[i64], squares: &[i128], j: usize, parts: bool) -> [i64; DIM] {
    let mut y = [0i64; DIM];
    y[j] = if w[j * DIM + j] >= 0 { -1 << 40 } else { 1 << 40 };
    let mut dot = w[j * DIM + j] as i128 * y[j] as i128;
    for s in 0..j + 1 {
        let t = j - s;
        let (alpha, before) = (((dot << 21) / squares[t]) as i64, t.saturating_sub(1));
        // Entry t - 1 of the column is still zero, so the next product starts at t.
        let (own, next) = (&w[t * DIM + t..], &w[before * DIM + t..]);
        dot = if parts {
            reflect_in_parts(&mut y[t..], own, next, alpha)
        } else {
            reflect(&mut y[t..], own, next, alpha)
        };
    }
    y
}

/// The count of shells from 1 on whose limits lie above both limbs.
pub fn shell(u: &[u32; 2], shifts: &[u32; 2]) -> usize {
    let (one, two) = (u[0].wrapping_add(shifts[0]) & LIMB, u[1].wrapping_add(shifts[1]) & LIMB);
    let mut l = 0u64;
    for j in 1..SHELLS {
        let both =
            latent::below(one as u64, LIMITS[0][j] as u64) & latent::below(two as u64, LIMITS[1][j] as u64);
        l = l.wrapping_add(both & 1);
    }
    l as usize
}

/// Finds the shell, and forms the latent as the base does, on a rank that names this shell.
pub fn draw(d: &mut Draw, f: &mut Fixed, t: &Twist) -> Latent {
    let (l, mut rank) = (shell(&f.u, &t.shifts), 0);
    for j in 0..SHELLS {
        let other = (l ^ j) as i64;
        rank |= black_box(!((other | other.wrapping_neg()) >> 63)) as u64 & (TAILS[j] - 1);
    }
    f.base.u = rank;
    latent::draw(d, &f.base, &t.rotation)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limits_multiply_to_the_tails() {
        for l in 0..SHELLS {
            assert_eq!(LIMITS[0][l] as u64 * LIMITS[1][l] as u64, 4 * TAILS[l]);
            assert!(l == 0 || (0..2).all(|t| 2 <= LIMITS[t][l] && LIMITS[t][l] <= LIMITS[t][l - 1]));
            let last = [LIMITS[0][l] - 1, LIMITS[1][l] - 1];
            assert_eq!(shell(&last, &[0, 0]), l);
            assert_eq!(shell(&[(last[0] + 5) & LIMB, (last[1] + 9) & LIMB], &[LIMB - 4, LIMB - 8]), l);
            assert!(l == 0 || shell(&[last[0] + 1, last[1] + 1], &[0, 0]) < l);
        }
    }

    #[test]
    fn the_matrix_is_the_base_at_other_bits() {
        for k in 0..4 {
            let t = twist(&[k as u8; 64], 1, k, 2);
            assert_eq!(t.shifted(16, false), t.rotation.matrix());
            assert!([1, 12, 18].iter().all(|&down| t.shifted(down, false) == t.shifted(down, true)));
            let near = |(a, b): (&i32, &i32)| (4 * a - b).abs() <= 2;
            assert!(t.matrix().iter().zip(&t.rotation.matrix()).all(near));
            assert_eq!(t.shifts[0] as u64, latent::twist(&[k as u8; 64], 1, k, 2).shift & LIMB as u64);
        }
        let second = |x: u8| {
            pingo::stream::one("pingo/twist", &[x; 32], 1, &[&[x; 32][..], &[1, 0, 3, 0, 2, 0]].concat())
        };
        let mut word = [0u8; 4];
        second(7).squeeze(&mut word);
        assert_eq!(twist(&[7; 64], 1, 3, 2).shifts[1], u32::from_le_bytes(word) & LIMB);
    }

    #[test]
    fn the_latent_lies_in_the_shell_of_both_limbs() {
        let (mut d, mut t) = (Draw::new("pingo/test", &[b"shell"]), twist(&[1; 64], 0, 0, 0));
        let mut f = fix(&mut d);
        for l in 0..SHELLS {
            t.shifts = [0, 1].map(|i| (LIMITS[i][l] - 1).wrapping_sub(f.u[i]) & LIMB);
            assert_eq!(draw(&mut d, &mut f, &t).shell, l);
        }
    }
}
