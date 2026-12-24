//! Builds the plane block of a slot, as specs/aggregate-inner-proof.md, section 2, defines it. The plane
//! block is words 7,168 to 8,191 of a slot: 64 blocks of 16 words. Bit `4 i + d` of word `y` of a block is
//! plane `d` of coefficient `16 y + i`. The functions here state the split of `z`, `w`, `h`, `c` and `tr`
//! into planes. The spare slots use them, and a test holds the signers' faster split equal to them.
use crate::lattice::set;
/// Number of words in the plane block.
pub const WORDS: usize = 1024;
/// Block that holds planes `4 d` to `4 d + 3` of `Z(m) = z_m + Z_OFF`, for `m, d < 5`.
pub const fn b_z(m: usize, d: usize) -> usize {
    5 * m + d
}
/// Block `d` of polynomial `k` of `w`: bits of `v'` for `d < 4`, bits 1 to 4 of `k'` for `d = 4`.
/// For `d = 5` it holds bit 0 of `k'`, `x`, `h_k` and bit 16 of `v'`.
pub const fn b_y(k: usize, d: usize) -> usize {
    25 + 6 * k + d
}
/// Block that holds bit 17 of `v'` for polynomials 0 to 3, one plane each.
pub const B_TOP: usize = 61;
/// Block whose planes 0 and 1 hold bit 17 of `v'` for polynomials 4 and 5, and planes 2 and 3 hold `pos` and
/// `neg`.
pub const B_POSNEG: usize = 62;
/// Block that holds `tr`: words 0 to 7 are its bytes in little-endian order, and words 8 to 15 are zero.
pub const B_TR: usize = 63;
/// Word of the plane block that holds bits 1 to 4 of `k'` for group `g = 16 k + y`.
/// The group is coefficients `16 y` to `16 y + 15` of polynomial `k`.
pub const fn j_word(g: usize) -> usize {
    16 * b_y(g / 16, 4) + g % 16
}
/// Word of the plane block in block `b_y(k, 5)` for group `g = 16 k + y`, as in `j_word`.
pub const fn m_word(g: usize) -> usize {
    16 * b_y(g / 16, 5) + g % 16
}
/// Offset that makes `Z = z + Z_OFF` lie in 0 to 1,048,182.
pub const Z_OFF: i64 = set::Z_OFF as i64;
/// Weight of plane 19 of `Z`; planes 0 to 18 weigh `2^e`.
pub const Z_TOP: u64 = set::Z_TOP as u64;
/// Weight of bit 17 of `v'`; bits 0 to 16 weigh `2^e`.
pub const V_TOP: u64 = set::V_TOP as u64;
/// The largest `v'`.
const V_MOST: u64 = set::G2 as u64 - 1;
// The top weights make the largest sums exactly the bounds on `Z` and on `v'`.
const _: () = assert!(Z_TOP + (1 << 19) - 1 == 2 * Z_OFF as u64 && V_TOP + (1 << 17) - 1 == V_MOST);

/// Sets plane `plane` of coefficient `n` in block `blk` when `on` holds.
fn put(b: &mut [u64; WORDS], blk: usize, n: usize, plane: usize, on: bool) {
    if on {
        b[16 * blk + n / 16] |= 1 << (4 * (n % 16) + plane);
    }
}
/// Returns the twenty planes of `Z = z + Z_OFF`, with plane 19 set exactly when `Z` is at least `2^19`.
/// Panics if `Z` lies outside 0 to `2 Z_OFF`.
pub fn z_planes(z: i64) -> u64 {
    let v = (z + Z_OFF) as u64;
    assert!(v <= 2 * Z_OFF as u64, "z out of range");
    if v >= 1 << 19 { (v - Z_TOP) | 1 << 19 } else { v }
}
/// Returns `(k', v', x)` with `32 r - 1 mod q = k' + 32 (v' + x)` and `k'` below 32.
/// It sets `x` only when `r` is 0 modulo `q`, where `k'` is 0.
pub fn y_parts(r: i64) -> (u64, u64, u64) {
    let q = i64::from(crate::lattice::fq::Q);
    let y = (32 * r.rem_euclid(q) - 1).rem_euclid(q);
    let (kp, v) = ((y % 32) as u64, (y / 32) as u64);
    let x = (v == V_MOST + 1) as u64;
    (kp, v - x, x)
}
/// Returns the 18 planes of `v'`, with bit 17 set exactly when `v'` is at least `2^17`.
/// Panics if `v'` exceeds 261,887.
pub fn v_planes(v: u64) -> u64 {
    assert!(v <= V_MOST);
    if v >= 1 << 17 { (v - V_TOP) | 1 << 17 } else { v }
}
/// Builds a signer's plane block from `z`, the six polynomials `r` of `w` modulo `q`, the hints `h`,
/// the coefficients of `c` in -1, 0 and 1, and `tr`.
pub fn block(
    z: &[[i64; 256]; 5],
    r: &[[i64; 256]; 6],
    h: &[[u8; 256]; 6],
    c: &[i32; 256],
    tr: &[u8; 64],
) -> [u64; WORDS] {
    let mut b = [0u64; WORDS];
    for m in 0..5 {
        for n in 0..256 {
            let p = z_planes(z[m][n]);
            for e in 0..20 {
                put(&mut b, b_z(m, e / 4), n, e % 4, (p >> e) & 1 == 1);
            }
        }
    }
    for k in 0..6 {
        for n in 0..256 {
            let (kp, v, x) = y_parts(r[k][n]);
            let vp = v_planes(v);
            for e in 0..16 {
                put(&mut b, b_y(k, e / 4), n, e % 4, (vp >> e) & 1 == 1);
            }
            for e in 0..4 {
                put(&mut b, b_y(k, 4), n, e, (kp >> (e + 1)) & 1 == 1);
            }
            put(&mut b, b_y(k, 5), n, 0, kp & 1 == 1);
            put(&mut b, b_y(k, 5), n, 1, x == 1);
            put(&mut b, b_y(k, 5), n, 2, h[k][n] != 0);
            put(&mut b, b_y(k, 5), n, 3, (vp >> 16) & 1 == 1);
            let top = (vp >> 17) & 1 == 1;
            if k < 4 { put(&mut b, B_TOP, n, k, top) } else { put(&mut b, B_POSNEG, n, k - 4, top) }
        }
    }
    for n in 0..256 {
        put(&mut b, B_POSNEG, n, 2, c[n] == 1);
        put(&mut b, B_POSNEG, n, 3, c[n] == -1);
    }
    // Eight bytes fill each of words 0 to 7; words 8 to 15 of the block stay zero.
    for (w, ch) in tr.chunks(8).enumerate() {
        b[16 * B_TR + w] = u64::from_le_bytes(ch.try_into().unwrap());
    }
    b
}
