//! Maps on words that are linear over GF(2), applied eight at a time by affine byte maps, and a transpose of eight
//! vectors, which the encoder of planes.rs uses.
use super::*;
use crate::outer::bit_linear::byte_t;

/// A GF(2)-linear map on words, applied eight at a time.
pub(super) struct Lin {
    m: [__m512i; 8],
}
impl Lin {
    pub(super) fn new(f: impl Fn(u64) -> u64) -> Lin {
        let img: [u64; 64] = core::array::from_fn(|b| f(1u64 << b));
        // Lane j of m[k] is the 8 x 8 block from input byte k to output byte j: byte 7 - i of the matrix is output bit
        // i's row over the input bits (the operand order of vgf2p8affineqb).
        Lin {
            m: core::array::from_fn(|k| {
                K8::from_array(core::array::from_fn(|j| {
                    let mut a = 0u64;
                    for i in 0..8 {
                        for b in 0..8 {
                            a |= (img[8 * k + b] >> (8 * j + i) & 1) << (8 * (7 - i) + b)
                        }
                    }
                    a
                }))
                .0
            }),
        }
    }
    #[inline(always)]
    pub(super) fn apply(&self, x: K8) -> K8 {
        let t: [u64; 8] = K8(byte_t(x.0)).to_array();
        self.of_bytes(|k| t[k])
    }
    /// The images of eight words, where t(k) holds byte k of each.
    #[inline(always)]
    pub(super) fn of_bytes(&self, t: impl Fn(usize) -> u64) -> K8 {
        let mut acc = _mm512_setzero_si512();
        for k in (0..8).step_by(2) {
            acc = _mm512_ternarylogic_epi64::<0x96>(
                acc,
                _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(t(k) as i64), self.m[k]),
                _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(t(k + 1) as i64), self.m[k + 1]),
            );
        }
        K8(byte_t(acc))
    }
}

/// The inverse of a GF(2)-linear bijection on words, by elimination: rows are (image, word).
pub(super) fn inverse(f: impl Fn(u64) -> u64) -> impl Fn(u64) -> u64 + Copy {
    let mut rows: Vec<(u64, u64)> = (0..64).map(|b| (f(1 << b), 1u64 << b)).collect();
    for bit in 0..64 {
        let p = (bit..64).find(|&r| rows[r].0 >> bit & 1 == 1).expect("the map is one to one");
        rows.swap(bit, p);
        let piv = rows[bit];
        for r in 0..64 {
            if r != bit && rows[r].0 >> bit & 1 == 1 {
                rows[r].0 ^= piv.0;
                rows[r].1 ^= piv.1
            }
        }
    }
    let inv: [u64; 64] = core::array::from_fn(|b| rows[b].1);
    move |w| (0..64).filter(|b| w >> b & 1 == 1).fold(0, |a, b| a ^ inv[b])
}
/// Writes the transpose of eight vectors (vector l = column l, lanes = rows) as rows: row r to `o[r * wg + g]`.
#[inline]
pub(super) fn transpose8(a: &[K8; 8], o: &mut [K8], wg: usize, g: usize) {
    let ix = |v: [u64; 8]| K8::from_array(v).0;
    let (p0, p1) = (ix([0, 8, 2, 10, 4, 12, 6, 14]), ix([1, 9, 3, 11, 5, 13, 7, 15]));
    let (q0, q1) = (ix([0, 1, 8, 9, 4, 5, 12, 13]), ix([2, 3, 10, 11, 6, 7, 14, 15]));
    let (r0, r1) = (ix([0, 1, 2, 3, 8, 9, 10, 11]), ix([4, 5, 6, 7, 12, 13, 14, 15]));
    let x = |a: K8, i, b: K8| K8(_mm512_permutex2var_epi64(a.0, i, b.0));
    // Round 1: pairs of columns exchange single lanes.
    let b: [K8; 8] = core::array::from_fn(|k| {
        let (c, d) = (a[k & !1], a[k | 1]);
        if k & 1 == 0 { x(c, p0, d) } else { x(c, p1, d) }
    });
    // Round 2: pairs two apart exchange pairs of lanes.
    let c: [K8; 8] = core::array::from_fn(|k| {
        let (u, v) = (b[k & !2], b[k | 2]);
        if k & 2 == 0 { x(u, q0, v) } else { x(u, q1, v) }
    });
    // Round 3: halves four apart exchange quads.
    for k in 0..8 {
        let (u, v) = (c[k & !4], c[k | 4]);
        o[[0, 1, 2, 3, 4, 5, 6, 7][k] * wg + g] = if k & 4 == 0 { x(u, r0, v) } else { x(u, r1, v) }
    }
}
