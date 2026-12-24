//! Carries and outputs of the blocks.
use super::tower::*;
use crate::hash::IV;
use crate::matrix::Table;
use crate::wide::table::{prefetch, Tiles, TILE};
use crate::wide::triple::*;
use std::arch::x86_64::*;

/// For half-round h: where the message words x and y of each column lie among the four message registers.
fn message_picks() -> [[(V, u16); 2]; 14] {
    std::array::from_fn(|h| {
        std::array::from_fn(|y| {
            let w = |l: usize| message_word(h, l & 3, y);
            let ix: [u32; 16] = std::array::from_fn(|l| ((l & 12) + (w(l) & 3) + ((w(l) >> 2 & 1) << 4)) as u32);
            (unsafe { std::mem::transmute::<[u32; 16], V>(ix) }, (0..16).fold(0, |m, l| m | ((w(l) >> 3) as u16) << l))
        })
    })
}

/// Copies the given words of tile t, and computes its carries and outputs, four blocks at a time.
pub fn fill(tiles: &mut Tiles, t: usize, w: &Table) {
    assert!(t < tiles.cap && w.stride >= 2 * (tiles.rows - R_IO));
    let picks = message_picks();
    let rows = tiles.rows;
    let nil = vec![0; w.stride];
    let mut buf = vec![zero(); rows * 65];
    unsafe {
        let iv = _mm512_broadcast_i32x4(_mm_loadu_si128(IV.as_ptr() as _));
        let low = _mm512_set4_epi32(255, 255, -1, -1);
        for p in 0..512 {
            let o = buf.as_mut_ptr().add(p & 63);
            let b = TILE * t + 4 * p;
            let q: [*const __m128i; 4] =
                std::array::from_fn(|i| w.w.get((b + i) * w.stride..(b + i + 1) * w.stride).unwrap_or(&nil).as_ptr() as _);
            for x in q {
                for l in 0..6 {
                    prefetch((x as *const u8).wrapping_add(32 * w.stride + 64 * l));
                }
            }
            for r in R_IO..rows {
                let i = r - R_IO;
                let (x, y) = (_mm256_loadu2_m128i(q[1].add(i), q[0].add(i)), _mm256_loadu2_m128i(q[3].add(i), q[2].add(i)));
                *o.add(r * 65) = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(x), y);
            }
            let g = |r: usize| *o.add(r * 65);
            let m = [g(R_M), g(R_M + 1), g(R_M + 2), g(R_M + 3)];
            let (cv0, cv1) = (g(R_CV), g(R_CV + 1));
            let on = _mm512_srai_epi32::<31>(_mm512_slli_epi32::<7>(_mm512_shuffle_epi32::<255>(g(R_IO))));
            let (mut a, mut b, mut c, mut d) = (cv0, cv1, _mm512_and_si512(iv, on), _mm512_and_si512(g(R_IO), low));
            for h in 0..14 {
                let pick = |(ix, k): (V, u16)| {
                    _mm512_mask_blend_epi32(
                        k,
                        _mm512_permutex2var_epi32(m[0], ix, m[1]),
                        _mm512_permutex2var_epi32(m[2], ix, m[3]),
                    )
                };
                let (x, y) = (pick(picks[h][0]), pick(picks[h][1]));
                // the carry out of each bit is x y + (x + y)(1 + s)
                let add = |j: usize, x: V, y: V| {
                    let s = _mm512_add_epi32(x, y);
                    *o.add(carry_row(h, j) * 65) = _mm512_ternarylogic_epi64::<0xd4>(x, y, s);
                    s
                };
                a = add(1, add(0, a, b), x);
                d = _mm512_ror_epi32::<16>(xor(d, a));
                c = add(2, c, d);
                b = _mm512_ror_epi32::<12>(xor(b, c));
                a = add(4, add(3, a, b), y);
                d = _mm512_ror_epi32::<8>(xor(d, a));
                c = add(5, c, d);
                b = _mm512_ror_epi32::<7>(xor(b, c));
                c = _mm512_shuffle_epi32::<0x4e>(c);
                if h & 1 == 1 {
                    (b, d) = (_mm512_shuffle_epi32::<0x93>(b), _mm512_shuffle_epi32::<0x39>(d));
                } else {
                    (b, d) = (_mm512_shuffle_epi32::<0x39>(b), _mm512_shuffle_epi32::<0x93>(d));
                }
            }
            *o.add(R_OUT * 65) = xor(a, c);
            *o.add((R_OUT + 1) * 65) = xor(b, d);
            *o.add(R_HI * 65) = xor(c, cv0);
            *o.add((R_HI + 1) * 65) = xor(d, cv1);
            if p & 63 == 63 {
                for r in 0..rows {
                    for i in 0..64 {
                        _mm512_stream_si512((tiles.row(t, r) as *mut V).add(p - 63 + i), buf[r * 65 + i]);
                    }
                }
            }
        }
        _mm_sfence();
    }
}
