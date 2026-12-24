//! The message table on AVX-512 with GFNI. Each byte of a word maps to each byte of the value by a matrix of
//! 8 x 8 bits, and one instruction applies eight such matrices.
use super::simd::*;
use super::simd_mem::*;
use super::*;
use crate::messages::LOW;
use crate::messages::Row;
use crate::messages::Varied;
use crate::messages::WORDS;

pub(crate) fn usable() -> bool {
    available() && crate::cpu::bytes()
}
/// The weighed sum of the columns of the differences between each message and the first of its list, or none
/// where the processor lacks the instructions.
pub(crate) fn rest(row: &Row, low: &[E<4>], leaves: &[Varied]) -> Option<E<4>> {
    let (bits, low) = (row.bits.as_chunks::<8>().0.try_into().ok()?, low.as_chunks::<8>().0.try_into().ok()?);
    // SAFETY: usable() is true only at cpu::level() 3 with cpu::bytes(): CPUID reports each feature that sum
    // enables with what it implies, and XCR0 says that the operating system saves the registers
    // (cpu::decide).
    usable().then(|| unsafe { sum(bits, &row.words, low, leaves) })
}

/// Entry (p, q) maps byte p of a word to limb q.
type Maps = [[Z; 4]; 8];
/// The permutation that takes byte 8 (first + step a) + o to byte 8 o + a.
const fn turned(first: i8, step: i8) -> [i8; 64] {
    let (mut t, mut i) = ([0; 64], 0);
    while i < 64 {
        t[i as usize] = 8 * (first + step * (i % 8)) + i / 8;
        i += 1
    }
    t
}
const TURN: [i8; 64] = turned(0, 1);
const TURN_BACKWARD: [i8; 64] = turned(7, -1);

il!(
    /// Lane l of output i is lane i of input l.
    ///
    /// # Safety
    /// Runs AVX-512 F instructions: call only inside sum.
    unsafe fn transposed(r: [Z; 8]) -> [Z; 8] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut a = r;
            for i in 0..4 {
                a[i] = _mm512_unpacklo_epi64(r[2 * i], r[2 * i + 1]);
                a[4 + i] = _mm512_unpackhi_epi64(r[2 * i], r[2 * i + 1])
            }
            let mut out = r;
            for h in 0..2 {
                let x = &a[4 * h..4 * h + 4];
                let even =
                    [_mm512_shuffle_i64x2::<0x88>(x[0], x[1]), _mm512_shuffle_i64x2::<0x88>(x[2], x[3])];
                let odd =
                    [_mm512_shuffle_i64x2::<0xdd>(x[0], x[1]), _mm512_shuffle_i64x2::<0xdd>(x[2], x[3])];
                out[h] = _mm512_shuffle_i64x2::<0x88>(even[0], even[1]);
                out[4 + h] = _mm512_shuffle_i64x2::<0xdd>(even[0], even[1]);
                out[2 + h] = _mm512_shuffle_i64x2::<0x88>(odd[0], odd[1]);
                out[6 + h] = _mm512_shuffle_i64x2::<0xdd>(odd[0], odd[1])
            }
            out
        }
    }
);
il!(
    /// Words 8 a to 8 a + 7, with zeros past the last word.
    ///
    /// # Safety
    /// Runs AVX-512 F instructions: call only inside sum.
    unsafe fn panel(w: &[u64], a: usize) -> Z {
        let rest = &w[(8 * a).min(w.len())..];
        // SAFETY: AVX-512 F by the contract. The mask has a bit only for a word of rest, and a masked load
        // reads no other word.
        unsafe { _mm512_maskz_loadu_epi64(((1u16 << rest.len().min(8)) - 1) as u8, rest.as_ptr().cast()) }
    }
);

/// # Safety
/// The processor executes the instructions that this function enables.
#[target_feature(enable = "avx512f,avx512bw,avx512vl,avx512vbmi,gfni,avx2,pclmulqdq,vpclmulqdq")]
unsafe fn sum(bits: &[[E<4>; 8]; 8], words: &[E<4>; WORDS], low: &[[E<4>; 8]; 8], leaves: &[Varied]) -> E<4> {
    const { assert!(LOW == 6) }
    // SAFETY: the callees run the instructions that this function enables. Each load or store through a
    // pointer reads a constant of 64 bytes or writes the local array of eight words, whole.
    unsafe {
        let (turn, backward) =
            (_mm512_loadu_si512(TURN.as_ptr().cast()), _mm512_loadu_si512(TURN_BACKWARD.as_ptr().cast()));
        let (mut bit, mut weight) = ([e_zero::<4>(); 8], [[zz(); 9]; 8]);
        for g in 0..8 {
            (bit[g], weight[g]) = (from_slice(&bits[g]), kar(from_slice(&low[g])))
        }
        // A word's matrices are made when a difference first reaches the word.
        let (mut maps, mut made): (Vec<Maps>, u32) = (Vec::with_capacity(WORDS), 0);
        let mut place = [0u8; 32];
        let mut total = w_zero::<4>();
        for leaf in leaves {
            let first = leaf.list.run(0).1;
            for (block, from, high) in leaf.blocks() {
                let mut products = [[zz(); 2]; 9];
                for (group, weight) in block.chunks(8).zip(&weight[from / 8..]) {
                    let mut limbs = [zz(); 4];
                    for a in 0..leaf.list.most.div_ceil(8) {
                        let (base, mut rows, mut any) = (panel(first, a), [zz(); 8], zz());
                        for (r, &start) in rows.iter_mut().zip(group) {
                            *r = xr(panel(leaf.list.run(start).1, a), base);
                            any = _mm512_or_si512(any, *r)
                        }
                        let mut differ = _mm512_test_epi64_mask(any, any);
                        let columns = transposed(rows);
                        while differ != 0 {
                            let j = differ.trailing_zeros() as usize;
                            let i = 8 * a + j;
                            differ &= differ - 1;
                            if made >> i & 1 == 0 {
                                let mut m = [[zz(); 4]; 8];
                                for p in 0..8 {
                                    let x = mul(bit[p], splat(words[i]));
                                    for q in 0..4 {
                                        // With the values as the matrix, one bit in each byte picks out its
                                        // transpose.
                                        let pick = _mm512_set1_epi64(0x0102_0408_1020_4080);
                                        let values = _mm512_permutexvar_epi8(backward, x.0[q]);
                                        m[p][q] = _mm512_gf2p8affine_epi64_epi8::<0>(pick, values)
                                    }
                                }
                                (place[i], made) = (maps.len() as u8, made | 1 << i);
                                maps.push(m)
                            }
                            let (m, mut bytes) = (&maps[place[i] as usize], [0u64; 8]);
                            _mm512_storeu_si512(
                                bytes.as_mut_ptr().cast(),
                                _mm512_permutexvar_epi8(turn, columns[j]),
                            );
                            for p in [0, 2, 4, 6] {
                                let (x, y) = (
                                    _mm512_set1_epi64(bytes[p] as i64),
                                    _mm512_set1_epi64(bytes[p + 1] as i64),
                                );
                                for q in 0..4 {
                                    limbs[q] = x3(
                                        limbs[q],
                                        _mm512_gf2p8affine_epi64_epi8::<0>(x, m[p][q]),
                                        _mm512_gf2p8affine_epi64_epi8::<0>(y, m[p + 1][q]),
                                    )
                                }
                            }
                        }
                    }
                    for x in &mut limbs {
                        *x = _mm512_permutexvar_epi8(turn, *x)
                    }
                    let values = kar(E8(limbs));
                    for i in 0..9 {
                        products[i] = kw2(products[i], kmw(values[i], weight[i]))
                    }
                }
                total = w_add(total, mulw(reduce(kar_end::<4>(products)), splat(high)))
            }
        }

        hsum(reduce(total))
    }
}
