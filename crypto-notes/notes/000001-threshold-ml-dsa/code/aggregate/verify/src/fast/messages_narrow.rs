//! The message table on AVX2 and SSE2. A column's value is linear in the bits of its message, so each group
//! of bits picks one element from a table.
use super::simd::*;
use super::simd_mem::*;
use super::*;
use crate::messages::LOW;
use crate::messages::Row;
use crate::messages::Varied;
use crate::messages::WORDS;
use alloc::vec;

/// The bits that pick one entry.
const BITS: usize = 6;
const GROUPS: usize = 64usize.div_ceil(BITS);
/// The blocks of slots that are turned at once.
const BLOCKS: usize = 8;
const SLOTS: usize = BLOCKS << LOW;
/// The distance between rows, which is no power of two.
const STRIDE: usize = SLOTS + 8;

/// As in module messages.
pub(crate) fn rest(row: &Row, low: &[E<4>], leaves: &[Varied]) -> Option<E<4>> {
    let (bits, low) = (row.bits.as_chunks::<8>().0.try_into().ok()?, low.as_chunks::<8>().0.try_into().ok()?);
    // SAFETY: usable() is true only where the processor executes each instruction that sum enables.
    usable().then(|| unsafe { sum(bits, &row.words, low, leaves) })
}

enabled_inline! {
    /// The tables of one word, from the values of its 64 bits.
    fn tables(t: &mut [[Y; 1 << BITS]; GROUPS], values: &[Y; 64]) {
        for (t, values) in t.iter_mut().zip(values.chunks(BITS)) {
            for (b, &x) in values.iter().enumerate() {
                for v in 0..1 << b {
                    t[(1 << b) + v] = _mm256_xor_si256(t[v], x)
                }
            }
        }
    }
    /// Adds the value of each word to its column.
    fn add(columns: &mut [Y], t: &[[Y; 1 << BITS]; GROUPS], words: &[u64]) {
        for (c, &w) in columns.iter_mut().zip(words) {
            let mut s = [*c, _mm256_setzero_si256()];
            for p in 0..GROUPS {
                s[p & 1] = _mm256_xor_si256(s[p & 1], t[p][(w >> (BITS * p)) as usize % (1 << BITS)])
            }
            *c = _mm256_xor_si256(s[0], s[1])
        }
    }
}

enabled! {
/// # Safety
/// The processor executes the instructions that this function enables.
unsafe fn sum(bits: &[[E<4>; 8]; 8], words: &[E<4>; WORDS], low: &[[E<4>; 8]; 8], leaves: &[Varied]) -> E<4> {
    const { assert!(LOW == 6) }
    // SAFETY: the callees run the instructions that this function enables. A slot is one Y of four words.
    // put8 writes slots 8 g to 8 g + 7 of an array of 64 slots with g < 8. get8 reads slots 64 k + 8 g to 64
    // k + 8 g + 7 of an array of SLOTS slots, with k < BLOCKS and g < 8. Both take any alignment, and all
    // other accesses are checked.
    unsafe {
        let zero = _mm256_setzero_si256();
        let (mut bit, mut weight) = ([e_zero::<4>(); 8], [e_zero::<4>(); 8]);
        for g in 0..8 {
            (bit[g], weight[g]) = (from_slice(&bits[g]), from_slice(&low[g]))
        }
        // The values of a word's bits are made when a difference first reaches the word.
        let (mut values, mut made) = (vec![[zero; 64]; WORDS], 0u32);
        let (mut t, mut columns, mut rows) = (vec![[[zero; 1 << BITS]; GROUPS]; 1], vec![zero; SLOTS], vec![0u64; WORDS * STRIDE]);
        let mut total = E::ZERO;
        for leaf in leaves {
            let (most, mut first) = (leaf.list.most.min(WORDS), [0u64; WORDS]);
            first.iter_mut().zip(leaf.list.run(0).1).for_each(|(x, &w)| *x = w);
            let blocks: Vec<_> = leaf.blocks().collect();
            for span in blocks.chunks(BLOCKS) {
                let (used, mut differ) = (span.len() << LOW, [0u64; WORDS]);
                for (k, &(block, from, _)) in span.iter().enumerate() {
                    for j in 0..1 << LOW {
                        // A slot with no message of its own takes the first one, whose difference is zero.
                        let start = if j >= from { block.get(j - from).copied().unwrap_or(0) } else { 0 };
                        let body = leaf.list.run(start).1;
                        for i in 0..most {
                            let w = body.get(i).copied().unwrap_or(0) ^ first[i];
                            rows[STRIDE * i + (k << LOW) + j] = w;
                            differ[i] |= w
                        }
                    }
                }
                columns[..used].fill(zero);
                for i in (0..most).filter(|&i| differ[i] != 0) {
                    if made >> i & 1 == 0 {
                        for g in 0..8 {
                            put8(values[i].as_mut_ptr().cast(), 8 * g, mul(bit[g], splat(words[i])))
                        }
                        made |= 1 << i
                    }
                    tables(&mut t[0], &values[i]);
                    add(&mut columns[..used], &t[0], &rows[STRIDE * i..][..used])
                }
                for (k, &(_, _, high)) in span.iter().enumerate() {
                    let mut products = [zz(); 9];
                    for g in 0..8 {
                        kar_sum(&mut products, get8::<4>(columns.as_ptr().cast(), (k << LOW) + 8 * g), weight[g])
                    }
                    let (w, mut r) = (kar_close::<4>(products), e_zero::<4>());
                    for l in 0..4 {
                        r.0[l] = red_add([w[l], zz()], zz())
                    }
                    total += hsum(r) * high
                }
            }
        }
        total
    }
}
}
