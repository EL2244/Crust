//! The witness of O1 (aggregate-inner-proof.md, section 2): from signatures to the slot values that the ring
//! check reads and to the slots of the Boolean half, whose plane block holds the planes of those values. A
//! signature is parsed once, and A z - c 2^13 t1 is formed once, from the key's rows in the transform's
//! domain (KeyRows::row). Slot j below the active count holds the j-th signer, and every word past it stays
//! zero. With a digest, the signers' slots follow the spare slots, which hold the digest's elements, and the
//! slot circuit's fill runs on both.

#[cfg(feature = "wide")]
use super::digest;
use super::ring_check::KeyRows;
use super::ring_check::NP;
use super::ring_check::SlotValues;
use crate::boolean::arr::from_fn;
use crate::boolean::circuit::Circuit;
use crate::boolean::circuit::Witness;
use crate::boolean::simd::SyncPtr;
use crate::boolean::simd::load;
use crate::boolean::simd::transpose8x8_q;
use crate::boolean::slot::Layout;
use crate::boolean::slot::plane_block;
use crate::boolean::slot::{self};
use crate::lattice::fq::*;
use crate::lattice::set::B_Z;
use crate::lattice::set::CT_WORDS;
use crate::lattice::set::K;
use crate::lattice::set::KeyRow;
use crate::lattice::set::L;
use crate::lattice::set::LC;
use crate::lattice::set::SIG_BYTES;
use crate::lattice::set::V_TOP;
use crate::lattice::set::Z_OFF;
use crate::lattice::set::Z_TOP;
use crate::lattice::set::col;
use crate::lattice::signature::HINT_AT;
use crate::lattice::signature::STREAM_BYTES;
use crate::lattice::signature::UNP;
use crate::lattice::signature::ball;
use crate::lattice::signature::hint_masks;
use crate::lattice::signature::nibbles;
use crate::lattice::signature::xof_cap;
use crate::lattice::signature::xof8;
use aggregate_simd::isa::*;
use circuits::lattice::inner::digest::DIGITS;
use circuits::lattice::inner::digest::SPARE;
use rayon::prelude::*;

/// Bit 0 of each nibble of a word.
const ONES: u64 = 0x1111_1111_1111_1111;

/// A slot of zeros.
pub(crate) fn empty_slot() -> SlotValues {
    SlotValues { z: [[0; 256]; L], c: [0; 256], w: [[0; 256]; K], tr: [0; 256] }
}

/// Row k of A z - c 2^13 t1 in the transform's domain.
fn row_product(key: &KeyRow, k: usize, zc: &[[u32; 256]; LC], out: &mut [u32; 256]) {
    // SAFETY: every load32 and store32 covers entries s to s + 7 of a 256-entry array, with s a multiple of 8
    // below 256.
    unsafe {
        for s in (0..256).step_by(8) {
            let mut a = vz();
            for p in 0..LC {
                a = mac(a, load32(key[col(k, p)].as_ptr().add(s)), load32(zc[p].as_ptr().add(s)));
            }
            store32(out.as_mut_ptr().add(s), csub(red52(a)));
        }
    }
}

/// One signer's plane block and slot values. False if the signature is malformed (the hint's encoding),
/// breaks the bound on z, or needs more than cap bytes of the stream for SampleInBall.
fn slot(
    key: &KeyRows,
    sig: &[u8; SIG_BYTES],
    block: &[u8; STREAM_BYTES],
    cap: usize,
    o: &mut [u64; plane_block::WORDS],
    s3: &mut SlotValues,
) -> bool {
    // SAFETY: each masked load reads bytes 48 + 40 g to 48 + 40 g + 39 of sig for g below 16 L, inside the
    // signature's z. The other loads and stores take 16 u32 at 16 g of arrays of 256 or 256 L values, and the
    // cast reads the 256 u32 of ints from 256 p, for p below L.
    unsafe {
        let (Some((h, _)), Some(c)) = (hint_masks(&sig[HINT_AT..]), ball(block, cap)) else {
            return false;
        };
        o.fill(0);
        let s32 = |x: u32| _mm512_set1_epi32(x as i32);
        let mut ints = [0u32; 256 * L];
        let (unp, sh) = (_mm512_loadu_si512(UNP.as_ptr() as *const _), _mm512_set1_epi64(4 << 32));
        let mut bad = 0;
        for g in 0..16 * L {
            let raw = _mm512_and_si512(
                _mm512_srlv_epi32(
                    _mm512_permutexvar_epi8(
                        unp,
                        _mm512_maskz_loadu_epi8((1 << 40) - 1, sig.as_ptr().add(48 + 40 * g) as *const _),
                    ),
                    sh,
                ),
                s32(0xfffff),
            );
            let z = _mm512_sub_epi32(s32((1 << 19) + Z_OFF), raw);
            bad |= _mm512_cmpgt_epu32_mask(z, s32(B_Z));
            _mm512_storeu_si512(ints.as_mut_ptr().add(16 * g) as *mut _, z);
            // Z = z + Z_OFF. Its planes are bits 0 to 18, and bit 19 with weight Z_TOP, which is set if Z is
            // at least 2^19.
            let z2 =
                _mm512_mask_add_epi32(z, _mm512_test_epi32_mask(z, s32(1 << 19)), z, s32((1 << 19) - Z_TOP));
            let (mm, w) = (g / 16, g % 16);
            for d in 0..5 {
                o[16 * plane_block::b_z(mm, d) + w] = nibbles(_mm512_srlv_epi32(z2, s32(4 * d as u32)));
            }
        }
        if bad != 0 && crate::honest() {
            return false;
        }
        let mut zc = [[0u32; 256]; LC];
        for p in 0..L {
            ntt(&*(ints.as_ptr().add(256 * p) as *const [u32; 256]), Q - Z_OFF, &mut zc[p]);
        }
        ntt(&c, 0, &mut zc[L]);
        for p in 0..L {
            for u in 0..256 {
                s3.z[p][u] = ints[256 * p + u] as i32 - Z_OFF as i32;
            }
        }
        for u in 0..256 {
            s3.c[u] = if c[u] == 1 {
                1
            } else if c[u] == Q - 1 {
                -1
            } else {
                0
            };
        }
        const _: () = assert!(Q % 32 == 1);
        for k in 0..K {
            let mut r = [0u32; 256];
            row_product(&key.row, k, &zc, &mut r);
            let mut y = [0u32; 256];
            intt(&r, 32, Q - 1, &mut y);
            for g in 0..16 {
                let v = _mm512_loadu_si512(y.as_ptr().add(16 * g) as *const _);
                // y = 32 w - 1 mod q. Since q = 1 mod 32, 32 w = y + 1 + m q with m = -(y + 1) mod 32.
                let mq = _mm512_mullo_epi32(_mm512_and_si512(_mm512_sub_epi32(s32(31), v), s32(31)), s32(Q));
                let wv = _mm512_srli_epi32::<5>(_mm512_add_epi32(_mm512_add_epi32(v, s32(1)), mq));
                // y = q - 1 gives q, which is 0.
                let wv = _mm512_min_epu32(wv, _mm512_sub_epi32(wv, s32(Q)));
                _mm512_storeu_si512(s3.w[k].as_mut_ptr().add(16 * g) as *mut _, wv);
                // y = k' + 32 (v' + x), where x = 1 only for y = q - 1. The planes of v' are bits 0 to 16,
                // and bit 17 with weight V_TOP, which is set if v' is at least 2^17.
                let x = _mm512_cmpeq_epi32_mask(v, s32(Q - 1));
                let vv = _mm512_srli_epi32::<5>(v);
                let vv = _mm512_mask_sub_epi32(vv, x, vv, s32(1));
                let t = _mm512_test_epi32_mask(vv, s32(1 << 17));
                let vv = _mm512_mask_sub_epi32(vv, t, vv, s32(V_TOP));
                for d in 0..4 {
                    o[16 * plane_block::b_y(k, d) + g] = nibbles(_mm512_srlv_epi32(vv, s32(4 * d as u32)));
                }
                o[16 * plane_block::b_y(k, 4) + g] = nibbles(_mm512_srli_epi32::<1>(v));
                o[16 * plane_block::b_y(k, 5) + g] =
                    _pdep_u64(_mm512_test_epi32_mask(v, s32(1)) as u64, ONES)
                        | _pdep_u64(x as u64, 2 * ONES)
                        | _pdep_u64(h[16 * k + g] as u64, 4 * ONES)
                        | _pdep_u64(_mm512_test_epi32_mask(vv, s32(1 << 16)) as u64, 8 * ONES);
                let (tb, pl) = if k < 4 { (plane_block::B_TOP, k) } else { (plane_block::B_POSNEG, k - 4) };
                o[16 * tb + g] |= _pdep_u64(t as u64, ONES << pl);
            }
        }
        for g in 0..16 {
            let v = _mm512_loadu_si512(c.as_ptr().add(16 * g) as *const _);
            o[16 * plane_block::B_POSNEG + g] |=
                _pdep_u64(_mm512_cmpeq_epi32_mask(v, s32(1)) as u64, 4 * ONES)
                    | _pdep_u64(_mm512_cmpeq_epi32_mask(v, s32(Q - 1)) as u64, 8 * ONES);
        }
        let tr = &key.p[NP - 1];
        s3.tr = *tr;
        for w in 0..8 {
            o[16 * plane_block::B_TR + w] =
                (0..16).fold(0u64, |a, i| a | (tr[16 * w + i] as u64 & 15) << (4 * i));
        }
        true
    }
}

/// The largest n, and the largest log_words, that the builders accept, each alone, so that n + log_words and
/// the shifts by n stay far below 64 bits.
const WIT_MAX_LOG: usize = 24;

/// The witness of slots j below signers.len(), each with the signature sigs[j] under keys[signers[j]]. Every
/// other slot stays zero. The witness must be fresh, all zero, with c's layout, and its active count becomes
/// the signers'. The result is the slot values, or Err(j) when the j-th signature is malformed, breaks the
/// bound on z, needs more of the stream than the circuit allows, or fails FIPS 204's check of c-tilde.
pub fn build(
    keys: &[KeyRows],
    signers: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    mprime: &[u8],
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<Vec<SlotValues>, usize> {
    assert!(!l.holds_mu, "a layout with a message for each slot takes build_pairs");
    build_with(keys, signers, sigs, xof_cap(mprime.len()), None, None, c, l, w)
}
/// build with a digest: the signers in the slots after the spare ones, and in the spare slots the digest that
/// make gives for the signers' digits. Err(usize::MAX) if the spare slots have no challenge.
#[cfg(feature = "wide")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_registered(
    keys: &[KeyRows],
    make: &dyn Fn(&[digest::Digits]) -> digest::DigestSums,
    signers: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    mprime: &[u8],
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<digest::Digested, usize> {
    assert!(!l.holds_mu, "a layout with a message for each slot takes build_pairs");
    let ch = digest::spare_c(mprime).ok_or(usize::MAX)?;
    build_with_digest(keys, make, signers, sigs, &ch, xof_cap(mprime.len()), None, c, l, w)
}
/// The witness of an inner proof whose slots hold their own keys: build_registered with entry j's key,
/// signature and mu in slot SPARE + j. The spare slots take mu = 0.
#[cfg(all(feature = "wide", not(feature = "module")))]
pub(crate) fn build_any(
    keys: &[KeyRows],
    make: &dyn Fn(&[digest::Digits]) -> digest::DigestSums,
    sigs: &[&[u8; SIG_BYTES]],
    mus: &[[u8; 64]],
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<digest::Digested, usize> {
    assert!(l.holds_mu && mus.len() == sigs.len() && keys.len() == sigs.len());
    let ch = digest::spare_c_of(&[0; 64], xof_cap(0)).ok_or(usize::MAX)?;
    let signers: Vec<usize> = (0..sigs.len()).collect();
    build_with_digest(keys, make, &signers, sigs, &ch, xof_cap(0), Some(mus), c, l, w)
}
/// The slots with a digest: build_with, whose fill of the spare slots takes the digest of the signers' digits
/// and writes each spare slot's plane block into the witness.
#[cfg(feature = "wide")]
#[allow(clippy::too_many_arguments)]
fn build_with_digest(
    keys: &[KeyRows],
    make: &dyn Fn(&[digest::Digits]) -> digest::DigestSums,
    signers: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    ch: &digest::Challenge,
    cap: usize,
    mus: Option<&[[u8; 64]]>,
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<digest::Digested, usize> {
    let mut made = None;
    let mut fill = |w: &mut Witness, slots: &mut [SlotValues], mut digits: Vec<digest::Digits>| {
        let s = make(&digits[digest::SPARE..]);
        let spare = |(k, (slot, d)): (usize, (&mut SlotValues, &mut digest::Digits))| {
            let block;
            (block, *slot) = digest::spare(&digest::spare_z(&s.c, k), ch);
            *d = digest::digits(|q| block[q]);
            block
        };
        let blocks: Vec<_> = slots[..digest::SPARE]
            .par_iter_mut()
            .zip(&mut digits[..digest::SPARE])
            .enumerate()
            .map(spare)
            .collect();
        let words = w.data[l.plane_base << w.n..][..plane_block::WORDS << w.n].par_chunks_mut(1 << w.n);
        words
            .enumerate()
            .for_each(|(q, word)| word.iter_mut().zip(&blocks).for_each(|(x, block)| *x = block[q]));
        made = Some((digits, s.quot))
    };
    let slots = build_with(keys, signers, sigs, cap, mus, Some(&mut fill), c, l, w)?;
    let (digits, quot) = made.expect("build_with fills the spare slots");
    Ok(digest::Digested { slots, digits, quot })
}
/// build for a layout whose slots each have a message (unregistered-keys.md, section 4): slot j's mu is
/// mus[j], which words 0 to 7 of block 63 and the slot values' tr hold in place of the key's tr. SampleInBall
/// may read 264 bytes of the stream in every slot, and the final check holds c-tilde against mu.
pub fn build_pairs(
    keys: &[KeyRows],
    signers: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    mus: &[[u8; 64]],
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<Vec<SlotValues>, usize> {
    assert!(
        l.holds_mu && mus.len() == signers.len(),
        "a layout with a message for each slot, and one mu a slot"
    );
    build_with(keys, signers, sigs, xof_cap(0), Some(mus), None, c, l, w)
}
/// The common builder. With a fill of the spare slots, signer j takes slot SPARE + j and the fill runs once
/// the signers' slots are made. Without one, signer j takes slot j.
#[allow(clippy::too_many_arguments)]
fn build_with(
    keys: &[KeyRows],
    signers: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    cap: usize,
    mus: Option<&[[u8; 64]]>,
    spare: Option<FillSpare>,
    c: &Circuit,
    l: &Layout,
    w: &mut Witness,
) -> Result<Vec<SlotValues>, usize> {
    let (n, s) = (w.n, signers.len());
    // The stores below write the plane block, words l.plane_base to l.plane_base + plane_block::WORDS, of
    // each slot, word q at q << n. So w must be c's witness with the plane block inside it, and n >= 6 keeps
    // each 64-byte store aligned. The fields of Witness and Layout are public, so this is checked here,
    // before any store, with no arithmetic that can wrap.
    assert!(
        (6..=WIT_MAX_LOG).contains(&n)
            && w.log_words <= WIT_MAX_LOG
            && w.log_words == c.log_words()
            && w.data.len() == 1usize << (n + w.log_words)
            && l.plane_base.checked_add(plane_block::WORDS).is_some_and(|end| end <= 1 << w.log_words),
        "the witness is made for the circuit (Witness::new(n, c.log_words())) and holds the plane block"
    );
    // The signers follow the spare slots. The count of spare slots is a multiple of 8, as 2^n is, so each
    // store of eight slots below stays aligned and inside its row of 2^n slots. It is at most 2^6 <= 2^n, so
    // 2^n - first does not wrap. The plane block has a multiple of 8 words, so each step of 8 words below
    // stays inside a signer's block.
    const { assert!(SPARE.is_multiple_of(8) && SPARE <= 1 << 6 && plane_block::WORDS.is_multiple_of(8)) };
    let first = if spare.is_some() { SPARE } else { 0 };
    assert!(s + first >= 1 && s <= (1 << n) - first && sigs.len() == s, "a slot layout");
    w.active = first + s;
    let long = w.by_slot.column(l.sel_pos);
    // Where the slots have messages of their own, each slot's selector gives its cap.
    let cap = |j: usize| long.map_or(cap, |x| xof_cap(if x[first + j] == 0 { 0 } else { usize::MAX }));
    let mut slots: Vec<SlotValues> = (0..first + s).into_par_iter().map(|_| empty_slot()).collect();
    // Only a witness with a digest takes digits. They are read below, while a slot's block is still in the
    // cache.
    let digested = if first > 0 { first + s } else { 0 };
    let mut digits: Vec<Digits> = (0..digested).into_par_iter().map(|_| [[0; 256]; DIGITS]).collect();
    let (lp, sp, dp, lb) = (
        SyncPtr(w.data.as_mut_ptr()),
        slots.as_mut_ptr() as usize,
        SyncPtr(digits.as_mut_ptr()),
        l.plane_base,
    );
    (0..s.div_ceil(8)).into_par_iter().try_for_each_init(
        || Box::new([[0u64; plane_block::WORDS]; 8]),
        // SAFETY: group g writes the entries first + j of slots and digits for its own j = 8 g + i below s,
        // and both have first + s entries where they are written. It loads words b to b + 7 of each o[i] and
        // stores into rows lb + b to lb + b + 7, with b + 8 <= plane_block::WORDS since 8 divides
        // plane_block::WORDS. In each row it stores the words first + 8 g to first + 8 g + 7, which lie
        // inside the row, as first <= 2^n and s <= 2^n - first by the checks above. Each address is a
        // multiple of 64, since a Buf is aligned to 4,096 bytes and the word's index is a multiple of 8. So
        // the groups write disjoint places, and the fence at the end completes the streaming stores on their
        // own thread before any other access.
        |o, g| unsafe {
            let sig: [&[u8; SIG_BYTES]; 8] = crate::boolean::arr::from_fn(|i| sigs[(8 * g + i).min(s - 1)]);
            let blocks = xof8(sig);
            for i in 0..8 {
                let j = 8 * g + i;
                if j >= s {
                    o[i].fill(0);
                    continue;
                }
                if !slot(
                    &keys[signers[j]],
                    sig[i],
                    &blocks[i],
                    cap(j),
                    &mut o[i],
                    &mut *(sp as *mut SlotValues).add(first + j),
                ) {
                    return Err(j);
                }
                // A slot with a message of its own: mu_j, not the key's tr, in words 0 to 7 of block 63 and
                // in the slot values' tr.
                if let Some(mus) = mus {
                    let mu = &mus[j];
                    for q in 0..8 {
                        o[i][16 * plane_block::B_TR + q] =
                            u64::from_le_bytes(mu[8 * q..8 * q + 8].try_into().unwrap());
                    }
                    let st = &mut *(sp as *mut SlotValues).add(first + j);
                    st.tr = [0; 256];
                    for u in 0..128 {
                        st.tr[u] = ((mu[u / 2] >> (4 * (u % 2))) & 15) as u32;
                    }
                }
                if first > 0 {
                    *dp.get().add(first + j) = self::digits(|q| o[i][q])
                }
            }
            for b in (0..plane_block::WORDS).step_by(8) {
                let t = transpose8x8_q(crate::boolean::arr::from_fn(|i| load(o[i].as_ptr().add(b))));
                for u in 0..8 {
                    _mm512_stream_si512(lp.get().add(((lb + b + u) << n) + first + 8 * g) as *mut _, t[u]);
                }
            }
            _mm_sfence();
            Ok(())
        },
    )?;
    if let Some(f) = spare {
        f(w, &mut slots, digits)
    }
    let front = slot::fill_first_units(c, l, w);
    if let Some(j) = slot::fill_last_units(l, w, &front).first() {
        return Err(j.checked_sub(first).unwrap_or(usize::MAX));
    }
    slot::fill_masks(l, w);
    // FIPS 204's last check: the c-tilde that the units compute from mu and w1 is the signature's.
    if let Some(j) = (0..s).find(|j| {
        (0..CT_WORDS).any(|q| {
            w.get(l.state(q, l.t_ct), first + *j)
                != u64::from_le_bytes(sigs[*j][8 * q..8 * q + 8].try_into().unwrap())
        })
    }) && crate::honest()
    {
        return Err(j);
    }
    Ok(slots)
}

/// The fill of the spare slots, which takes the witness, the slot values and the digits of every slot.
type FillSpare<'a> = &'a mut dyn FnMut(&mut Witness, &mut [SlotValues], Vec<Digits>);
/// The digits dg_0 to dg_10 of a slot: lo_0 to lo_4, hi_0 to hi_4, and dg_10 (aggregate-inner-proof.md,
/// section 2, 'Digits').
pub type Digits = [[u16; 256]; DIGITS];
/// The digits of the slot whose plane block has word(q) as word q.
pub fn digits(word: impl Fn(usize) -> u64) -> Digits {
    // Byte k of a block holds the nibbles of coefficients 2 k and 2 k + 1. They are set 16 bits apart, so
    // that one step serves both, and no value below passes 16 bits.
    const BOTH: u32 = 0x1_0001;
    let block = |b: usize| -> [u32; 128] {
        let bytes: [[u8; 8]; 16] = from_fn(|w| word(16 * b + w).to_le_bytes());
        let bytes = &bytes.as_flattened()[..128];
        from_fn(|k| (bytes[k] as u32 * 0x1001) & (15 * BOTH))
    };
    let mut d = [[0; 256]; DIGITS];
    let mut put = |i: usize, both: [u32; 128]| {
        for k in 0..128 {
            (d[i][2 * k], d[i][2 * k + 1]) = (both[k] as u16, (both[k] >> 16) as u16)
        }
    };
    for m in 0..5 {
        let x: [_; 5] = from_fn(|e| block(plane_block::b_z(m, e)));
        let top = |k: usize| x[4][k] >> 3 & BOTH;
        put(m, from_fn(|k| (x[0][k] | x[1][k] << 4 | (x[2][k] & (3 * BOTH)) << 8) + 631 * top(k)));
        put(
            5 + m,
            from_fn(|k| {
                ((x[2][k] >> 2) & (3 * BOTH) | x[3][k] << 2 | (x[4][k] & (7 * BOTH)) << 6) + 511 * top(k)
            }),
        )
    }
    let (h, c): ([_; 6], _) = (from_fn(|i| block(plane_block::b_y(i, 5))), block(plane_block::B_POSNEG));
    put(10, from_fn(|k| (0..6).fold((c[k] & (12 * BOTH)) << 4, |s, i| s | (h[i][k] >> 2 & BOTH) << i)));
    d
}

#[cfg(test)]
mod edges;
#[cfg(test)]
mod tests {
    use super::*;
    use crate::lattice::set::{PK_BYTES, shake256};
    use mldsa::Set::MlDsa65;

    #[test]
    fn a_signer_splits_its_values_as_the_plane_block_states() {
        for i in 0..4u8 {
            let (mut pk, mut sk, mut sig) = ([0; PK_BYTES], vec![0; MlDsa65.sk_len()], [0; SIG_BYTES]);
            assert!(mldsa::sign::keygen(MlDsa65, &[i; 32], &mut pk, &mut sk));
            assert!(mldsa::sign::sign(MlDsa65, &sk, &[], b"a message", &[0; 32], &mut sig));
            let (mut got, mut v) = ([0; plane_block::WORDS], empty_slot());
            let stream = shake256(&[&sig[..48]]);
            assert!(slot(&KeyRows::from_pk(&pk), &sig, &stream, STREAM_BYTES, &mut got, &mut v));
            let masks = hint_masks(&sig[HINT_AT..]).unwrap().0;
            let h = core::array::from_fn(|k| {
                core::array::from_fn(|n| (masks[16 * k + n / 16] >> (n % 16) & 1) as u8)
            });
            let (z, w) = (v.z.map(|p| p.map(i64::from)), v.w.map(|p| p.map(i64::from)));
            assert_eq!(got, plane_block::block(&z, &w, &h, &v.c, &shake256(&[&pk])))
        }
    }
}
