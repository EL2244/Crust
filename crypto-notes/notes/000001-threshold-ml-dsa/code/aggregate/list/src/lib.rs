//! A plain list of ML-DSA-65 signatures, checked eight at a time. It is the yardstick for the checks of aggregates
//! that use vector kernels. Each verdict is that of the crate mldsa. All inputs are public.
mod lanes;
mod ring;
mod sponge;

use lanes::*;
use ring::{Ahead, Poly, Row, ZERO};
use sponge::{RATE_128, RATE_256};

/// Bytes of a public key.
pub const KEY_BYTES: usize = 1952;
/// Bytes of a signature.
pub const SIGNATURE_BYTES: usize = 3309;

const K: usize = 6;
const L: usize = 5;
const TAU: usize = 49;
const OMEGA: usize = 55;
const HASH: usize = 48;
const PAD: V = from_u64([0x1f; 8]);

/// A public key with its matrix expanded.
#[derive(Clone)]
pub struct Key {
    rows: [Row; K],
    tr: [u8; 64],
}

impl Key {
    const EMPTY: Key = Key { rows: [[[ZERO[0]; L + 1]; 16]; K], tr: [0; 64] };

    fn parts(&self) -> &[Ahead] {
        self.rows.as_flattened().as_flattened().as_chunks().0
    }
}

/// A message as the signer formats it, with its signature.
#[derive(Clone, Copy)]
pub struct Signed<'a> {
    head: [u8; 2],
    headed: bool,
    ctx: &'a [u8],
    message: &'a [u8],
    signature: &'a [u8],
}

impl<'a> Signed<'a> {
    /// A message under a context (Algorithm 3 of FIPS 204), or None for a context above 255 bytes.
    pub fn new(ctx: &'a [u8], message: &'a [u8], signature: &'a [u8]) -> Option<Self> {
        let head = [0, u8::try_from(ctx.len()).ok()?];
        Some(Signed { head, headed: true, ctx, message, signature })
    }

    /// A formatted message M' (Algorithm 8).
    pub fn internal(formatted: &'a [u8], signature: &'a [u8]) -> Self {
        Signed { head: [0; 2], headed: false, ctx: &[], message: formatted, signature }
    }
}

/// Eight items from up to eight, with the last one repeated.
fn filled<T: Copy>(items: &[T]) -> [T; 8] {
    core::array::from_fn(|lane| items[lane.min(items.len() - 1)])
}

/// The first words of eight strings, word by word.
fn words<const COUNT: usize>(strings: [&[u8]; 8]) -> [V; COUNT] {
    let turned = turn(strings.map(|string| window(string, 0)));
    core::array::from_fn(|i| turned[i])
}

/// Expands up to eight keys of the right length. A bit is set for each key whose ExpandA exceeds its bound.
fn expand_eight(bytes: &[&[u8]], keys: &mut [Key]) -> u8 {
    let (tr, mut failed) = (turn(sponge::digest64(filled(bytes).map(|key| [key]))), 0);
    let entry = |n: usize| (n / (K * L), n / L % K, n % L);
    for first in (0..K * L * keys.len()).step_by(8) {
        let lanes: [_; 8] = core::array::from_fn(|lane| entry((first + lane).min(K * L * keys.len() - 1)));
        let rho: [V; 4] = words(lanes.map(|(key, ..)| bytes[key]));
        let end = from_u64(lanes.map(|(_, r, s)| 0x1f0000 | (r << 8 | s) as u64));
        let mut states = sponge::absorb_words(RATE_128, &rho, end);
        let (mut values, mut counts) = ([[0; 272]; 8], [0; 8]);
        // As in mldsa, six blocks are read at most.
        for block in 1..=6 {
            for (lane, bytes) in sponge::by_lane(&states).into_iter().enumerate() {
                counts[lane] = ring::keep_below_q(bytes, &mut values[lane], counts[lane]);
            }
            if block == 6 || counts.iter().all(|count| *count >= 256) {
                break;
            }
            sponge::permute(&mut states);
        }
        for (lane, (key, r, s)) in lanes.into_iter().enumerate() {
            (0..16).for_each(|i| keys[key].rows[r][i][s] = from_i32(values[lane].as_chunks().0[i]));
            failed |= u8::from(counts[lane] < 256) << key;
        }
    }
    for (lane, key) in keys.iter_mut().enumerate() {
        let mut padded = [0; KEY_BYTES + 64];
        padded[..KEY_BYTES].copy_from_slice(bytes[lane]);
        for r in 0..K {
            let mut t = ring::key_part(&padded, 32 + 320 * r);
            ring::ntt(&mut t, &key.parts()[2 * r]);
            (0..16).for_each(|i| key.rows[r][i][L] = t[i]);
        }
        key.tr = to_u8(tr[lane]);
    }
    failed
}

/// Decodes and expands keys, or gives the place of the first that has another length or whose ExpandA exceeds its
/// bound.
pub fn expand(bytes: &[&[u8]]) -> Result<Vec<Key>, usize> {
    let good = bytes.iter().take_while(|key| key.len() == KEY_BYTES).count();
    let mut keys = vec![Key::EMPTY; good];
    for (group, (bytes, keys)) in bytes.chunks(8).zip(keys.chunks_mut(8)).enumerate() {
        let failed = expand_eight(&bytes[..keys.len()], keys);
        if failed != 0 {
            return Err(8 * group + failed.trailing_zeros() as usize);
        }
    }
    if good < bytes.len() { Err(good) } else { Ok(keys) }
}

/// HintBitUnpack (Algorithm 21), with a bit for each coefficient.
fn hints(bytes: &[u8]) -> Option<[[u16; 16]; K]> {
    let (mut out, mut at) = ([[0; 16]; K], 0);
    for r in 0..K {
        let (first, end) = (at, bytes[OMEGA + r] as usize);
        if end < at || end > OMEGA {
            return None;
        }
        while at < end {
            if at > first && bytes[at - 1] >= bytes[at] {
                return None;
            }
            out[r][bytes[at] as usize / 16] |= 1 << (bytes[at] % 16);
            at += 1;
        }
    }
    bytes[at..OMEGA].iter().all(|byte| *byte == 0).then_some(out)
}

/// SampleInBall (Algorithm 29) on the first block of its stream, or None if the block does not suffice.
fn ball(block: &[u8]) -> Option<[i32; 256]> {
    let (signs, mut places) =
        (u64::from_le_bytes(block[..8].try_into().expect("8 bytes")), block[8..].iter());
    let mut c = [0; 256];
    for n in 0..TAU {
        let j = *places.find(|j| **j as usize <= 256 - TAU + n)? as usize;
        c[256 - TAU + n] = c[j];
        c[j] = 1 - 2 * (signs >> n & 1) as i32;
    }
    Some(c)
}

/// The transform of the challenge, or None if SampleInBall exceeds the bound of mldsa.
fn challenge(block: &[u8], signature: &[u8], ahead: &Ahead) -> Option<Poly> {
    let c = ball(block).or_else(|| {
        let (c, whole) = mldsa::sample::try_challenge(mldsa::Set::MlDsa65, signature);
        whole.then(|| c.map(|x| x as i32))
    })?;
    let mut c = core::array::from_fn(|i| from_i32(c.as_chunks().0[i]));
    ring::ntt(&mut c, ahead);
    Some(c)
}

/// The encoded high bits w1 that a signature gives, or None if it is malformed or its response is too long.
fn commitment(key: &Key, signature: &[u8], block: &[u8], next: &[Ahead]) -> Option<[V; 2 * K]> {
    let h = hints(&signature[HASH + 640 * L..])?;
    let mut z = [ZERO; L];
    for s in 0..L {
        let short;
        (z[s], short) = ring::response(signature, HASH + 640 * s);
        if !short {
            return None;
        }
        ring::ntt(&mut z[s], &next[s]);
    }
    let (c, mut w1) = (challenge(block, signature, &next[L])?, [_mm512_setzero_si512(); 2 * K]);
    for r in 0..K {
        let w = ring::row(&key.rows[r], &z, &c, &next[L + 1 + r]);
        for half in 0..2 {
            w1[2 * r + half] =
                from_u64(core::array::from_fn(|i| ring::use_hints(h[r][8 * half + i], w[8 * half + i])));
        }
    }
    Some(w1)
}

/// Checks up to eight signatures of the right length under the first keys. Further keys are only fetched ahead. A bit
/// is set for each signature that fails.
fn check_eight(keys: &[&Key], signed: &[Signed]) -> u8 {
    let (lanes, held) = (filled(signed), filled(&keys[..signed.len()]));
    let parts = |i: usize| {
        let one = &lanes[i];
        [&held[i].tr[..], &one.head[..2 * usize::from(one.headed)], one.ctx, one.message]
    };
    let c_tilde: [V; HASH / 8] = words(lanes.map(|one| one.signature));
    let blocks = sponge::by_lane(&sponge::absorb_words(RATE_256, &c_tilde, PAD));
    let (mut w1, mut failed) = ([[_mm512_setzero_si512(); 2 * K]; 8], 0);
    for lane in 0..signed.len() {
        let (block, next) = (blocks[lane].map(to_u8), keys[(lane + 1).min(keys.len() - 1)].parts());
        match commitment(keys[lane], signed[lane].signature, &block.as_flattened()[..8 * RATE_256], next) {
            Some(found) => w1[lane] = found,
            None => failed |= 1 << lane,
        }
    }
    let mut input = [_mm512_setzero_si512(); 8 + 16 * K];
    input[..8].copy_from_slice(&sponge::digest64(core::array::from_fn(parts)));
    for part in 0..2 * K {
        input[8 + 8 * part..][..8].copy_from_slice(&turn(core::array::from_fn(|lane| w1[lane][part])));
    }
    let again = sponge::absorb_words(RATE_256, &input, PAD);
    for i in 0..HASH / 8 {
        failed |= _mm512_cmpneq_epi64_mask(again[i], c_tilde[i]);
    }
    failed & (0xff >> (8 - signed.len()))
}

/// How many signatures from the first on have the right length.
fn sized(signed: &[Signed]) -> usize {
    signed.iter().take_while(|one| one.signature.len() == SIGNATURE_BYTES).count()
}

/// Checks signature i under key i, and gives the place of the first that fails. It panics on lists of unequal lengths.
pub fn check(keys: &[&Key], signed: &[Signed]) -> Result<(), usize> {
    assert_eq!(keys.len(), signed.len());
    let good = sized(signed);
    for (group, signed) in signed[..good].chunks(8).enumerate() {
        let failed = check_eight(&keys[8 * group..], signed);
        if failed != 0 {
            return Err(8 * group + failed.trailing_zeros() as usize);
        }
    }
    if good < signed.len() { Err(good) } else { Ok(()) }
}

/// The same call, with the same panic, for a verifier that keeps only the bytes of keys and expands eight at a time.
pub fn check_from_bytes(keys: &[&[u8]], signed: &[Signed]) -> Result<(), usize> {
    assert_eq!(keys.len(), signed.len());
    let good = keys.iter().take_while(|key| key.len() == KEY_BYTES).count().min(sized(signed));
    let mut held = vec![Key::EMPTY; 8];
    for (group, (keys, signed)) in keys[..good].chunks(8).zip(signed[..good].chunks(8)).enumerate() {
        let failed = expand_eight(keys, &mut held[..keys.len()]);
        let expanded: [&Key; 8] = core::array::from_fn(|lane| &held[lane]);
        let failed = failed | check_eight(&expanded, signed);
        if failed != 0 {
            return Err(8 * group + failed.trailing_zeros() as usize);
        }
    }
    if good < signed.len() { Err(good) } else { Ok(()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::{Set, Xof};

    fn plain(p: &Poly) -> mldsa::Poly {
        core::array::from_fn(|i| to_i32(p[i / 16])[i % 16] as u32)
    }

    #[test]
    fn keys_expand_as_in_mldsa() {
        let mut stream = Xof::labelled(b"keys").finish();
        let mut bytes = vec![[0; KEY_BYTES]; 43];
        bytes.iter_mut().for_each(|key| stream.squeeze(key));
        let keys = expand(&bytes.iter().map(|key| &key[..]).collect::<Vec<_>>()).unwrap();
        for (key, bytes) in keys.iter().zip(&bytes) {
            let want = mldsa::PublicKey::expand(Set::MlDsa65, bytes).unwrap();
            let rho = bytes[..32].try_into().unwrap();
            assert_eq!(key.tr, want.tr);
            for r in 0..K {
                let entry = |s: usize| plain(&key.rows[r].map(|registers| registers[s]));
                assert_eq!(entry(L), want.t1_hat[r]);
                (0..L).for_each(|s| assert_eq!(entry(s), mldsa::sample::expand_a_entry(&rho, r, s)));
            }
        }
    }

    #[test]
    fn a_challenge_is_that_of_mldsa_also_past_one_block() {
        for seed in 0..500u32 {
            let c_tilde = Xof::shake256().with(&seed.to_le_bytes()).digest64();
            let mut block = [0; 136];
            Xof::shake256().with(&c_tilde[..HASH]).finish().squeeze(&mut block);
            let mut want = mldsa::sample::challenge(Set::MlDsa65, &c_tilde);
            mldsa::ring::ntt(&mut want);
            assert!(ball(&block).is_some() && ball(&block[..56]).is_none());
            for bytes in [136, 56] {
                assert_eq!(
                    plain(&challenge(&block[..bytes], &c_tilde, &Key::EMPTY.parts()[0]).unwrap()),
                    want
                );
            }
        }
    }
}
