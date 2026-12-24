//! Masks, salts and leaf keys from BLAKE2b (standard-parts A.1, A.11).
use base::{bytes, Dg};
use prover::hash::prg;
use rayon::prelude::*;
use std::arch::x86_64::*;
use values::suite::{Suite, NET};

const IV: [u64; 8] = [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179];
const SIGMA: [[usize; 16]; 10] = [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4], [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13], [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11], [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5], [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]];

/// Outputs first..first + 8 of keyed BLAKE2b-512 on empty input. Each is one compression of the key's block m, from the
/// state h with the output's number in the salt.
unsafe fn eight(h: &[u64; 8], m: &[u64; 16], first: u64, out: &mut [u64]) {
    let all = |x: u64| _mm512_set1_epi64(x as i64);
    let mut state = h.map(all);
    state[4] = _mm512_xor_si512(state[4], _mm512_add_epi64(all(first), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)));
    let mut v: [__m512i; 16] = std::array::from_fn(|i| if i < 8 { state[i] } else { all(IV[i - 8] ^ [0, 0, 0, 0, 128, 0, !0, 0][i - 8]) });
    macro_rules! half { ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $r:expr, $s:expr) => {
        v[$a] = _mm512_add_epi64(_mm512_add_epi64(v[$a], all($x)), v[$b]);
        v[$d] = _mm512_ror_epi64::<$r>(_mm512_xor_si512(v[$d], v[$a]));
        v[$c] = _mm512_add_epi64(v[$c], v[$d]);
        v[$b] = _mm512_ror_epi64::<$s>(_mm512_xor_si512(v[$b], v[$c]));
    } }
    macro_rules! g { ($r:expr, $i:expr, $a:expr, $b:expr, $c:expr, $d:expr) => {
        half!($a, $b, $c, $d, m[SIGMA[$r % 10][2 * $i]], 32, 24);
        half!($a, $b, $c, $d, m[SIGMA[$r % 10][2 * $i + 1]], 16, 63);
    } }
    macro_rules! rounds { ($($r:expr),*) => { $(
        g!($r, 0, 0, 4, 8, 12); g!($r, 1, 1, 5, 9, 13); g!($r, 2, 2, 6, 10, 14); g!($r, 3, 3, 7, 11, 15);
        g!($r, 4, 0, 5, 10, 15); g!($r, 5, 1, 6, 11, 12); g!($r, 6, 2, 7, 8, 13); g!($r, 7, 3, 4, 9, 14);
    )* } }
    rounds!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11);
    let place = _mm512_setr_epi64(0, 8, 16, 24, 32, 40, 48, 56);
    for i in 0..8 { _mm512_i64scatter_epi64::<8>(out.as_mut_ptr().add(i) as _, place, _mm512_ternarylogic_epi64::<0x96>(state[i], v[i], v[i + 8])); }
}
/// F(key; tag) on empty input, n words.
pub fn expand(key: &[u8], tag: &str, n: usize) -> Vec<u64> {
    assert!((1..=64).contains(&key.len()));
    let (mut person, mut m, mut h) = ([0u8; 16], [0; 16], IV);
    person[0] = b'F';
    person[1..15][..tag.len()].copy_from_slice(tag.as_bytes());
    person[15] = NET;
    let (person, key_words) = (base::words(&person), base::words(key));
    m[..key_words.len()].copy_from_slice(&key_words);
    for (i, x) in [(0, 0x0101_0040 | (key.len() as u64) << 8), (5, 8 * n as u64), (6, person[0]), (7, person[1])] { h[i] ^= x; }
    // room for the leaf key, which follows the salts
    let mut out = Vec::with_capacity(n + 256);
    unsafe { out.set_len(n.next_multiple_of(64)) };
    out.par_chunks_mut(64).with_min_len(256).enumerate().for_each(|(i, o)| unsafe { eight(&h, &m, 8 * i as u64, o) });
    out.truncate(n);
    out
}
/// The hashes from which a registry of the standard-parts design draws.
pub const STANDARD: step::Hashes = step::Hashes { h2: |tag, x, n| Suite::Standard.h2n(tag, x, n),
    f: |key, tag, x, n| if x.is_empty() { expand(key, tag, n) } else { base::words(&Suite::Standard.fnn(key, tag, &[x], 8 * n)) } };
/// The seed is stretched to the 64 bytes of pc, under which all of a proof's random words are one call of F.
pub fn blake2b(seed: &Dg, n: usize) -> Vec<u64> { expand(&Suite::Standard.h2n("pc", &[&bytes(seed)], 64), "mask", n) }
/// The same words from keyed BLAKE3, for comparison.
pub fn blake3(seed: &Dg, n: usize) -> Vec<u64> { prg(seed, 4, n) }

#[test]
fn expand_is_f() {
    for n in [1, 8, 9, 2048, 5000] { assert_eq!(bytes(&expand(&[7; 64], "mask", n)), Suite::Standard.fnn(&[7; 64], "mask", &[], 8 * n)); }
}
