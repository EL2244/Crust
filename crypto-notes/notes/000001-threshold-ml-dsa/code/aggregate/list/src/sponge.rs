//! SHAKE on eight inputs at once. Register i holds word i of the eight states.
use crate::lanes::*;

/// Eight states of Keccak.
pub type States = [V; 25];

/// Words in a block of SHAKE128 and of SHAKE256.
pub const RATE_128: usize = 21;
pub const RATE_256: usize = 17;

const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

#[inline(always)]
fn xor3(a: V, b: V, c: V) -> V {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}

// Plane y of a round's output. Each triple names a place x, the word that pi sends to (x, y), and its rotation.
macro_rules! plane {
    ($out:ident, $a:ident, $c:ident, $r:ident, $y:expr, $(($x:expr, $l:expr, $rot:expr)),*) => {{
        let b = [$(_mm512_rol_epi64::<$rot>(xor3($a[$l], $c[($l % 5 + 4) % 5], $r[($l % 5 + 1) % 5]))),*];
        $($out[5 * $y + $x] = _mm512_ternarylogic_epi64::<0xd2>(b[$x], b[($x + 1) % 5], b[($x + 2) % 5]);)*
    }};
}

#[inline(always)]
fn round(a: &States, rc: u64) -> States {
    let c: [V; 5] = core::array::from_fn(|x| xor3(xor3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]));
    let r: [V; 5] = core::array::from_fn(|x| _mm512_rol_epi64::<1>(c[x]));
    let mut o = [_mm512_setzero_si512(); 25];
    plane!(o, a, c, r, 0, (0, 0, 0), (1, 6, 44), (2, 12, 43), (3, 18, 21), (4, 24, 14));
    plane!(o, a, c, r, 1, (0, 3, 28), (1, 9, 20), (2, 10, 3), (3, 16, 45), (4, 22, 61));
    plane!(o, a, c, r, 2, (0, 1, 1), (1, 7, 6), (2, 13, 25), (3, 19, 8), (4, 20, 18));
    plane!(o, a, c, r, 3, (0, 4, 27), (1, 5, 36), (2, 11, 10), (3, 17, 15), (4, 23, 56));
    plane!(o, a, c, r, 4, (0, 2, 62), (1, 8, 55), (2, 14, 39), (3, 15, 41), (4, 21, 2));
    o[0] = _mm512_xor_si512(o[0], _mm512_set1_epi64(rc as i64));
    o
}

/// Keccak-f on eight states.
#[inline(never)]
pub fn permute(states: &mut States) {
    let mut a = *states;
    for pair in RC.as_chunks::<2>().0 {
        a = round(&round(&a, pair[0]), pair[1]);
    }
    *states = a;
}

/// The states after eight inputs of equally many words, from which the first block of output can be read. The register
/// end holds each input's last word: fewer than seven bytes that are left, and then the byte 0x1f.
#[inline(always)]
pub fn absorb_words(rate: usize, words: &[V], end: V) -> States {
    let mut states = [_mm512_setzero_si512(); 25];
    let mut blocks = words.chunks_exact(rate);
    for block in &mut blocks {
        for i in 0..rate {
            states[i] = _mm512_xor_si512(states[i], block[i]);
        }
        permute(&mut states);
    }
    let rest = blocks.remainder();
    for i in 0..rest.len() {
        states[i] = _mm512_xor_si512(states[i], rest[i]);
    }
    states[rest.len()] = _mm512_xor_si512(states[rest.len()], end);
    states[rate - 1] = _mm512_xor_si512(states[rate - 1], _mm512_set1_epi64(i64::MIN));
    permute(&mut states);
    states
}

/// The first 64 bytes of SHAKE256 on eight inputs of any lengths, each given in parts.
pub fn digest64<const PARTS: usize>(inputs: [[&[u8]; PARTS]; 8]) -> [V; 8] {
    const RATE: usize = 8 * RATE_256;
    let (mut states, mut out) = ([_mm512_setzero_si512(); 25], [_mm512_setzero_si512(); 8]);
    let (mut left, mut open) = (inputs, 0xffu8);
    while open != 0 {
        // Three windows of 64 bytes hold a block.
        let (mut blocks, mut ended) = ([[0u8; 192]; 8], 0u8);
        for lane in (0..8).filter(|lane| open >> lane & 1 == 1) {
            let mut filled = 0;
            for part in &mut left[lane] {
                let (taken, rest) = part.split_at(part.len().min(RATE - filled));
                blocks[lane][filled..filled + taken.len()].copy_from_slice(taken);
                (filled, *part) = (filled + taken.len(), rest);
            }
            if filled < RATE {
                blocks[lane][filled] = 0x1f;
                blocks[lane][RATE - 1] |= 0x80;
                ended |= 1 << lane;
            }
        }
        for third in 0..3 {
            let words = turn(core::array::from_fn(|lane| window(&blocks[lane], 64 * third)));
            for i in 0..8 {
                states[8 * third + i] = _mm512_xor_si512(states[8 * third + i], words[i]);
            }
        }
        permute(&mut states);
        for i in 0..8 {
            out[i] = _mm512_mask_blend_epi64(ended, out[i], states[i]);
        }
        open &= !ended;
    }
    out
}

/// The first 24 words of each state, in three registers.
#[inline(always)]
pub fn by_lane(states: &States) -> [[V; 3]; 8] {
    let thirds: [[V; 8]; 3] = core::array::from_fn(|t| turn(core::array::from_fn(|i| states[8 * t + i])));
    core::array::from_fn(|lane| [thirds[0][lane], thirds[1][lane], thirds[2][lane]])
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Xof;

    fn bytes(seed: usize, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        Xof::shake128().with(&seed.to_le_bytes()).finish().squeeze(&mut out);
        out
    }

    #[test]
    fn digests_of_unequal_lengths_are_those_of_shake256() {
        for first in 0..420 {
            let inputs: [Vec<u8>; 8] = core::array::from_fn(|lane| bytes(lane, (first + 67 * lane) % 420));
            let parts = core::array::from_fn(|lane| {
                let (a, rest) = inputs[lane].split_at(inputs[lane].len() / 3);
                let (b, c) = rest.split_at(rest.len().min(lane));
                [a, b, c]
            });
            for (digest, input) in turn(digest64(parts)).into_iter().zip(&inputs) {
                assert_eq!(to_u8(digest), Xof::shake256().with(input).digest64());
            }
        }
    }

    #[test]
    fn whole_words_give_the_stream_of_each_lane() {
        for (rate, count) in [RATE_128, RATE_256].into_iter().flat_map(|r| (0..45).map(move |c| (r, c))) {
            let inputs: [Vec<u8>; 8] = core::array::from_fn(|lane| bytes(lane, 8 * count));
            let word = |lane: usize, i: usize| u64::from_le_bytes(inputs[lane].as_chunks().0[i]);
            let words: Vec<V> = (0..count).map(|i| from_u64(core::array::from_fn(|l| word(l, i)))).collect();
            let mut states = absorb_words(rate, &words, from_u64([0x1f0907; 8]));
            let first = by_lane(&states);
            permute(&mut states);
            for (lane, second) in by_lane(&states).into_iter().enumerate() {
                let xof = if rate == RATE_128 { Xof::shake128() } else { Xof::shake256() };
                let mut want = vec![0; 16 * rate];
                xof.with(&inputs[lane]).with(&[7, 9]).finish().squeeze(&mut want);
                let block = |of: [V; 3]| of.map(to_u8).as_flattened()[..8 * rate].to_vec();
                assert_eq!([block(first[lane]), block(second)].concat(), want);
            }
        }
    }
}
