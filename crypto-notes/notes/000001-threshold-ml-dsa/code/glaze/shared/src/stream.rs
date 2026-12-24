//! Streams under seeds, four side by side. The stream of a seed, its group and an input is cSHAKE256 under a label,
//! on the seed (32 bytes), the group (8 bytes, one bit for each party) and the input, whose length the label fixes.
use crate::hash::Seed;
use zeroize::Zeroize;

/// Streams that run side by side.
pub const LANES: usize = 4;
/// Words of a block of output.
pub const WORDS: usize = 17;
/// The longest input: seed, group, input and padding fill one block.
pub const INPUT: usize = 95;
/// One word of each stream.
pub type Lanes = [u64; LANES];

/// The state of cSHAKE256 after its label.
pub struct Label([u64; 25]);

impl Label {
    /// For a label of at most 31 bytes.
    pub fn new(label: &str) -> Label {
        let s = label.as_bytes();
        assert!(!s.is_empty() && s.len() < 32);
        let mut block = [0u8; 8 * WORDS];
        block[..6].copy_from_slice(&[1, 136, 1, 0, 1, 8 * s.len() as u8]);
        block[6..6 + s.len()].copy_from_slice(s);
        let mut state = [0u64; 25];
        for i in 0..8 * WORDS {
            state[i / 8] |= (block[i] as u64) << (8 * (i % 8));
        }
        mldsa::keccak::keccak_p(&mut state, 24);
        Label(state)
    }
}

/// Four streams on one input.
#[repr(align(64))]
pub struct Four {
    state: [Lanes; 25],
    between: [Lanes; 25],
}

impl Drop for Four {
    fn drop(&mut self) {
        self.state.zeroize();
        self.between.zeroize();
    }
}

/// The word at a place of a byte string.
#[inline(always)]
fn word(b: &[u8], at: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&b[8 * at..8 * at + 8]);
    u64::from_le_bytes(w)
}

impl Label {
    /// The state with an input and the padding at their places, which all streams on this input share.
    pub fn on(&self, input: &[u8]) -> Start {
        assert!(input.len() <= INPUT);
        let mut tail = [0u8; INPUT + 1];
        tail[..input.len()].copy_from_slice(input);
        tail[input.len()] = 0x04;
        tail[INPUT] |= 0x80;
        let mut state = self.0;
        for i in 0..WORDS - 5 {
            state[5 + i] ^= word(&tail, i);
        }
        tail.zeroize();
        Start(state)
    }
}

/// A label with an input, which may be secret.
pub struct Start([u64; 25]);

impl Drop for Start {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Four {
    /// The streams of four seeds with their groups, before their first block.
    pub fn new(label: &Label, seeds: [&Seed; LANES], groups: [u64; LANES], input: &[u8]) -> Four {
        let mut out = Four::idle();
        out.start(&label.on(input), seeds, groups);
        out
    }

    /// Room for streams that start later.
    pub fn idle() -> Four {
        Four { state: [[0; LANES]; 25], between: [[0; LANES]; 25] }
    }

    /// Turns to the streams of other seeds.
    pub fn start(&mut self, start: &Start, seeds: [&Seed; LANES], groups: [u64; LANES]) {
        for i in 0..25 {
            self.state[i] = [start.0[i]; LANES];
        }
        self.seed(0, seeds[0], groups[0]);
        self.seed(1, seeds[1], groups[1]);
        self.seed(2, seeds[2], groups[2]);
        self.seed(3, seeds[3], groups[3]);
    }

    /// Adds a seed and its group to one lane.
    #[inline(always)]
    fn seed(&mut self, lane: usize, seed: &Seed, group: u64) {
        for i in 0..4 {
            self.state[i][lane] ^= word(seed, i);
        }
        self.state[4][lane] ^= group;
    }

    /// Four streams on 64 secret bytes: the first half is the seed of each, their numbers 0 to 3 stand for the groups, and
    /// the second half is the input.
    pub fn private(label: &str, secret: &[u8; 64]) -> Four {
        let mut seed = zeroize::Zeroizing::new([0u8; 32]);
        seed.copy_from_slice(&secret[..32]);
        Four::new(&Label::new(label), [&seed; LANES], [0, 1, 2, 3], &secret[32..])
    }

    /// Plain SHAKE256 on four inputs of one length in whole words, before their first block of output. Word w of input l
    /// stands at [w][l].
    pub fn shake256(input: &[Lanes]) -> Four {
        let mut out = Four { state: [[0; LANES]; 25], between: [[0; LANES]; 25] };
        for w in 0..input.len() {
            for l in 0..LANES {
                out.state[w % WORDS][l] ^= input[w][l];
            }
            if w % WORDS == WORDS - 1 {
                permute(&mut out.state, &mut out.between);
            }
        }
        for l in 0..LANES {
            out.state[input.len() % WORDS][l] ^= 0x1f;
            out.state[WORDS - 1][l] ^= 0x80 << 56;
        }
        out
    }

    /// cSHAKE256 under a label on four inputs of one block each, before their first block of output.
    pub fn labelled(label: &Label, input: &[Lanes; WORDS]) -> Four {
        let mut out = Four::idle();
        for i in 0..25 {
            out.state[i] = [label.0[i]; LANES];
        }
        for w in 0..WORDS {
            for l in 0..LANES {
                out.state[w][l] ^= input[w][l];
            }
        }
        permute(&mut out.state, &mut out.between);
        for l in 0..LANES {
            out.state[0][l] ^= 0x04;
            out.state[WORDS - 1][l] ^= 0x80 << 56;
        }
        out
    }

    /// The next block of each stream: word w of stream l stands at [w][l].
    pub fn block(&mut self) -> &[Lanes] {
        self.next()
    }

    /// The same, as an array.
    pub(crate) fn next(&mut self) -> &[Lanes; WORDS] {
        permute(&mut self.state, &mut self.between);
        self.state.split_first_chunk::<WORDS>().unwrap().0
    }
}

/// The round constants (FIPS 202, section 3.2.5).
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

/// One round from a into o. The loop over the lanes compiles to vector instructions.
#[inline(always)]
fn round(a: &[Lanes; 25], o: &mut [Lanes; 25], rc: u64) {
    for l in 0..LANES {
        let c0 = a[0][l] ^ a[5][l] ^ a[10][l] ^ a[15][l] ^ a[20][l];
        let c1 = a[1][l] ^ a[6][l] ^ a[11][l] ^ a[16][l] ^ a[21][l];
        let c2 = a[2][l] ^ a[7][l] ^ a[12][l] ^ a[17][l] ^ a[22][l];
        let c3 = a[3][l] ^ a[8][l] ^ a[13][l] ^ a[18][l] ^ a[23][l];
        let c4 = a[4][l] ^ a[9][l] ^ a[14][l] ^ a[19][l] ^ a[24][l];
        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);
        let b0 = a[0][l] ^ d0;
        let b1 = (a[6][l] ^ d1).rotate_left(44);
        let b2 = (a[12][l] ^ d2).rotate_left(43);
        let b3 = (a[18][l] ^ d3).rotate_left(21);
        let b4 = (a[24][l] ^ d4).rotate_left(14);
        o[0][l] = b0 ^ (!b1 & b2) ^ rc;
        o[1][l] = b1 ^ (!b2 & b3);
        o[2][l] = b2 ^ (!b3 & b4);
        o[3][l] = b3 ^ (!b4 & b0);
        o[4][l] = b4 ^ (!b0 & b1);
        let b0 = (a[3][l] ^ d3).rotate_left(28);
        let b1 = (a[9][l] ^ d4).rotate_left(20);
        let b2 = (a[10][l] ^ d0).rotate_left(3);
        let b3 = (a[16][l] ^ d1).rotate_left(45);
        let b4 = (a[22][l] ^ d2).rotate_left(61);
        o[5][l] = b0 ^ (!b1 & b2);
        o[6][l] = b1 ^ (!b2 & b3);
        o[7][l] = b2 ^ (!b3 & b4);
        o[8][l] = b3 ^ (!b4 & b0);
        o[9][l] = b4 ^ (!b0 & b1);
        let b0 = (a[1][l] ^ d1).rotate_left(1);
        let b1 = (a[7][l] ^ d2).rotate_left(6);
        let b2 = (a[13][l] ^ d3).rotate_left(25);
        let b3 = (a[19][l] ^ d4).rotate_left(8);
        let b4 = (a[20][l] ^ d0).rotate_left(18);
        o[10][l] = b0 ^ (!b1 & b2);
        o[11][l] = b1 ^ (!b2 & b3);
        o[12][l] = b2 ^ (!b3 & b4);
        o[13][l] = b3 ^ (!b4 & b0);
        o[14][l] = b4 ^ (!b0 & b1);
        let b0 = (a[4][l] ^ d4).rotate_left(27);
        let b1 = (a[5][l] ^ d0).rotate_left(36);
        let b2 = (a[11][l] ^ d1).rotate_left(10);
        let b3 = (a[17][l] ^ d2).rotate_left(15);
        let b4 = (a[23][l] ^ d3).rotate_left(56);
        o[15][l] = b0 ^ (!b1 & b2);
        o[16][l] = b1 ^ (!b2 & b3);
        o[17][l] = b2 ^ (!b3 & b4);
        o[18][l] = b3 ^ (!b4 & b0);
        o[19][l] = b4 ^ (!b0 & b1);
        let b0 = (a[2][l] ^ d2).rotate_left(62);
        let b1 = (a[8][l] ^ d3).rotate_left(55);
        let b2 = (a[14][l] ^ d4).rotate_left(39);
        let b3 = (a[15][l] ^ d0).rotate_left(41);
        let b4 = (a[21][l] ^ d1).rotate_left(2);
        o[20][l] = b0 ^ (!b1 & b2);
        o[21][l] = b1 ^ (!b2 & b3);
        o[22][l] = b2 ^ (!b3 & b4);
        o[23][l] = b3 ^ (!b4 & b0);
        o[24][l] = b4 ^ (!b0 & b1);
    }
}

/// Keccak-f on each lane, through a second state.
#[inline(never)]
fn permute(state: &mut [Lanes; 25], between: &mut [Lanes; 25]) {
    for i in 0..12 {
        round(state, between, RC[2 * i]);
        round(between, state, RC[2 * i + 1]);
    }
}

/// One stream, for pair keys: the same function as a lane of Four.
pub fn one(label: &str, seed: &Seed, group: u64, input: &[u8]) -> mldsa::keccak::Stream {
    mldsa::keccak::Xof::labelled(label.as_bytes()).with(seed).with(&group.to_le_bytes()).with(input).finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lanes_are_cshake256() {
        let seeds = [[1u8; 32], [2; 32], [3; 32], [4; 32]];
        for len in [0, 64, 68, INPUT] {
            let input = vec![7u8; len];
            let label = Label::new("pingo/test");
            let mut four =
                Four::new(&label, [&seeds[0], &seeds[1], &seeds[2], &seeds[3]], [5, 6, 7, 8], &input);
            let blocks: Vec<Vec<Lanes>> = (0..3).map(|_| four.block().to_vec()).collect();
            for lane in 0..LANES {
                let mut want = [0u8; 3 * 136];
                one("pingo/test", &seeds[lane], 5 + lane as u64, &input).squeeze(&mut want);
                let got: Vec<u8> = blocks.iter().flatten().flat_map(|w| w[lane].to_le_bytes()).collect();
                assert_eq!(got, want);
            }
        }
    }

    /// Three blocks of each lane.
    fn read(mut four: Four) -> Vec<Vec<u8>> {
        let blocks: Vec<Vec<Lanes>> = (0..3).map(|_| four.block().to_vec()).collect();
        (0..LANES).map(|l| blocks.iter().flatten().flat_map(|w| w[l].to_le_bytes()).collect()).collect()
    }

    #[test]
    fn the_other_starts_equal_the_plain_functions() {
        use mldsa::keccak::Xof;
        let words =
            |n: usize| (0..n as u64).map(|w| [0, 1, 2, 3].map(|l| ((w + 1) * 0x0101_0305) << l)).collect();
        let bytes = |v: &[Lanes], l: usize| v.iter().flat_map(|w| w[l].to_le_bytes()).collect::<Vec<u8>>();
        let plain = |x: Xof| {
            let mut out = vec![0u8; 3 * 136];
            x.finish().squeeze(&mut out);
            out
        };
        for n in [0, 1, 16, 17, 18, 34, 104] {
            let input: Vec<Lanes> = words(n);
            for (l, got) in read(Four::shake256(&input)).iter().enumerate() {
                assert_eq!(*got, plain(Xof::shake256().with(&bytes(&input, l))));
            }
        }
        let input: Vec<Lanes> = words(WORDS);
        let four = Four::labelled(&Label::new("pingo/test"), input[..].try_into().unwrap());
        for (l, got) in read(four).iter().enumerate() {
            assert_eq!(*got, plain(Xof::labelled(b"pingo/test").with(&bytes(&input, l))));
        }
        let secret: [u8; 64] = core::array::from_fn(|i| i as u8);
        for (l, got) in read(Four::private("pingo/test", &secret)).iter().enumerate() {
            let lane = (l as u64).to_le_bytes();
            assert_eq!(
                *got,
                plain(Xof::labelled(b"pingo/test").with(&secret[..32]).with(&lane).with(&secret[32..]))
            );
        }
    }
}
