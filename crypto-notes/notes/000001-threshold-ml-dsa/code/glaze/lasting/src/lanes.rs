//! TurboSHAKE256 on several inputs side by side, each one block after a common prefix.
use mldsa::keccak::keccak_p;
use zeroize::Zeroize;

/// Inputs that are hashed side by side. The results do not depend on it.
pub const LANES: usize = 4;
/// Bytes and words of a block.
const RATE: usize = 136;
const WORDS: usize = RATE / 8;
/// The domain byte.
pub const DOMAIN: u8 = 0x1f;

fn append(out: &mut Vec<u8>, fields: &[&[u8]], from: usize) {
    if from < fields.len() {
        out.extend_from_slice(fields[from]);
        append(out, fields, from + 1);
    }
}

/// The label, filled with zeros to 32 bytes, the fields, and zeros up to whole blocks.
pub fn prefix_bytes(label: &str, fields: &[&[u8]]) -> Vec<u8> {
    let mut out = label.as_bytes().to_vec();
    out.resize(32, 0);
    append(&mut out, fields, 0);
    out.resize(out.len().div_ceil(RATE) * RATE, 0);
    out
}

/// Word i of a string, low end first.
pub fn word(bytes: &[u8], i: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&bytes[8 * i..8 * i + 8]);
    u64::from_le_bytes(b)
}

/// Adds one block of the bytes to the state.
pub(crate) fn soak(state: &mut [u64; 25], bytes: &[u8], block: usize) {
    for w in 0..WORDS {
        state[w] ^= word(bytes, WORDS * block + w);
    }
}

/// Byte i of a stream that is read in order.
fn byte(state: &mut [u64; 25], i: usize) -> u8 {
    if i % RATE == 0 {
        keccak_p(state, 12);
    }
    (state[i % RATE / 8] >> (8 * (i % 8))) as u8
}

/// The state after a prefix of whole blocks: the label, filled with zeros to 32 bytes, the fields, and zeros.
#[derive(Clone)]
pub struct Prefix([u64; 25]);

impl Prefix {
    /// The state for a label of up to 32 bytes and these fields.
    pub fn new(label: &str, fields: &[&[u8]]) -> Prefix {
        Prefix::after(&prefix_bytes(label, fields))
    }

    fn after(bytes: &[u8]) -> Prefix {
        let mut state = [0u64; 25];
        for block in 0..bytes.len() / RATE {
            soak(&mut state, bytes, block);
            keccak_p(&mut state, 12);
        }
        Prefix(state)
    }

    /// One call alone: the stream on a word of eight bytes and a seed.
    pub fn squeeze(&self, head: u64, seed: &[u8; 32], out: &mut [u8]) {
        let mut state = self.0;
        state[0] ^= head;
        for w in 0..4 {
            state[1 + w] ^= word(seed, w);
        }
        state[5] ^= DOMAIN as u64;
        state[WORDS - 1] ^= 0x80 << 56;
        for i in 0..out.len() {
            out[i] = byte(&mut state, i);
        }
        state.zeroize();
    }
}

/// The expression for each of 0 to 4, written out so that all places and turns are constants.
macro_rules! five {
    ($x:ident => $e:expr) => {
        five!($x => $e; 0 1 2 3 4)
    };
    ($x:ident => $e:expr; $($value:literal)*) => {
        [$({ let $x = $value; $e }),*]
    };
}

/// The rotation of each word in a round.
const TURNS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The round constants of FIPS 202, Algorithm 5. TurboSHAKE takes the last twelve, and cSHAKE takes all 24.
const CONSTANTS: [u64; 24] = {
    let (mut constants, mut register, mut i) = ([0; 24], 1u8, 0);
    while i < 7 * 24 {
        constants[i / 7] |= (register as u64 & 1) << ((1 << (i % 7)) - 1);
        (register, i) = ((register << 1) ^ ((register >> 7) * 0x71), i + 1);
    }
    constants
};

/// Word w of state l stands at [w][l], so the loop over the states compiles to vector instructions.
type Words<const L: usize> = [[u64; L]; 25];

#[inline(always)]
fn row<const L: usize>(a: &Words<L>, d: &[u64; 5], next: &mut Words<L>, l: usize, y: usize) {
    let from = five!(x => (x + 3 * y) % 5 + 5 * x);
    let b = five!(x => (a[from[x]][l] ^ d[from[x] % 5]).rotate_left(TURNS[from[x]]));
    five!(x => next[x + 5 * y][l] = b[x] ^ !b[(x + 1) % 5] & b[(x + 2) % 5]);
}

#[inline(always)]
fn round<const L: usize>(a: &Words<L>, next: &mut Words<L>, constant: u64) {
    for l in 0..L {
        let c = five!(x => a[x][l] ^ a[x + 5][l] ^ a[x + 10][l] ^ a[x + 15][l] ^ a[x + 20][l]);
        let d = five!(x => c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        five!(y => row(a, &d, next, l, y));
        next[0][l] ^= constant;
    }
}

/// L states side by side. They are wiped when they are dropped.
pub struct Sponges<const L: usize> {
    /// The states. After a call, the first 17 words of each are its block of output.
    pub state: Words<L>,
    between: Words<L>,
}

impl<const L: usize> Drop for Sponges<L> {
    fn drop(&mut self) {
        self.state.zeroize();
        self.between.zeroize();
    }
}

impl<const L: usize> Sponges<L> {
    /// Empty states.
    pub fn empty() -> Self {
        Self { state: [[0; L]; 25], between: [[0; L]; 25] }
    }

    /// The first block of each stream, on the words heads[l] and the seeds whose word w is seeds[w][l].
    #[inline]
    pub fn start(&mut self, prefix: &Prefix, heads: &[u64; L], seeds: &[[u64; L]; 4]) {
        for w in 0..25 {
            self.state[w] = [prefix.0[w]; L];
        }
        for l in 0..L {
            self.state[0][l] ^= heads[l];
            for w in 0..4 {
                self.state[1 + w][l] ^= seeds[w][l];
            }
            self.state[5][l] ^= DOMAIN as u64;
            self.state[WORDS - 1][l] ^= 0x80 << 56;
        }
        self.next();
    }

    /// The next block of a sponge with all 24 rounds.
    #[inline(never)]
    pub fn whole(&mut self) {
        for i in 0..12 {
            round(&self.state, &mut self.between, CONSTANTS[2 * i]);
            round(&self.between, &mut self.state, CONSTANTS[2 * i + 1]);
        }
    }

    /// The next block.
    #[inline(never)]
    pub fn next(&mut self) {
        for i in 6..12 {
            round(&self.state, &mut self.between, CONSTANTS[2 * i]);
            round(&self.between, &mut self.state, CONSTANTS[2 * i + 1]);
        }
    }
}
