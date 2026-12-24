//! Keccak on several states side by side. Tests hold its streams equal to those of mldsa::keccak.
use zeroize::Zeroize;

/// States that run side by side.
pub const LANES: usize = if cfg!(target_feature = "avx512f") { 8 } else { 4 };
/// Words of a block of input or output.
pub const WORDS: usize = 17;
/// One word of each state.
pub type Lanes = [u64; LANES];

/// The start of KMAC's block for a key of 32 bytes: the rate, and then the length of 256 bits (SP 800-185, bytepad).
pub const KEY_HEAD: [u8; 5] = [1, 136, 2, 1, 0];
/// The end of KMACXOF's last block after 132 bytes of input: the length 0 of the output, and cSHAKE's padding.
pub const INPUT_TAIL: [u8; 4] = [0, 1, 0x04, 0x80];

/// The state of cSHAKE256 after a function name and a customization of at most 31 bytes each.
pub fn prefix(name: &str, label: &str) -> [u64; 25] {
    let (mut block, mut state, n) = ([0u8; 8 * WORDS], [0u64; 25], name.len());
    assert!(n < 32 && label.len() < 32);
    block[..4].copy_from_slice(&[1, 136, 1, 8 * n as u8]);
    block[4..4 + n].copy_from_slice(name.as_bytes());
    block[4 + n..6 + n].copy_from_slice(&[1, 8 * label.len() as u8]);
    block[6 + n..6 + n + label.len()].copy_from_slice(label.as_bytes());
    for i in 0..WORDS {
        state[i] = word(&block, i);
    }
    mldsa::keccak::keccak_p(&mut state, 24);
    state
}

/// The word at a place of a byte string.
#[inline(always)]
pub fn word(b: &[u8], at: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&b[8 * at..8 * at + 8]);
    u64::from_le_bytes(w)
}

/// The states, with room for the permutation.
#[repr(align(64))]
pub struct States {
    /// Word w of state l stands at [w][l].
    pub words: [Lanes; 25],
    between: [Lanes; 25],
}

impl Drop for States {
    fn drop(&mut self) {
        self.words.zeroize();
        self.between.zeroize();
    }
}

impl States {
    /// Zeros.
    pub fn new() -> States {
        States { words: [[0; LANES]; 25], between: [[0; LANES]; 25] }
    }

    /// Sets all states to one.
    pub fn start(&mut self, state: &[u64; 25]) {
        for i in 0..25 {
            self.words[i] = [state[i]; LANES];
        }
    }

    /// Adds a block of input to one state.
    pub fn absorb(&mut self, lane: usize, block: &[u8; 8 * WORDS]) {
        for i in 0..WORDS {
            self.words[i][lane] ^= word(block, i);
        }
    }

    /// Keccak-f on each state.
    pub fn permute(&mut self) {
        permute(&mut self.words, &mut self.between);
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
