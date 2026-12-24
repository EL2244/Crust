//! The Keccak permutation on words that hold one lane of one or more states.

/// Words of a block of SHAKE256.
pub const RATE: usize = 17;

/// One word of 64 bits for each state.
pub trait Word: Copy {
    /// The same word in all states.
    fn splat(x: u64) -> Self;
    /// self xor b.
    fn xor(self, b: Self) -> Self;
    /// self xor (not b and c).
    fn chi(self, b: Self, c: Self) -> Self;
    /// A turn to the left by N places, where M is 64 - N.
    fn turn<const N: i32, const M: i32>(self) -> Self;
}

impl Word for u64 {
    #[inline(always)]
    fn splat(x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn xor(self, b: u64) -> u64 {
        self ^ b
    }
    #[inline(always)]
    fn chi(self, b: u64, c: u64) -> u64 {
        self ^ (!b & c)
    }
    #[inline(always)]
    fn turn<const N: i32, const M: i32>(self) -> u64 {
        self.rotate_left(N as u32)
    }
}

/// The round constants (FIPS 202, Algorithms 5 and 6).
const RC: [u64; 24] = {
    let (mut out, mut r, mut i) = ([0u64; 24], 1u32, 0);
    while i < 7 * 24 {
        out[i / 7] |= ((r & 1) as u64) << ((1 << (i % 7)) - 1);
        r = (r << 1) ^ ((r >> 7) * 0x171);
        i += 1;
    }
    out
};

/// One round from a into o. Word x + 5 y holds the bits A[x, y, z].
#[inline(always)]
fn round<W: Word>(a: &[W; 25], o: &mut [W; 25], rc: u64) {
    macro_rules! column {
        ($x:literal) => {
            a[$x].xor(a[$x + 5]).xor(a[$x + 10]).xor(a[$x + 15]).xor(a[$x + 20])
        };
    }
    let c = [column!(0), column!(1), column!(2), column!(3), column!(4)];
    macro_rules! theta {
        ($x:literal) => {
            c[($x + 4) % 5].xor(c[($x + 1) % 5].turn::<1, 63>())
        };
    }
    let d = [theta!(0), theta!(1), theta!(2), theta!(3), theta!(4)];
    macro_rules! row {
        ($y:literal, $(($i:literal, $n:literal)),*) => {
            let b = [$(a[$i].xor(d[$i % 5]).turn::<$n, { 64 - $n }>()),*];
            o[5 * $y] = b[0].chi(b[1], b[2]);
            o[5 * $y + 1] = b[1].chi(b[2], b[3]);
            o[5 * $y + 2] = b[2].chi(b[3], b[4]);
            o[5 * $y + 3] = b[3].chi(b[4], b[0]);
            o[5 * $y + 4] = b[4].chi(b[0], b[1]);
        };
    }
    row!(0, (0, 0), (6, 44), (12, 43), (18, 21), (24, 14));
    row!(1, (3, 28), (9, 20), (10, 3), (16, 45), (22, 61));
    row!(2, (1, 1), (7, 6), (13, 25), (19, 8), (20, 18));
    row!(3, (4, 27), (5, 36), (11, 10), (17, 15), (23, 56));
    row!(4, (2, 62), (8, 55), (14, 39), (15, 41), (21, 2));
    o[0] = o[0].xor(W::splat(rc));
}

/// Fills out with blocks of 17 words, each after the last ROUNDS rounds of the 24. ROUNDS is even.
#[inline(always)]
pub fn squeeze<W: Word, const ROUNDS: usize>(state: &mut [W; 25], out: &mut [[W; RATE]]) {
    let mut between = *state;
    for block in out {
        for i in 12 - ROUNDS / 2..12 {
            round(state, &mut between, RC[2 * i]);
            round(&between, state, RC[2 * i + 1]);
        }
        block.copy_from_slice(&state[..RATE]);
    }
}

/// The same on one state.
#[inline(never)]
pub fn one<const ROUNDS: usize>(state: &mut [u64; 25], out: &mut [[u64; RATE]]) {
    squeeze::<u64, ROUNDS>(state, out);
}
