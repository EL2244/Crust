//! Keccak-f[1600] (FIPS 202), on one state and on four states at once.

/// Four independent 64-bit words, one per lane.
pub type X4 = [u64; 4];

pub(crate) const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// One round: theta, rho, pi, chi, iota. Word (x, y) of the state is at x + 5 y.
#[inline(always)]
pub(crate) fn round(a: &[u64; 25], rc: u64) -> [u64; 25] {
    let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];
    let d0 = c4 ^ c1.rotate_left(1);
    let d1 = c0 ^ c2.rotate_left(1);
    let d2 = c1 ^ c3.rotate_left(1);
    let d3 = c2 ^ c4.rotate_left(1);
    let d4 = c3 ^ c0.rotate_left(1);
    let b0 = (a[0] ^ d0).rotate_left(0);
    let b1 = (a[6] ^ d1).rotate_left(44);
    let b2 = (a[12] ^ d2).rotate_left(43);
    let b3 = (a[18] ^ d3).rotate_left(21);
    let b4 = (a[24] ^ d4).rotate_left(14);
    let b5 = (a[3] ^ d3).rotate_left(28);
    let b6 = (a[9] ^ d4).rotate_left(20);
    let b7 = (a[10] ^ d0).rotate_left(3);
    let b8 = (a[16] ^ d1).rotate_left(45);
    let b9 = (a[22] ^ d2).rotate_left(61);
    let b10 = (a[1] ^ d1).rotate_left(1);
    let b11 = (a[7] ^ d2).rotate_left(6);
    let b12 = (a[13] ^ d3).rotate_left(25);
    let b13 = (a[19] ^ d4).rotate_left(8);
    let b14 = (a[20] ^ d0).rotate_left(18);
    let b15 = (a[4] ^ d4).rotate_left(27);
    let b16 = (a[5] ^ d0).rotate_left(36);
    let b17 = (a[11] ^ d1).rotate_left(10);
    let b18 = (a[17] ^ d2).rotate_left(15);
    let b19 = (a[23] ^ d3).rotate_left(56);
    let b20 = (a[2] ^ d2).rotate_left(62);
    let b21 = (a[8] ^ d3).rotate_left(55);
    let b22 = (a[14] ^ d4).rotate_left(39);
    let b23 = (a[15] ^ d0).rotate_left(41);
    let b24 = (a[21] ^ d1).rotate_left(2);
    [
        b0 ^ (!b1 & b2) ^ rc,
        b1 ^ (!b2 & b3),
        b2 ^ (!b3 & b4),
        b3 ^ (!b4 & b0),
        b4 ^ (!b0 & b1),
        b5 ^ (!b6 & b7),
        b6 ^ (!b7 & b8),
        b7 ^ (!b8 & b9),
        b8 ^ (!b9 & b5),
        b9 ^ (!b5 & b6),
        b10 ^ (!b11 & b12),
        b11 ^ (!b12 & b13),
        b12 ^ (!b13 & b14),
        b13 ^ (!b14 & b10),
        b14 ^ (!b10 & b11),
        b15 ^ (!b16 & b17),
        b16 ^ (!b17 & b18),
        b17 ^ (!b18 & b19),
        b18 ^ (!b19 & b15),
        b19 ^ (!b15 & b16),
        b20 ^ (!b21 & b22),
        b21 ^ (!b22 & b23),
        b22 ^ (!b23 & b24),
        b23 ^ (!b24 & b20),
        b24 ^ (!b20 & b21),
    ]
}

/// The permutation.
pub fn f1600(a: &mut [u64; 25]) {
    sylvanite_ct::avx2! { a =>
        let mut i = 0;
        while i < 24 {
            *a = round(a, RC[i]);
            i += 1;
        }
    }
}

/// The state held in lane `l`.
#[inline(always)]
pub(crate) fn lane(a: &[X4; 25], l: usize) -> [u64; 25] {
    let mut r = [0u64; 25];
    let mut i = 0;
    while i < 25 {
        r[i] = a[i][l];
        i += 1;
    }
    r
}

#[inline(always)]
pub(crate) fn set_lane(e: &mut [X4; 25], l: usize, r: &[u64; 25]) {
    let mut i = 0;
    while i < 25 {
        e[i][l] = r[i];
        i += 1;
    }
}

/// One round in every lane. LLVM vectorises the loop over the lanes.
#[inline(always)]
fn round4(a: &[X4; 25], e: &mut [X4; 25], rc: u64) {
    let mut l = 0;
    while l < 4 {
        let r = round(&lane(a, l), rc);
        set_lane(e, l, &r);
        l += 1;
    }
}

/// The permutation on four states: `a[i][l]` is word `i` of state `l`.
pub fn f1600x4(a: &mut [X4; 25]) {
    sylvanite_ct::avx512! { a =>
        let mut e = *a;
        let mut i = 0;
        while i < 24 {
            round4(a, &mut e, RC[i]);
            round4(&e, a, RC[i + 1]);
            i += 2;
        }
    }
}
