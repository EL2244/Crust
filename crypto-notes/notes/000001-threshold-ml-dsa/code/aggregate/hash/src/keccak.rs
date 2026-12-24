//! Keccak-f on 1,600 bits (FIPS 202, section 3). Lane (x, y) of a state is word x + 5 y.
/// The round constants (section 3.2.5).
pub const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// One word of one or more states side by side, with the operations of a round.
pub trait Lanes: Copy {
    /// The word x in each state.
    fn splat(x: u64) -> Self;
    /// The exclusive or.
    fn xor(self, b: Self) -> Self;
    /// The exclusive or of three words.
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        self.xor(b.xor(c))
    }
    /// Rotates left by L bits. R is 64 - L, for types that rotate by two shifts.
    fn rol<const L: i32, const R: i32>(self) -> Self;
    /// self ^ (!b & c).
    fn chi(self, b: Self, c: Self) -> Self;
}
impl Lanes for u64 {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        x
    }
    #[inline(always)]
    fn xor(self, b: Self) -> Self {
        self ^ b
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        self.rotate_left(L as u32)
    }
    #[inline(always)]
    fn chi(self, b: Self, c: Self) -> Self {
        self ^ (!b & c)
    }
}

/// One round with the constant rc, written out lane by lane so that the state stays in registers.
#[inline(always)]
pub fn round<T: Lanes>(a: &[T; 25], rc: u64) -> [T; 25] {
    let c0 = a[0].xor3(a[5], a[10]).xor3(a[15], a[20]);
    let c1 = a[1].xor3(a[6], a[11]).xor3(a[16], a[21]);
    let c2 = a[2].xor3(a[7], a[12]).xor3(a[17], a[22]);
    let c3 = a[3].xor3(a[8], a[13]).xor3(a[18], a[23]);
    let c4 = a[4].xor3(a[9], a[14]).xor3(a[19], a[24]);
    let r0 = c0.rol::<1, 63>();
    let r1 = c1.rol::<1, 63>();
    let r2 = c2.rol::<1, 63>();
    let r3 = c3.rol::<1, 63>();
    let r4 = c4.rol::<1, 63>();
    let mut o = *a;
    let b0 = a[0].xor3(c4, r1);
    let b1 = a[6].xor3(c0, r2).rol::<44, 20>();
    let b2 = a[12].xor3(c1, r3).rol::<43, 21>();
    let b3 = a[18].xor3(c2, r4).rol::<21, 43>();
    let b4 = a[24].xor3(c3, r0).rol::<14, 50>();
    o[0] = b0.chi(b1, b2).xor(T::splat(rc));
    o[1] = b1.chi(b2, b3);
    o[2] = b2.chi(b3, b4);
    o[3] = b3.chi(b4, b0);
    o[4] = b4.chi(b0, b1);
    let b0 = a[3].xor3(c2, r4).rol::<28, 36>();
    let b1 = a[9].xor3(c3, r0).rol::<20, 44>();
    let b2 = a[10].xor3(c4, r1).rol::<3, 61>();
    let b3 = a[16].xor3(c0, r2).rol::<45, 19>();
    let b4 = a[22].xor3(c1, r3).rol::<61, 3>();
    o[5] = b0.chi(b1, b2);
    o[6] = b1.chi(b2, b3);
    o[7] = b2.chi(b3, b4);
    o[8] = b3.chi(b4, b0);
    o[9] = b4.chi(b0, b1);
    let b0 = a[1].xor3(c0, r2).rol::<1, 63>();
    let b1 = a[7].xor3(c1, r3).rol::<6, 58>();
    let b2 = a[13].xor3(c2, r4).rol::<25, 39>();
    let b3 = a[19].xor3(c3, r0).rol::<8, 56>();
    let b4 = a[20].xor3(c4, r1).rol::<18, 46>();
    o[10] = b0.chi(b1, b2);
    o[11] = b1.chi(b2, b3);
    o[12] = b2.chi(b3, b4);
    o[13] = b3.chi(b4, b0);
    o[14] = b4.chi(b0, b1);
    let b0 = a[4].xor3(c3, r0).rol::<27, 37>();
    let b1 = a[5].xor3(c4, r1).rol::<36, 28>();
    let b2 = a[11].xor3(c0, r2).rol::<10, 54>();
    let b3 = a[17].xor3(c1, r3).rol::<15, 49>();
    let b4 = a[23].xor3(c2, r4).rol::<56, 8>();
    o[15] = b0.chi(b1, b2);
    o[16] = b1.chi(b2, b3);
    o[17] = b2.chi(b3, b4);
    o[18] = b3.chi(b4, b0);
    o[19] = b4.chi(b0, b1);
    let b0 = a[2].xor3(c1, r3).rol::<62, 2>();
    let b1 = a[8].xor3(c2, r4).rol::<55, 9>();
    let b2 = a[14].xor3(c3, r0).rol::<39, 25>();
    let b3 = a[15].xor3(c4, r1).rol::<41, 23>();
    let b4 = a[21].xor3(c0, r2).rol::<2, 62>();
    o[20] = b0.chi(b1, b2);
    o[21] = b1.chi(b2, b3);
    o[22] = b2.chi(b3, b4);
    o[23] = b3.chi(b4, b0);
    o[24] = b4.chi(b0, b1);
    o
}

/// All 24 rounds.
#[inline(always)]
pub fn f1600<T: Lanes>(s: &mut [T; 25]) {
    let mut a = *s;
    for pair in RC.as_chunks::<2>().0 {
        a = round(&round(&a, pair[0]), pair[1])
    }
    *s = a
}

/// The first D words of the state after all 24 rounds.
#[inline(always)]
pub fn f1600_head<T: Lanes, const D: usize>(s: [T; 25]) -> [T; D] {
    let mut a = round(&s, RC[0]);
    for pair in RC[1..23].as_chunks::<2>().0 {
        a = round(&round(&a, pair[0]), pair[1])
    }
    head(&round(&a, RC[23]))
}

/// The first D words of a state.
#[inline(always)]
pub fn head<W: Copy, const D: usize>(s: &[W; 25]) -> [W; D] {
    let mut o = [s[0]; D];
    o.copy_from_slice(&s[..D]);
    o
}

/// A way to run Keccak-f on one or more states side by side.
pub trait States {
    /// One word of each state.
    type W: Copy;
    /// The word x in each state.
    fn splat(&self, x: u64) -> Self::W;
    /// The exclusive or.
    fn xor(&self, a: Self::W, b: Self::W) -> Self::W;
    /// All 24 rounds on each state.
    fn f1600(&self, s: &mut [Self::W; 25]);
    /// The first D words of each state after all 24 rounds.
    #[inline(always)]
    fn f1600_head<const D: usize>(&self, mut s: [Self::W; 25]) -> [Self::W; D] {
        self.f1600(&mut s);
        head(&s)
    }
}

/// The portable form: one state in plain words.
#[derive(Clone, Copy, Debug, Default)]
pub struct One;
impl States for One {
    type W = u64;
    #[inline(always)]
    fn splat(&self, x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn xor(&self, a: u64, b: u64) -> u64 {
        a ^ b
    }
    fn f1600(&self, s: &mut [u64; 25]) {
        f1600(s)
    }
}
