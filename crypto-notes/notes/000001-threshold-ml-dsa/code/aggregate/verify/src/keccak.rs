//! Keccak-p with n rounds (FIPS 202, section 3) on one state and on up to eight. With feature vector, eight states
//! run at once with AVX-512, four with AVX2 and two with NEON.
#[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "vector"))]
pub(crate) mod arm;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
pub(crate) mod x86;
use crate::shake::RC;
#[cfg(feature = "vector")]
use core::sync::atomic::AtomicU8;
#[cfg(feature = "vector")]
use core::sync::atomic::Ordering::Relaxed;

/// One word of one or more states side by side. The vector types are private to their modules, and only
/// functions that enable their instructions make values of them.
trait Lanes: Copy {
    fn xor(a: Self, b: Self) -> Self;
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self;
    /// a rotated left by L bits, with R = 64 - L.
    fn rol<const L: i32, const R: i32>(a: Self) -> Self;
    /// a ^ (!b & c).
    fn chi(a: Self, b: Self, c: Self) -> Self;
    fn splat(x: u64) -> Self;
}

/// One round for each constant: theta, rho and pi, chi, iota (section 3.2).
#[inline(always)]
fn rounds<T: Lanes>(s: &mut [T; 25], rc: &[u64]) {
    let [
        mut a0,
        mut a1,
        mut a2,
        mut a3,
        mut a4,
        mut a5,
        mut a6,
        mut a7,
        mut a8,
        mut a9,
        mut a10,
        mut a11,
        mut a12,
        mut a13,
        mut a14,
        mut a15,
        mut a16,
        mut a17,
        mut a18,
        mut a19,
        mut a20,
        mut a21,
        mut a22,
        mut a23,
        mut a24,
    ] = *s;
    for &k in rc {
        let c0 = T::xor5(a0, a5, a10, a15, a20);
        let c1 = T::xor5(a1, a6, a11, a16, a21);
        let c2 = T::xor5(a2, a7, a12, a17, a22);
        let c3 = T::xor5(a3, a8, a13, a18, a23);
        let c4 = T::xor5(a4, a9, a14, a19, a24);
        let d0 = T::xor(c4, T::rol::<1, 63>(c1));
        let d1 = T::xor(c0, T::rol::<1, 63>(c2));
        let d2 = T::xor(c1, T::rol::<1, 63>(c3));
        let d3 = T::xor(c2, T::rol::<1, 63>(c4));
        let d4 = T::xor(c3, T::rol::<1, 63>(c0));
        // Each row takes five words by pi, each rotated by its offset of rho.
        let b00 = T::xor(a0, d0);
        let b01 = T::rol::<44, 20>(T::xor(a6, d1));
        let b02 = T::rol::<43, 21>(T::xor(a12, d2));
        let b03 = T::rol::<21, 43>(T::xor(a18, d3));
        let b04 = T::rol::<14, 50>(T::xor(a24, d4));
        let b10 = T::rol::<28, 36>(T::xor(a3, d3));
        let b11 = T::rol::<20, 44>(T::xor(a9, d4));
        let b12 = T::rol::<3, 61>(T::xor(a10, d0));
        let b13 = T::rol::<45, 19>(T::xor(a16, d1));
        let b14 = T::rol::<61, 3>(T::xor(a22, d2));
        let b20 = T::rol::<1, 63>(T::xor(a1, d1));
        let b21 = T::rol::<6, 58>(T::xor(a7, d2));
        let b22 = T::rol::<25, 39>(T::xor(a13, d3));
        let b23 = T::rol::<8, 56>(T::xor(a19, d4));
        let b24 = T::rol::<18, 46>(T::xor(a20, d0));
        let b30 = T::rol::<27, 37>(T::xor(a4, d4));
        let b31 = T::rol::<36, 28>(T::xor(a5, d0));
        let b32 = T::rol::<10, 54>(T::xor(a11, d1));
        let b33 = T::rol::<15, 49>(T::xor(a17, d2));
        let b34 = T::rol::<56, 8>(T::xor(a23, d3));
        let b40 = T::rol::<62, 2>(T::xor(a2, d2));
        let b41 = T::rol::<55, 9>(T::xor(a8, d3));
        let b42 = T::rol::<39, 25>(T::xor(a14, d4));
        let b43 = T::rol::<41, 23>(T::xor(a15, d0));
        let b44 = T::rol::<2, 62>(T::xor(a21, d1));
        a0 = T::xor(T::chi(b00, b01, b02), T::splat(k));
        a1 = T::chi(b01, b02, b03);
        a2 = T::chi(b02, b03, b04);
        a3 = T::chi(b03, b04, b00);
        a4 = T::chi(b04, b00, b01);
        a5 = T::chi(b10, b11, b12);
        a6 = T::chi(b11, b12, b13);
        a7 = T::chi(b12, b13, b14);
        a8 = T::chi(b13, b14, b10);
        a9 = T::chi(b14, b10, b11);
        a10 = T::chi(b20, b21, b22);
        a11 = T::chi(b21, b22, b23);
        a12 = T::chi(b22, b23, b24);
        a13 = T::chi(b23, b24, b20);
        a14 = T::chi(b24, b20, b21);
        a15 = T::chi(b30, b31, b32);
        a16 = T::chi(b31, b32, b33);
        a17 = T::chi(b32, b33, b34);
        a18 = T::chi(b33, b34, b30);
        a19 = T::chi(b34, b30, b31);
        a20 = T::chi(b40, b41, b42);
        a21 = T::chi(b41, b42, b43);
        a22 = T::chi(b42, b43, b44);
        a23 = T::chi(b43, b44, b40);
        a24 = T::chi(b44, b40, b41);
    }
    *s = [
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21,
        a22, a23, a24,
    ];
}

impl Lanes for u64 {
    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        a ^ b
    }
    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        a ^ b ^ c ^ d ^ e
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(a: Self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        a.rotate_left(L as u32)
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        a ^ (!b & c)
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        x
    }
}

/// The last n rounds of Keccak-f on one state, n at most 24.
pub fn permute(s: &mut [u64; 25], n: usize) {
    let mut a = *s;
    rounds::<u64>(&mut a, &RC[24 - n..]);
    *s = a;
}

/// Whether the wide path is in use and the level of module cpu is 3, which holds AVX-512 VL.
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
pub(crate) fn narrow_vectors() -> bool {
    path() == 3 && crate::cpu::level() == 3
}
/// permute, in vector registers where that is faster.
pub(crate) fn permute_one(s: &mut [u64; 25], n: usize) {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if path() == 3 && crate::cpu::level() == 3 {
        // SAFETY: cpu::level() is 3 only where CPUID reports AVX-512 F and VL with what they imply, and XCR0
        // says that the operating system saves their registers (cpu::decide).
        unsafe { x86::one(s, &RC[24 - n..]) };
        return;
    }
    permute(s, n)
}
/// permute_wide for the states 0 to 3 alone.
pub(crate) fn permute_four(s: &mut Wide, live: u8, n: usize) {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if path() == 3 && crate::cpu::level() == 3 {
        // SAFETY: as in permute_one, and level 3 includes AVX2.
        return unsafe { x86::four_vl(s, &RC[24 - n..]) };
    }
    permute_wide(s, live & 15, n)
}

/// Eight states word by word: `s[w][k]` is word w of state k.
pub(crate) type Wide = [[u64; 8]; 25];

/// 0 before detection, then the path.
#[cfg(feature = "vector")]
static LEVEL: AtomicU8 = AtomicU8::new(0);
/// The path of the wide permutation: 1 for one state at a time, 2 for AVX2 or NEON, 3 for AVX-512 F.
#[cfg(feature = "vector")]
pub fn path() -> u8 {
    detected()
}
/// A path that this processor executes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Path(u8);
impl Path {
    pub(crate) fn current() -> Self {
        Self(path())
    }
    pub(crate) fn level(self) -> u8 {
        self.0
    }
}
#[cfg(feature = "vector")]
fn detected() -> u8 {
    match LEVEL.load(Relaxed) {
        0 => {
            let l = detect();
            LEVEL.store(l, Relaxed);
            l
        }
        l => l,
    }
}
/// The path that these words of CPUID and XCR0 allow.
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[doc(hidden)]
pub fn decide(l1_ecx: u32, l7_ebx: u32, xcr0: u64) -> u8 {
    // OSXSAVE, AVX and what it implies. Path 3 also needs FMA and F16C, which AVX-512 F implies.
    const LEVEL2: u32 = 1 | 1 << 9 | 1 << 19 | 1 << 20 | 1 << 27 | 1 << 28;
    const LEVEL3: u32 = 1 << 12 | 1 << 29;
    if l1_ecx & LEVEL2 != LEVEL2 {
        return 1;
    }
    let (ymm, zmm) = (xcr0 & 0x6 == 0x6, xcr0 & 0xe6 == 0xe6);
    let (avx2, f) = (l7_ebx >> 5 & 1 == 1, l7_ebx >> 16 & 1 == 1);
    if zmm && f && avx2 && l1_ecx & LEVEL3 == LEVEL3 {
        3
    } else if ymm && avx2 {
        2
    } else {
        1
    }
}
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
fn detect() -> u8 {
    use core::arch::x86_64::__cpuid;
    use core::arch::x86_64::__cpuid_count;
    use core::arch::x86_64::_xgetbv;
    #[target_feature(enable = "xsave")]
    unsafe fn xcr0() -> u64 {
        // SAFETY: called only after CPUID has reported XSAVE and OSXSAVE, which make XGETBV available.
        unsafe { _xgetbv(0) }
    }
    // SAFETY: CPUID exists on every x86_64 processor; leaf 7 is read only when leaf 0 reports it; XGETBV is
    // executed only when XSAVE and OSXSAVE say it may be.
    #[allow(unused_unsafe)]
    unsafe {
        let (max, l1) = (__cpuid(0).eax, __cpuid(1));
        if l1.ecx >> 27 & 1 == 0 || l1.ecx >> 26 & 1 == 0 {
            return 1;
        }
        let x = xcr0();
        let b7 = if max >= 7 { __cpuid_count(7, 0).ebx } else { 0 };
        decide(l1.ecx, b7, x)
    }
}
#[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "vector"))]
fn detect() -> u8 {
    2
}
#[cfg(all(
    feature = "vector",
    not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "neon")))
))]
fn detect() -> u8 {
    1
}

fn permute_on(path: Path, s: &mut Wide, live: u8, n: usize) {
    assert!(n <= 24, "at most 24 rounds");
    let level = path.0;
    let rc = &RC[24 - n..];
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    match level {
        3 => {
            // SAFETY: a path of level 3 exists only where CPUID reports AVX-512 F and the system saves its
            // registers.
            return unsafe { x86::eight(s, rc) };
        }
        2 => {
            for h in 0..2 {
                if live >> (4 * h) & 15 != 0 {
                    // SAFETY: a path of level 2 exists only where CPUID reports AVX2 and the system saves its
                    // registers, and 4 h is 0 or 4.
                    unsafe { x86::four(s, 4 * h, rc) }
                }
            }
            return;
        }
        _ => {}
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "vector"))]
    if level >= 2 {
        for p in 0..4 {
            if live >> (2 * p) & 3 != 0 {
                // SAFETY: 2 * p is even and below 8; NEON is part of the build's target (target_feature
                // neon).
                unsafe { arm::two(s, 2 * p, rc) }
            }
        }
        return;
    }
    let _ = level;
    for k in 0..8 {
        if live >> k & 1 == 1 {
            permute_state(s, k, rc)
        }
    }
}
/// The rounds on state k alone.
#[inline(always)]
fn permute_state(s: &mut Wide, k: usize, rc: &[u64]) {
    let mut a = [0; 25];
    for w in 0..25 {
        a[w] = s[w][k]
    }
    rounds::<u64>(&mut a, rc);
    for w in 0..25 {
        s[w][k] = a[w]
    }
}

/// The input of a sponge of rate R words. next writes the next block, padding included, or returns false at
/// the end.
pub(crate) trait Feed<const R: usize> {
    fn next(&mut self, blk: &mut [u64; R]) -> bool;
}

/// The last n rounds on the states whose bit of live is set. Other states may be permuted too.
pub(crate) fn permute_wide(s: &mut Wide, live: u8, n: usize) {
    permute_on(Path::current(), s, live, n)
}

/// Runs n sponges of rate R words, eight at a time. start(i) gives the input of sponge i and its first state,
/// and out takes the first words of each last state.
pub(crate) fn sponges<const R: usize, F: Feed<R>>(
    n: usize,
    rounds: usize,
    words: usize,
    start: impl FnMut(usize) -> (F, [u64; 25]),
    out: &mut [u64],
) {
    sponges_on(Path::current(), n, rounds, words, start, out)
}
fn sponges_on<const R: usize, F: Feed<R>>(
    path: Path,
    n: usize,
    rounds: usize,
    words: usize,
    mut start: impl FnMut(usize) -> (F, [u64; 25]),
    out: &mut [u64],
) {
    const { assert!(R >= 1 && R <= 25) }
    assert!(words <= 25 && rounds <= 24 && n.checked_mul(words).is_some_and(|w| out.len() >= w));
    let mut s: Wide = [[0; 8]; 25];
    let mut feed: [Option<F>; 8] = Default::default();
    let (mut job, mut next, mut live, mut blk) = ([0usize; 8], 0usize, 0u8, [0u64; R]);
    loop {
        for k in 0..8 {
            if live >> k & 1 == 1 {
                if feed[k].as_mut().is_some_and(|f| f.next(&mut blk)) {
                    for w in 0..R {
                        s[w][k] ^= blk[w]
                    }
                } else {
                    for (w, o) in out[job[k] * words..][..words].iter_mut().enumerate() {
                        *o = s[w][k]
                    }
                    (live, feed[k]) = (live & !(1 << k), None);
                }
            }
            if live >> k & 1 == 0 && next < n {
                let (mut f, init) = start(next);
                assert!(f.next(&mut blk), "a sponge's input is at least one block");
                for w in 0..25 {
                    s[w][k] = init[w]
                }
                for w in 0..R {
                    s[w][k] ^= blk[w]
                }
                (job[k], live, feed[k]) = (next, live | 1 << k, Some(f));
                next += 1;
            }
        }
        if live == 0 {
            return;
        }
        permute_on(path, &mut s, live, rounds);
    }
}

/// Writes block k over the first 16 words of state k and zero over the next word, then permutes four states.
pub(crate) fn overwrite_four(s: &mut Wide, blocks: [&[u64; 16]; 4], live: u8, n: usize) {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if path() >= 2 {
        // SAFETY: path() is 2 or more only where the processor executes AVX2 (decide).
        unsafe { x86::put_four(s, blocks) };
        return permute_four(s, live, n);
    }
    let [b0, b1, b2, b3] = blocks;
    put_one(s, 0, b0);
    put_one(s, 1, b1);
    put_one(s, 2, b2);
    put_one(s, 3, b3);
    s[16] = [0; 8];
    permute_four(s, live, n)
}

/// overwrite_four for eight states.
pub(crate) fn overwrite_eight(s: &mut Wide, blocks: [&[u64; 16]; 8], live: u8, n: usize) {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if path() == 3 {
        // SAFETY: path() is 3 only where the processor executes AVX-512 F (decide).
        unsafe { x86::put_eight(s, blocks) };
        return permute_wide(s, live, n);
    }
    let [b0, b1, b2, b3, b4, b5, b6, b7] = blocks;
    put_one(s, 0, b0);
    put_one(s, 1, b1);
    put_one(s, 2, b2);
    put_one(s, 3, b3);
    put_one(s, 4, b4);
    put_one(s, 5, b5);
    put_one(s, 6, b6);
    put_one(s, 7, b7);
    s[16] = [0; 8];
    permute_wide(s, live, n)
}
#[inline(always)]
fn put_one(s: &mut Wide, k: usize, block: &[u64; 16]) {
    for i in 0..16 {
        s[i][k] = block[i]
    }
}
/// Adds block k, as 17 words, to the first words of state k.
pub(crate) fn add_eight(s: &mut Wide, blocks: [&[u8; 136]; 8]) {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if path() == 3 {
        // SAFETY: path() is 3 only where the processor executes AVX-512 F (decide).
        return unsafe { x86::add_eight(s, blocks) };
    }
    let [b0, b1, b2, b3, b4, b5, b6, b7] = blocks;
    add_one(s, 0, b0);
    add_one(s, 1, b1);
    add_one(s, 2, b2);
    add_one(s, 3, b3);
    add_one(s, 4, b4);
    add_one(s, 5, b5);
    add_one(s, 6, b6);
    add_one(s, 7, b7)
}
/// Adds one block, as 17 words, to the first words of state k.
#[inline(always)]
pub(crate) fn add_one(s: &mut Wide, k: usize, block: &[u8; 136]) {
    for i in 0..17 {
        s[i][k] ^= crate::shake::le8(&block[8 * i..8 * i + 8])
    }
}

/// The default build permutes one state at a time.
#[cfg(not(feature = "vector"))]
#[inline(always)]
pub fn path() -> u8 {
    1
}

#[cfg(test)]
pub(crate) mod tests;
