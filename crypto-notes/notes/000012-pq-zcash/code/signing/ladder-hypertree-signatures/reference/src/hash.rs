//! One primitive: output block t of keyed BLAKE3 on a 64-byte message = one compression.
pub type Dg = [u64; 4];
pub type Blk = [u64; 8];
const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const fn sched() -> [[usize; 16]; 7] { let mut s = [[0; 16]; 7]; let mut i = 0; while i < 16 { s[0][i] = i; i += 1; }
    let mut r = 1; while r < 7 { let mut i = 0; while i < 16 { s[r][i] = s[r - 1][PERM[i]]; i += 1; } r += 1; } s }
const S: [[usize; 16]; 7] = sched();
thread_local!(static N: core::cell::Cell<u64> = const { core::cell::Cell::new(0) });
/// Compressions made by f on this thread (instrumentation).
pub fn count<T>(f: impl FnOnce() -> T) -> (T, u64) { let a = N.get(); let r = f(); (r, N.get() - a) }
/// The number of compressions so far.
pub fn now() -> u64 { N.get() }
#[inline] pub fn xof(t: u64, k: &Dg, m: &Blk) -> Blk {
    debug_assert!(t >> 58 == 0); N.set(N.get() + 1);
    let k: [u32; 8] = core::array::from_fn(|i| (k[i / 2] >> (32 * (i % 2))) as u32);
    let m: [u32; 16] = core::array::from_fn(|i| (m[i / 2] >> (32 * (i % 2))) as u32);
    let mut v = [k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],IV[0],IV[1],IV[2],IV[3],t as u32,(t >> 32) as u32,64,27];
    macro_rules! g { ($r:expr,$g:expr,$a:expr,$b:expr,$c:expr,$d:expr) => {
        v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add(m[S[$r][2 * $g]]); v[$d] = (v[$d] ^ v[$a]).rotate_right(16);
        v[$c] = v[$c].wrapping_add(v[$d]); v[$b] = (v[$b] ^ v[$c]).rotate_right(12);
        v[$a] = v[$a].wrapping_add(v[$b]).wrapping_add(m[S[$r][2 * $g + 1]]); v[$d] = (v[$d] ^ v[$a]).rotate_right(8);
        v[$c] = v[$c].wrapping_add(v[$d]); v[$b] = (v[$b] ^ v[$c]).rotate_right(7); } }
    macro_rules! r { ($r:expr) => { g!($r,0,0,4,8,12); g!($r,1,1,5,9,13); g!($r,2,2,6,10,14); g!($r,3,3,7,11,15);
        g!($r,4,0,5,10,15); g!($r,5,1,6,11,12); g!($r,6,2,7,8,13); g!($r,7,3,4,9,14); } }
    r!(0); r!(1); r!(2); r!(3); r!(4); r!(5); r!(6);
    let o: [u32; 16] = core::array::from_fn(|i| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ k[i - 8] });
    let mut z: Blk = core::array::from_fn(|i| o[2 * i] as u64 | (o[2 * i + 1] as u64) << 32);
    let f = F.get(); if f.0 == N.get() { z[f.1 as usize / 64] ^= 1 << (f.1 % 64); } z
}
#[inline] pub fn h(t: u64, k: &Dg, m: &Blk) -> Dg { let o = xof(t, k, m); [o[0], o[1], o[2], o[3]] }
pub fn cat(a: &Dg, b: &Dg) -> Blk { [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]] }
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg { h(t, a, &cat(b, c)) }
/// tweak = tag(4) | row(10) | address(44)
pub const fn tw(tag: u64, row: u64, addr: u64) -> u64 { tag << 54 | row << 44 | addr }
/// Tags below 8 belong to the proof system and tag 11 to policies and payments. With the feature "tower", nodes and messages share its tags 1 and 2.
pub const T_NODE: u64 = if cfg!(feature = "tower") { 1 } else { 8 }; pub const T_MSG: u64 = T_NODE + 1; pub const T_PRF: u64 = 10; pub const T_KDF: u64 = 12; pub const T_TR: u64 = 13;
pub fn kdf(k: &Dg, purpose: u64, a: &Dg, b: &Dg) -> Dg { h3(tw(T_KDF, purpose, 0), k, a, b) }
pub const Z: Dg = [0; 4];
/// Deterministic test randomness (not counted against any party when used outside count()).
pub struct Rng(pub Dg, pub u64);
impl Rng { pub fn new(s: u64) -> Rng { Rng([s, 1, 2, 3], 0) }
    pub fn dg(&mut self) -> Dg { self.1 += 1; h(0, &self.0, &[self.1, 0, 0, 0, 0, 0, 0, 0]) }
    pub fn below(&mut self, n: u64) -> u64 { self.dg()[0] % n } }
pub fn uncounted<T>(f: impl FnOnce() -> T) -> T { let (a, b) = (N.get(), F.replace((0, 0))); let r = f(); N.set(a); F.set(b); r }
thread_local!(static F: core::cell::Cell<(u64, u32)> = const { core::cell::Cell::new((0, 0)) });
/// Fault hook: flip an output bit of the i-th call from now.
pub fn arm(f: Option<(u64, u32)>) { F.set(f.map_or((0, 0), |(i, b)| (N.get() + 1 + i, b))); }
