//! Eight Keccak sponges side by side, on the widest vectors that the build allows.
#[allow(unused_imports)]
use std::arch::x86_64::*;

/// Word `i` of the state of sponge `l` is `s[i][l]`.
pub type State8 = [[u64; 8]; 25];

trait Lanes: Copy {
    const W: usize;
    fn xor(self, b: Self) -> Self;
    /// !self & b
    fn andn(self, b: Self) -> Self;
    /// Rotates left by L, where R = 64 - L.
    fn rol<const L: i32, const R: i32>(self) -> Self;
    fn splat(x: u64) -> Self;
}
impl Lanes for u64 {
    const W: usize = 1;
    #[inline(always)] fn xor(self, b: u64) -> u64 { self ^ b }
    #[inline(always)] fn andn(self, b: u64) -> u64 { !self & b }
    #[inline(always)] fn rol<const L: i32, const R: i32>(self) -> u64 { self.rotate_left(L as u32) }
    #[inline(always)] fn splat(x: u64) -> u64 { x }
}
#[cfg(target_feature = "avx2")]
impl Lanes for __m256i {
    const W: usize = 4;
    #[inline(always)] fn xor(self, b: Self) -> Self { unsafe { _mm256_xor_si256(self, b) } }
    #[inline(always)] fn andn(self, b: Self) -> Self { unsafe { _mm256_andnot_si256(self, b) } }
    #[inline(always)] fn rol<const L: i32, const R: i32>(self) -> Self {
        unsafe { _mm256_or_si256(_mm256_slli_epi64::<L>(self), _mm256_srli_epi64::<R>(self)) }
    }
    #[inline(always)] fn splat(x: u64) -> Self { unsafe { _mm256_set1_epi64x(x as i64) } }
}
#[cfg(target_feature = "avx512f")]
impl Lanes for __m512i {
    const W: usize = 8;
    #[inline(always)] fn xor(self, b: Self) -> Self { unsafe { _mm512_xor_si512(self, b) } }
    #[inline(always)] fn andn(self, b: Self) -> Self { unsafe { _mm512_andnot_si512(self, b) } }
    #[inline(always)] fn rol<const L: i32, const R: i32>(self) -> Self { unsafe { _mm512_rol_epi64::<L>(self) } }
    #[inline(always)] fn splat(x: u64) -> Self { unsafe { _mm512_set1_epi64(x as i64) } }
}
#[cfg(target_feature = "avx512f")]
type V = __m512i;
#[cfg(all(target_feature = "avx2", not(target_feature = "avx512f")))]
type V = __m256i;
#[cfg(not(target_feature = "avx2"))]
type V = u64;

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

#[inline(always)]
fn rounds<T: Lanes>(a: &mut [T; 25]) {
    for rc in RC {
        macro_rules! column { ($x:literal) => { a[$x].xor(a[$x + 5]).xor(a[$x + 10]).xor(a[$x + 15]).xor(a[$x + 20]) } }
        let c = [column!(0), column!(1), column!(2), column!(3), column!(4)];
        macro_rules! theta { ($x:literal) => { c[($x + 4) % 5].xor(c[($x + 1) % 5].rol::<1, 63>()) } }
        let d = [theta!(0), theta!(1), theta!(2), theta!(3), theta!(4)];
        let mut b = [a[0].xor(d[0]); 25];
        macro_rules! rho_pi { ($(($to:literal, $from:literal, $r:literal))*) => {
            $(b[$to] = a[$from].xor(d[$from % 5]).rol::<$r, { 64 - $r }>();)*
        } }
        rho_pi! {
            (10, 1, 1) (20, 2, 62) (5, 3, 28) (15, 4, 27) (16, 5, 36) (1, 6, 44)
            (11, 7, 6) (21, 8, 55) (6, 9, 20) (7, 10, 3) (17, 11, 10) (2, 12, 43)
            (12, 13, 25) (22, 14, 39) (23, 15, 41) (8, 16, 45) (18, 17, 15) (3, 18, 21)
            (13, 19, 8) (14, 20, 18) (24, 21, 2) (9, 22, 61) (19, 23, 56) (4, 24, 14)
        }
        macro_rules! chi { ($($y:literal)*) => { $(
            a[$y] = b[$y].xor(b[$y + 1].andn(b[$y + 2]));
            a[$y + 1] = b[$y + 1].xor(b[$y + 2].andn(b[$y + 3]));
            a[$y + 2] = b[$y + 2].xor(b[$y + 3].andn(b[$y + 4]));
            a[$y + 3] = b[$y + 3].xor(b[$y + 4].andn(b[$y]));
            a[$y + 4] = b[$y + 4].xor(b[$y].andn(b[$y + 1]));
        )* } }
        chi!(0 5 10 15 20);
        a[0] = a[0].xor(T::splat(rc));
    }
}

/// Keccak-f[1600] on all eight states.
pub fn permute8(s: &mut State8) {
    for part in 0..8 / V::W {
        let at = |s: &mut State8, i: usize| unsafe { s[i].as_mut_ptr().add(part * V::W) as *mut V };
        let mut a: [V; 25] = std::array::from_fn(|i| unsafe { at(s, i).read_unaligned() });
        rounds(&mut a);
        for i in 0..25 { unsafe { at(s, i).write_unaligned(a[i]) } }
    }
}

/// Absorbs eight messages of M bytes, each shorter than the rate, into copies of `start`, pads them and permutes.
#[inline(always)]
pub fn absorb8<const M: usize>(start: &[u64; 25], rate: usize, domain: u8, msg: &[[u8; M]; 8]) -> State8 {
    assert!(M < rate);
    let mut s = start.map(|w| [w; 8]);
    for (l, m) in msg.iter().enumerate() {
        let mut block = [0u8; 168];
        block[..M].copy_from_slice(m);
        block[M] = domain;
        for i in 0..=M / 8 { s[i][l] ^= u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()); }
    }
    for w in &mut s[rate / 8 - 1] { *w ^= 1 << 63; }
    permute8(&mut s);
    s
}

/// The first L bytes of each state.
#[inline(always)]
pub fn read8<const L: usize>(s: &State8) -> [[u8; L]; 8] {
    let mut o = [[0; L]; 8];
    for (l, out) in o.iter_mut().enumerate() {
        for (i, c) in out.chunks_mut(8).enumerate() { c.copy_from_slice(&s[i][l].to_le_bytes()[..c.len()]); }
    }
    o
}

/// One sponge from the zero state: SHA-3 has domain 6 and SHAKE 31.
pub fn sponge(rate: usize, domain: u8, x: &[&[u8]], out: &mut [u8]) { delivery::hash::sponge([0; 25], rate, domain, x, out) }
pub fn sha3_256(x: &[u8]) -> [u8; 32] { let mut o = [0; 32]; sponge(136, 6, &[x], &mut o); o }
pub fn sha3_512(x: &[&[u8]]) -> [u8; 64] { let mut o = [0; 64]; sponge(72, 6, x, &mut o); o }
