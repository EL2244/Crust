//! Shared by the tests: a seeded generator of random and edge inputs, byte views for comparisons, and a digest.
// Each test file is its own crate and uses only some of these helpers.
#![allow(dead_code)]
// On x86_64 these are core::arch's own types; elsewhere the emulation's arrays of the same size and alignment.
use aggregate_simd::emu::{__m128i, __m256i, __m512d, __m512i};

pub struct Rng(u64);
impl Rng {
    pub fn new(s: u64) -> Self {
        Self(s)
    }
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// Fills out with random bytes, or (half the time) with lanes of one width drawn from edge values: 0, all ones,
    /// the sign bit alone, the largest signed value, 1, small positive and negative numbers, or random.
    pub fn fill(&mut self, out: &mut [u8]) {
        if self.below(2) == 0 {
            for b in out.iter_mut() {
                *b = self.next() as u8;
            }
            return;
        }
        let w = [1usize, 2, 4, 8][self.below(4) as usize].min(out.len());
        for lane in out.chunks_mut(w) {
            let bits = 8 * w as u32;
            let top = 1u64 << (bits - 1);
            let all = if bits == 64 { !0 } else { (1u64 << bits) - 1 };
            let v = match self.below(10) {
                0 => 0,
                1 => all,
                2 => top,
                3 => top - 1,
                4 => 1,
                5 => self.below(72),
                6 => self.below(72).wrapping_neg() & all,
                _ => self.next() & all,
            };
            lane.copy_from_slice(&v.to_le_bytes()[..w]);
        }
    }
    pub fn f64(&mut self) -> f64 {
        const S: [f64; 24] = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            -0.5,
            1.5,
            2.5,
            -2.5,
            3.5,
            1e300,
            -1e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            5e-324,
            -2.2e-308,
            4503599627370496.0,
            4503599627370497.5,
            9223372036854775807.0,
            -9223372036854775808.0,
            18446744073709551615.0,
            18446744073709551616.0,
            -1e-5,
        ];
        match self.below(6) {
            0 => S[self.below(24) as usize],
            1 => f64::from_bits(self.next()),
            2 => (self.next() as i64 >> self.below(64)) as f64,
            3 => {
                (self.next() as i64 >> (self.below(40) + 20)) as f64
                    + [0.0, 0.5, 0.25, 0.75, 0.4999999999, 0.5000000001][self.below(6) as usize]
            }
            4 => (self.next() as i64 >> 11) as f64 * 2f64.powi(self.below(200) as i32 - 100),
            _ => (self.next() >> 12) as f64 / 4096.0 - 5e11,
        }
    }
}
/// Types whose values are plain bytes: no padding, and every bit pattern of their size is a value. [bytes] views such
/// a value as bytes, and [cast] reinterprets one as another of the same size.
///
/// # Safety
///
/// An implementation promises that the type has no padding bytes and that every bit pattern of its size is a value.
pub unsafe trait Plain: Copy {}
macro_rules! plain { ($($t:ty),*) => { $(
    // SAFETY: an integer, a float, or a SIMD vector of integer or float lanes (core::arch's type on x86_64, an aligned
    // array elsewhere): no padding, and every bit pattern is a value.
    unsafe impl Plain for $t {}
)* } }
plain!(__m128i, __m256i, __m512i, __m512d, u8, u16, u32, u64, i8, i16, i32, i64, f64);
// SAFETY: an array has no padding between or after its elements, and each element accepts every bit pattern.
unsafe impl<T: Plain, const N: usize> Plain for [T; N] {}
/// The bytes of x, in memory order.
pub fn bytes<T: Plain>(x: &T) -> Vec<u8> {
    // SAFETY: x is a live reference to size_of::<T>() bytes, all of them initialized since T has no padding (Plain).
    unsafe { core::slice::from_raw_parts((x as *const T).cast::<u8>(), core::mem::size_of::<T>()) }.to_vec()
}
/// The bytes of x as a value of another type of the same size.
pub fn cast<T: Plain, U: Plain>(x: T) -> U {
    const { assert!(core::mem::size_of::<T>() == core::mem::size_of::<U>()) };
    // SAFETY: the two sizes are equal (checked at compile time), and U accepts every bit pattern (Plain).
    unsafe { core::mem::transmute_copy(&x) }
}
pub trait Gen: Copy {
    fn draw(r: &mut Rng) -> Self;
}
macro_rules! gen_vector { ($($t:ty),*) => { $(impl Gen for $t { fn draw(r: &mut Rng) -> Self { let mut b = [0u8; core::mem::size_of::<$t>()]; r.fill(&mut b); cast(b) } })* } }
gen_vector!(__m128i, __m256i, __m512i);
macro_rules! gen_int { ($($t:ty),*) => { $(impl Gen for $t { fn draw(r: &mut Rng) -> Self { let mut b = [0u8; core::mem::size_of::<$t>()]; r.fill(&mut b); <$t>::from_ne_bytes(b) } })* } }
gen_int!(u8, u16, u32, u64, i8, i16, i32, i64);
impl Gen for f64 {
    fn draw(r: &mut Rng) -> Self {
        r.f64()
    }
}
impl Gen for __m512d {
    fn draw(r: &mut Rng) -> Self {
        let a: [f64; 8] = core::array::from_fn(|_| r.f64());
        cast(a)
    }
}
pub fn draw<T: Gen>(r: &mut Rng) -> T {
    T::draw(r)
}
/// FNV-1a with a state of 128 bits, which catches a chance difference from recorded values.
pub struct Fnv(pub u128);
impl Fnv {
    pub fn new() -> Self {
        Self(0x6c62272e07bb014262b821756295c58d)
    }
    pub fn put(&mut self, b: &[u8]) {
        for &x in b {
            self.0 = (self.0 ^ x as u128).wrapping_mul(0x0000000001000000000000000000013b);
        }
    }
}
/// The seed of a test's generator, from its name.
pub fn seed0(name: &str) -> u64 {
    name.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}
