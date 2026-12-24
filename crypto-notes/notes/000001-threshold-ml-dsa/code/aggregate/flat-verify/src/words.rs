//! Eight 64-bit words side by side, with the products that arithmetic modulo q and p needs (moraine-flat.md, section 2).
//! Plain is the portable form. Wide uses AVX-512 with its 52-bit multiply-add.
//! Within the stated bounds both forms give the same values, but long_parts may split one sum in two ways.
//! Best names the form that the build allows.

/// A mask of the low 52 bits.
pub const LOW: u64 = (1 << 52) - 1;

/// Eight words that the kernels treat side by side.
pub trait Words: Copy + Send + Sync {
    /// Puts x in each of the eight words.
    fn splat(x: u64) -> Self;
    /// Takes eight words from an array.
    fn load(a: &[u64; 8]) -> Self;
    /// Returns the eight words as an array.
    fn words(self) -> [u64; 8];
    /// Adds word by word, and the sums wrap at 2^64.
    fn add(self, o: Self) -> Self;
    /// Subtracts word by word, and the differences wrap at 2^64.
    fn sub(self, o: Self) -> Self;
    /// Takes the bitwise AND word by word.
    fn and(self, o: Self) -> Self;
    /// Takes the bitwise OR word by word.
    fn or(self, o: Self) -> Self;
    /// Takes the lesser word of each pair, compared as unsigned integers.
    fn min(self, o: Self) -> Self;
    /// Shifts each word left by k bits, with k below 64.
    fn shl(self, k: usize) -> Self;
    /// Shifts each word right by k bits, with k below 64.
    fn shr(self, k: usize) -> Self;
    /// Returns self + a b, for a and b below 2^32 with a product below 2^52.
    fn mac(self, a: Self, b: Self) -> Self;
    /// Adds to self the low 52 bits of the product of the low 52 bits of a and b.
    fn mac_low(self, a: Self, b: Self) -> Self;
    /// Adds to self the bits from 52 on of the same product.
    fn mac_high(self, a: Self, b: Self) -> Self;
    /// A running sum of fewer than 4,094 products of values below 2^44 with words below 2^41.
    /// Its start is below 2^52.
    type Long: Copy + Send;
    /// Starts a running sum at the given words.
    fn long(start: Self) -> Self::Long;
    /// Adds the product of each word of a with w to the running sum.
    fn long_mac(sum: &mut Self::Long, a: Self, w: u64);
    /// Splits the sum as low + 2^52 high.
    /// low is below 2^52 times one more than the number of terms, and high is at most the sum over 2^52.
    fn long_parts(sum: Self::Long) -> [Self; 2];
    /// Makes eight values of one byte each.
    fn bytes(bytes: &[u8; 8]) -> Self;
    /// The state that the two readers below keep in registers.
    type Reader: Copy;
    /// Makes the state of the readers.
    fn reader() -> Self::Reader;
    /// Reads sixteen values of three bytes each, little-endian, from the first 48 bytes.
    fn threes(r: Self::Reader, bytes: &[u8; 64]) -> [Self; 2];
    /// Reads eight values of five bytes each from the first 40 bytes; bit k of top becomes bit 40 of value k.
    fn fives(r: Self::Reader, bytes: &[u8; 64], top: u8) -> Self;
    /// Asks the processor to fetch the cache line of byte at.
    /// It reads nothing, and a place past the end does no harm.
    fn fetch(bytes: &[u8], at: usize);
}

/// The portable form: eight words in an array, with plain integer arithmetic.
#[derive(Clone, Copy)]
pub struct Plain([u64; 8]);
impl Plain {
    /// Applies f to each pair of words.
    #[inline(always)]
    fn zip(mut self, o: Self, f: impl Fn(u64, u64) -> u64) -> Self {
        for (a, b) in self.0.iter_mut().zip(o.0) {
            *a = f(*a, b)
        }
        self
    }
}
/// The full product of the low 52 bits of a and b.
#[inline(always)]
fn product(a: u64, b: u64) -> u128 {
    (a & LOW) as u128 * (b & LOW) as u128
}
impl Words for Plain {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        Self([x; 8])
    }
    #[inline(always)]
    fn load(a: &[u64; 8]) -> Self {
        Self(*a)
    }
    #[inline(always)]
    fn words(self) -> [u64; 8] {
        self.0
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        self.zip(o, u64::wrapping_add)
    }
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        self.zip(o, u64::wrapping_sub)
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        self.zip(o, |a, b| a & b)
    }
    #[inline(always)]
    fn min(self, o: Self) -> Self {
        self.zip(o, u64::min)
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        self.zip(o, |a, b| a | b)
    }
    #[inline(always)]
    fn shl(self, k: usize) -> Self {
        self.zip(self, |a, _| a << k)
    }
    #[inline(always)]
    fn shr(self, k: usize) -> Self {
        self.zip(self, |a, _| a >> k)
    }
    #[inline(always)]
    fn mac(self, a: Self, b: Self) -> Self {
        // The casts to u32 allow a product of 32 by 32 bits, which every vector unit has.
        self.add(a.zip(b, |a, b| a as u32 as u64 * b as u32 as u64))
    }
    #[inline(always)]
    fn mac_low(self, a: Self, b: Self) -> Self {
        self.add(a.zip(b, |a, b| product(a, b) as u64 & LOW))
    }
    #[inline(always)]
    fn mac_high(self, a: Self, b: Self) -> Self {
        self.add(a.zip(b, |a, b| (product(a, b) >> 52) as u64))
    }
    type Long = [u128; 8];
    #[inline(always)]
    fn long(start: Self) -> Self::Long {
        start.0.map(u128::from)
    }
    #[inline(always)]
    fn long_mac(sum: &mut Self::Long, a: Self, w: u64) {
        for (sum, a) in sum.iter_mut().zip(a.0) {
            *sum += a as u128 * w as u128
        }
    }
    #[inline(always)]
    fn long_parts(sum: Self::Long) -> [Self; 2] {
        [Self(sum.map(|x| x as u64 & LOW)), Self(sum.map(|x| (x >> 52) as u64))]
    }
    #[inline(always)]
    fn bytes(b: &[u8; 8]) -> Self {
        Self(b.map(u64::from))
    }
    type Reader = ();
    fn reader() {}
    #[inline(always)]
    fn threes(_: (), b: &[u8; 64]) -> [Self; 2] {
        let mut out = [[0; 8]; 2];
        // Each read takes four bytes and masks the fourth; the last read ends at byte 48, within the 64.
        for (k, x) in out.as_flattened_mut().iter_mut().enumerate() {
            *x = (u32::from_le_bytes([b[3 * k], b[3 * k + 1], b[3 * k + 2], b[3 * k + 3]]) & 0xff_ffff) as u64
        }
        [Self(out[0]), Self(out[1])]
    }
    #[inline(always)]
    fn fives(_: (), b: &[u8; 64], top: u8) -> Self {
        let mut out = [0; 8];
        // Each read takes eight bytes and keeps the low 40 bits; the last read ends at byte 42, within the 64.
        for (k, x) in out.iter_mut().enumerate() {
            let v = &b[5 * k..];
            let word = u64::from_le_bytes([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]]);
            *x = word & ((1 << 40) - 1) | ((top >> k & 1) as u64) << 40
        }
        Self(out)
    }
    #[inline(always)]
    fn fetch(_: &[u8], _: usize) {}
}

/// The AVX-512 form, built where the processor has the features it needs.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512ifma"
))]
mod wide;
/// The form that this build uses: Wide, since the build allows AVX-512.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512ifma"
))]
pub type Best = wide::Wide;
/// The form that this build uses: Plain, since the build does not allow AVX-512.
#[cfg(not(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512ifma"
)))]
pub type Best = Plain;
