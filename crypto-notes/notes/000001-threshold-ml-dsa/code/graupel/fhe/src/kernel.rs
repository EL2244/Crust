//! Arithmetic modulo one prime between 2^22 and 2^30 in Z[X]/(X^256 + 1) times Z[zeta_r] for a list of odd primes r.
//!
//! An element is a list of rows of 256 words. The odd part takes the normal bases zeta_r^(g^j), with the
//! first prime as the slowest index. In slots, row j holds zeta_r -> omega_r^(g^j), and entry i of a row is
//! the value at psi^(2 reverse(i) + 1). Each call takes and leaves residues in [0, p), unless it says
//! otherwise.
//!
//! The portable kernel runs everywhere. The wide kernel takes its place on processors with AVX2 or AVX-512,
//! and gives equal words.
#[cfg(all(feature = "simd", target_arch = "x86_64"))]
mod lanes;
mod portable;
mod public;
#[cfg(all(feature = "simd", target_arch = "x86_64"))]
mod wide;

#[cfg(all(feature = "simd", target_arch = "x86_64"))]
use {
    lanes::{Avx2, Avx512, Lanes},
    wide::Wide,
};

pub use portable::Portable;
use std::sync::OnceLock;
use zeroize::Zeroizing;

/// The words of a row.
pub const ROW: usize = 256;

/// Words that are wiped when they are dropped.
pub type Words = Zeroizing<Vec<u32>>;

pub fn mulm(a: u64, b: u64, p: u64) -> u64 {
    match a.checked_mul(b) {
        Some(x) => x % p,
        None => (a as u128 * b as u128 % p as u128) as u64,
    }
}

pub fn powm(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut power = 1;
    a %= p;
    while e > 0 {
        if e & 1 == 1 {
            power = mulm(power, a, p);
        }
        (a, e) = (mulm(a, a, p), e >> 1);
    }
    power
}

/// The inverse modulo a prime.
pub fn invm(a: u64, p: u64) -> u64 {
    powm(a, p - 2, p)
}

/// The product of the factors modulo p.
pub fn product(factors: impl IntoIterator<Item = u64>, p: u64) -> u64 {
    factors.into_iter().fold(1, |a, x| mulm(a, x % p, p))
}

/// g^e modulo r, for the generator g that fixes the normal basis of zeta_r.
pub fn power_of_generator(r: usize, e: usize) -> usize {
    powm(if r == 7 { 3 } else { 2 }, e as u64, r as u64) as usize
}

/// The odd exponent of psi at entry i of a row, and the entry of an odd exponent.
pub fn exponent(i: usize) -> usize {
    2 * (i as u8).reverse_bits() as usize + 1
}

pub fn entry(exponent: usize) -> usize {
    ((exponent % 512 / 2) as u8).reverse_bits() as usize
}

/// The roots of unity of a ring and the matrices of its transform.
pub struct Tables {
    pub psi: u64,
    pub omega: Vec<u64>,
    twiddles: Vec<u64>,
    inverse_twiddles: Vec<u64>,
    forward: Vec<Vec<u64>>,
    inverse: Vec<Vec<u64>>,
    inverse_row: u64,
}

/// Whether no power of w at m over a prime factor of m is 1. The prime factors are 2 and those of odd.
fn primitive(w: u64, odd: &[usize], m: u64, p: u64) -> bool {
    let mut all = powm(w, m / 2, p) != 1;
    for f in 0..odd.len() {
        all &= powm(w, m / odd[f] as u64, p) != 1;
    }
    all
}

/// The first power g^((p - 1)/m), for g from 2 on, whose order is m.
fn first_root(odd: &[usize], m: u64, p: u64) -> u64 {
    let mut g = 2;
    while !primitive(powm(g, (p - 1) / m, p), odd, m, p) {
        g += 1;
    }
    powm(g, (p - 1) / m, p)
}

/// The matrix that takes coefficients in the normal basis of zeta_r to values, for the root w of order r.
fn forward_matrix(r: usize, w: u64, p: u64) -> Vec<u64> {
    let mut matrix = Vec::new();
    for k in 0..(r - 1) * (r - 1) {
        matrix.push(powm(w, power_of_generator(r, k / (r - 1) + k % (r - 1)) as u64, p));
    }
    matrix
}

fn inverse_matrix(r: usize, w: u64, p: u64) -> Vec<u64> {
    let mut matrix = Vec::new();
    for k in 0..(r - 1) * (r - 1) {
        let e = power_of_generator(r, k / (r - 1) + k % (r - 1));
        matrix.push(mulm((powm(w, (r - e) as u64, p) + p - 1) % p, invm(r as u64, p), p));
    }
    matrix
}

impl Tables {
    pub fn new(odd: &[usize], p: u64) -> Self {
        let mut m = 512;
        for f in 0..odd.len() {
            m *= odd[f] as u64;
        }
        assert!(p % m == 1);
        let root = first_root(odd, m, p);
        let psi = powm(root, m / 512, p);
        let (mut twiddles, mut inverse_twiddles) = (Vec::new(), Vec::new());
        for i in 0..ROW {
            let w = powm(psi, exponent(i) as u64 / 2, p);
            twiddles.push(w);
            inverse_twiddles.push(invm(w, p));
        }
        let (mut omega, mut forward, mut inverse) = (Vec::new(), Vec::new(), Vec::new());
        for f in 0..odd.len() {
            let w = powm(root, m / odd[f] as u64, p);
            omega.push(w);
            forward.push(forward_matrix(odd[f], w, p));
            inverse.push(inverse_matrix(odd[f], w, p));
        }
        Self { psi, omega, twiddles, inverse_twiddles, forward, inverse, inverse_row: invm(ROW as u64, p) }
    }
}

/// x modulo p as the signed word of size at most p/2.
pub fn centred(x: u64, p: u64) -> u32 {
    (if x > p / 2 { x as i64 - p as i64 } else { x as i64 }) as u32
}

/// The words of a cache line.
pub type Line = [u32; 16];

/// A map of the ring on slots: the source of each row, and of each place in a row.
#[derive(Clone, Copy)]
pub struct Map<'a> {
    pub rows: &'a [u8],
    pub in_row: &'a [u8; ROW],
}

/// What takes a digit from the primes p_i, whose product is P, to another prime q.
///
/// The digit is the integer sum of y_i P/p_i, for signed words y_i of size at most p_i.
pub struct Extension {
    /// R^2 P/p_i modulo q, centred.
    factors: Vec<u32>,
    /// The bound on a word after the reduction of the sum.
    #[cfg_attr(not(all(feature = "simd", target_arch = "x86_64")), allow(dead_code))]
    bound: f64,
}

impl Extension {
    pub fn new(from: &[u64], q: u64) -> Self {
        assert!(from.len() <= 16);
        let but =
            |i: usize| from.iter().enumerate().map(move |(k, &p)| if k == i { powm(2, 64, q) } else { p });
        let factors = Vec::from_iter((0..from.len()).map(|i| centred(product(but(i), q), q)));
        let size = |(&k, &p): (&u32, &u64)| (k as i32 as f64).abs() * p as f64;
        let bound =
            factors.iter().zip(from).map(size).sum::<f64>() / (1u64 << 32) as f64 + q as f64 / 2.0 + 1.0;
        Self { factors, bound }
    }
}

/// An element that enters a sum: residues in slots, or what extend leaves when it is not asked for the whole
/// transform.
#[derive(Clone, Copy)]
pub enum Term<'a> {
    Slots(&'a [u32]),
    Extended(&'a [u32]),
}

/// A digit with the two limbs of a key in centred words, and a term with a scalar.
pub type Keyed<'a> = (Term<'a>, [&'a [u32]; 2]);
pub type Scaled<'a> = (Term<'a>, u64);

/// The instructions that a kernel takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(not(all(feature = "simd", target_arch = "x86_64")), allow(dead_code))]
pub enum Instructions {
    Portable,
    Avx2,
    Avx512,
}

impl Instructions {
    /// The best that this build and this processor have. The variable GRAUPEL_KERNEL, set to avx2 or
    /// portable, asks for less, so that tests and benchmarks can compare the kernels; any other value stops the
    /// program, so that a typo cannot measure another kernel than the one meant.
    pub fn best() -> Self {
        static BEST: OnceLock<Instructions> = OnceLock::new();
        *BEST.get_or_init(|| {
            let asked = std::env::var("GRAUPEL_KERNEL").unwrap_or_default();
            assert!(
                ["", "avx2", "portable"].contains(&asked.as_str()),
                "GRAUPEL_KERNEL must be unset, avx2 or portable, not {asked:?}"
            );
            #[cfg(all(feature = "simd", target_arch = "x86_64"))]
            if asked.is_empty() && Avx512::detected() {
                return Self::Avx512;
            } else if asked != "portable" && Avx2::detected() {
                return Self::Avx2;
            }
            Self::Portable
        })
    }

    /// The best of those that the check on secrets can trace. It runs under Valgrind, which has no AVX-512.
    pub fn for_secrets() -> Self {
        if Self::best() == Self::Avx512 { Self::Avx2 } else { Self::best() }
    }
}

/// Runs work, compiled for the best instructions. The work must be inline(always), with all that it calls in
/// its loops. Floating-point results keep their bits, since each operation still rounds once and in the same
/// order.
#[inline(always)]
#[allow(unsafe_code)]
pub fn vectorized<T>(work: impl FnOnce() -> T) -> T {
    match Instructions::best() {
        // SAFETY: best names instructions only if the processor has them.
        #[cfg(all(feature = "simd", target_arch = "x86_64"))]
        Instructions::Avx512 => unsafe { Avx512::run(work) },
        #[cfg(all(feature = "simd", target_arch = "x86_64"))]
        Instructions::Avx2 => unsafe { Avx2::run(work) },
        _ => work(),
    }
}

/// One prime, on the best instructions. Products divide by the Montgomery factor R = 2^32, and scalars k are
/// plain residues. Lengths are multiples of 32 words, and of 64 for linear combinations. The boxes give all kinds
/// one size. So a kernel has no unset byte, which would take an old byte of the stack to the heap.
#[cfg_attr(all(feature = "simd", target_arch = "x86_64"), repr(u64))]
pub enum Kernel {
    Portable(Box<Portable>),
    #[cfg(all(feature = "simd", target_arch = "x86_64"))]
    Avx2(Box<Wide<Avx2>>),
    #[cfg(all(feature = "simd", target_arch = "x86_64"))]
    Avx512(Box<Wide<Avx512>>),
}

/// Passes each call on to the kernel in use, once its test of lengths holds.
macro_rules! dispatch {
    ($($(#[$doc:meta])* fn $name:ident($($arg:ident: $t:ty),*) if $test:expr;)*) => {$(
        $(#[$doc])*
        pub fn $name(&self, $($arg: $t),*) {
            assert!($test);
            match self {
                Self::Portable(kernel) => kernel.$name($($arg),*),
                #[cfg(all(feature = "simd", target_arch = "x86_64"))]
                Self::Avx2(kernel) => kernel.$name($($arg),*),
                #[cfg(all(feature = "simd", target_arch = "x86_64"))]
                Self::Avx512(kernel) => kernel.$name($($arg),*),
            }
        }
    )*};
}

/// Whether a length suits the vectors.
fn suits(length: usize) -> bool {
    length & 31 == 0
}

/// The same, and each input has as many words.
fn fit(length: usize, inputs: &[&[u32]]) -> bool {
    suits(length) && inputs.iter().all(|a| a.len() >= length)
}

impl Kernel {
    #[cfg(all(feature = "simd", target_arch = "x86_64"))]
    pub fn new(odd: &[usize], p: u64) -> Self {
        Self::on(Instructions::best(), odd, p).expect("the processor has these instructions")
    }

    #[cfg(not(all(feature = "simd", target_arch = "x86_64")))]
    pub fn new(odd: &[usize], p: u64) -> Self {
        Self::Portable(Box::new(Portable::new(odd, p)))
    }

    /// The fastest kernel that may take a secret.
    pub fn for_secrets(odd: &[usize], p: u64) -> Self {
        Self::on(Instructions::for_secrets(), odd, p).expect("a processor with AVX-512 has AVX2")
    }

    /// The portable kernel, or the fastest one.
    pub fn pick(portable: bool, odd: &[usize], p: u64) -> Self {
        if portable { Self::Portable(Box::new(Portable::new(odd, p))) } else { Self::new(odd, p) }
    }

    /// The kernel on these instructions, if this build and this processor have them.
    pub fn on(instructions: Instructions, odd: &[usize], p: u64) -> Option<Self> {
        #[cfg(test)]
        tests::LAST.set(Some(instructions));
        match instructions {
            Instructions::Portable => Some(Self::Portable(Box::new(Portable::new(odd, p)))),
            #[cfg(all(feature = "simd", target_arch = "x86_64"))]
            Instructions::Avx2 => Wide::new(odd, p).map(Box::new).map(Self::Avx2),
            #[cfg(all(feature = "simd", target_arch = "x86_64"))]
            Instructions::Avx512 => Wide::new(odd, p).map(Box::new).map(Self::Avx512),
            #[cfg(not(all(feature = "simd", target_arch = "x86_64")))]
            _ => None,
        }
    }

    pub fn p(&self) -> u64 {
        match self {
            Self::Portable(kernel) => kernel.p(),
            #[cfg(all(feature = "simd", target_arch = "x86_64"))]
            Self::Avx2(kernel) => kernel.p(),
            #[cfg(all(feature = "simd", target_arch = "x86_64"))]
            Self::Avx512(kernel) => kernel.p(),
        }
    }

    /// R modulo p.
    pub fn r(&self) -> u64 {
        (1 << 32) % self.p()
    }

    dispatch! {
        /// Coefficients to slots.
        fn ntt(a: &mut [u32]) if suits(a.len());
        /// Slots to coefficients, times k.
        fn intt(a: &mut [u32], k: u64) if suits(a.len());
        /// out = a b / R.
        fn mul(out: &mut [u32], a: &[u32], b: &[u32]) if suits(out.len()) && a.len() >= out.len() && b.len() >= out.len();
        /// out += a b / R.
        fn mac(out: &mut [u32], a: &[u32], b: &[u32]) if suits(out.len()) && a.len() >= out.len() && b.len() >= out.len();
        /// a *= k.
        fn smul(a: &mut [u32], k: u64) if suits(a.len());
        fn add(a: &mut [u32], b: &[u32]) if suits(a.len()) && b.len() >= a.len();
        fn sub(a: &mut [u32], b: &[u32]) if suits(a.len()) && b.len() >= a.len();
        /// out = the sum of k_j a_j.
        fn lincomb(out: &mut [u32], a: &[&[u32]], k: &[u64]) if fit(out.len(), a) && a.len() == k.len();
        /// The same, where a_j starts at word j stride of a. Sums of up to 12 terms take any word below 2^30.
        fn lincomb_strided(out: &mut [u32], a: &[u32], stride: usize, k: &[u64]) if suits(out.len());
        /// o0 and o1 = the sums of d_j k0_j / R and of d_j k1_j / R.
        fn dot2(o0: &mut [u32], o1: &mut [u32], d: &[&[u32]], k0: &[&[u32]], k1: &[&[u32]])
            if fit(o0.len(), d) && o1.len() == o0.len() && k0.len() == d.len() && k1.len() == d.len();
        /// Inner products on lines of 16 centred words. k holds n pairs of lines for each place, and d holds
        /// n groups of eight lines. For each place, g < 8 and s < 2 in turn, a line of out takes the residues
        /// of the sum over j of d[j][g] k[place][j][s] / R.
        fn line_products(out: &mut [[Line; 16]], d: &[[Line; 8]], k: &[[Line; 2]]) if k.len() == out.len() * d.len();
        /// out = rows of the image of a under a map, as many as the map lists.
        fn permute(out: &mut [u32], a: &[u32], map: Map) if out.len() == map.rows.len() * ROW;
        /// out = the slots of a digit on this prime of the main ring, times R. Unless the whole transform is
        /// asked for, its last stages may be left to accumulate, which alone may then read out.
        fn extend(out: &mut [u32], extension: &Extension, digit: &[&[u32]], whole: bool) if fit(out.len(), digit);
        /// Half s of out = keep_s times its present residues, plus scale times the sum of the digits times
        /// limb s of their keys over R, plus the scaled term of that half.
        fn accumulate(
            out: [&mut [u32]; 2],
            keep: [Option<u64>; 2],
            keyed: &[Keyed],
            scale: u64,
            scaled: [Option<Scaled>; 2]
        ) if fit(out[0].len(), &[]) && out[1].len() == out[0].len();
        /// A sum of one to four products of pairs (x0, x1) and (y0, y1), as polynomials of degree one, times
        /// k / R. top takes the terms of degree two. low, if it is given, takes the other two, plus the
        /// halves of rest.
        fn tensor(
            low: Option<[&mut [u32]; 2]>,
            top: &mut [u32],
            x: [&[&[u32]]; 2],
            y: [&[&[u32]]; 2],
            rest: Option<[&[u32]; 2]>,
            k: u64
        ) if fit(top.len(), &[]) && x[0].len() <= 4 && [x[1], y[0], y[1]].iter().all(|list| list.len() == x[0].len());
        /// Sums of products whose left factors, the leaves, are combinations of the same inputs. b holds both
        /// halves of n <= 16 inputs, and g those of m <= 7 right factors. For each group of outputs, k holds m
        /// + 1 rows of n scalars and a constant c. Row j gives the leaf L_j = (sum of k_r b0_r + c, sum of
        /// k_r b1_r). The outputs are the three terms of the sum over j < m of L_j g_j / R, and the first two
        /// gain L_m.
        fn leaf_products(out: &mut [[&mut [u32]; 3]], b: [&[&[u32]]; 2], g: [&[&[u32]]; 2], k: &[u64])
            if fit(out[0][0].len(), &[]) && b[1].len() == b[0].len() && g[1].len() == g[0].len();
    }
}

/// The inverse of p modulo 2^32.
fn inverse_word(p: u32) -> u32 {
    let mut x = p;
    for _ in 0..5usize {
        x = x.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(x)));
    }
    x
}

#[cfg(test)]
mod speed;
#[cfg(test)]
pub(crate) mod tests;
