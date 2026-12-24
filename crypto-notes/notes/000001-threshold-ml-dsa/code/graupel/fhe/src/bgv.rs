//! BGV over the main ring, with the plaintext modulus pi^e, on residues modulo a chain of primes.
//!
//! A ciphertext at level L is a pair (c0, c1) modulo the first L primes, held in slots, one limb for each
//! prime. Its phase c0 + c1 sk equals an error plus f m / pi^e, where m is the message and f a public factor.
//! So v = pi^e times the phase is a short element that equals f m modulo pi^e, and the noise certificate
//! bounds v. Each call gives its result a bound if each input has one and none lies under the opening key.
//!
//! This file holds the types and the operations that need no key. The file switch holds key and modulus
//! switching.
use crate::cache::Cache;
use crate::kernel::{
    Extension, Kernel, Map, ROW, Tables, entry, exponent, invm, mulm, power_of_generator, powm, product,
};
use crate::memory::Limbs;
use crate::noise::{self, Complex, Embedded, Embedding, NoiseBound};
use crate::opening::reduce;
use crate::parallel::*;
use crate::plaintext::{
    Cyclotomic5, DEGREE, FULL, Factor, PART, PiPower, ROWS, inverse_full, mul_full, power_of_p, row,
};
use std::array::from_fn;
use std::sync::Arc;

mod switch;
pub use switch::Before;
#[cfg(test)]
pub use switch::Digits;

/// The 29 primes of the chain, from the bottom, and then five special primes for key switching. Each is 1
/// modulo 512 * 5 * 7 * 11, so the ring splits completely.
pub const PRIMES: [u64; 34] = [
    232_798_721,
    234_572_801,
    232_207_361,
    231_024_641,
    236_346_881,
    236_938_241,
    230_039_041,
    378_470_401,
    378_273_281,
    1_001_566_721,
    268_477_441,
    269_660_161,
    1_002_355_201,
    95_208_961,
    94_026_241,
    1_000_975_361,
    536_166_401,
    537_349_121,
    266_506_241,
    19_909_121,
    20_697_601,
    21_091_841,
    16_360_961,
    21_880_321,
    14_784_001,
    24_640_001,
    24_837_121,
    13_009_921,
    47_308_801,
    935_925_761,
    931_392_001,
    939_079_681,
    939_671_041,
    929_420_801,
];
pub const LEVELS: usize = 29;

/// The limbs of c0 and of c1.
pub type Halves = [Limbs; 2];

#[derive(Clone)]
pub struct Ciphertext {
    /// The slots, times the kernel's factor R.
    pub c: Halves,
    pub level: usize,
    /// The factor f on the message, modulo the largest power of p.
    pub factor: Factor,
    /// The exponent of the plaintext modulus.
    pub e: u32,
    pub bound: Option<Arc<NoiseBound>>,
}

/// A public element in slots, with its complex embeddings.
pub struct Plaintext<S = Limbs> {
    pub slots: S,
    pub embedded: Embedded,
}

/// The map X -> X^e with shifts of the three odd axes, as a permutation of slots.
pub struct Automorphism {
    in_row: [u8; ROW],
    rows: [u8; ROWS],
    /// The same permutation on the embeddings that the certificate keeps.
    kept: Vec<u32>,
}

impl Automorphism {
    pub fn new([e, s5, s7, s11]: [usize; 4]) -> Self {
        assert!(s5 % 2 == 0, "the map must fix pi");
        let in_row: [u8; ROW] = from_fn(|i| entry(e * exponent(i)) as u8);
        let rows: [u8; ROWS] = from_fn(|r| row(r / 60 + s5, r / 10 + s7, r + s11) as u8);
        let kept = noise::kept_permutation(|j| rows[j / ROW] as usize * ROW + in_row[j % ROW] as usize);
        Self { in_row, rows, kept }
    }

    /// The map in the form that the kernel takes.
    pub fn map(&self) -> Map<'_> {
        Map { rows: &self.rows, in_row: &self.in_row }
    }

    /// The image of a list with one item for each slot.
    #[cfg(test)]
    pub fn apply_to<W: Copy>(&self, a: &[W], out: &mut [W], first: usize) {
        for (out, &r) in out.chunks_mut(ROW).zip(&self.rows[first..]) {
            out.iter_mut().zip(&self.in_row).for_each(|(x, &i)| *x = a[r as usize * ROW + i as usize]);
        }
    }

    /// The image of sizes at the kept embeddings.
    pub fn permuted(&self, values: &[f64]) -> Vec<f64> {
        noise::permuted(values, &self.kept)
    }
}

/// A key that switches from a source, such as sk^2 or the image of sk under a map, to sk or to the opening
/// key.
///
/// The primes of its level are cut into digits. Row g encrypts the source times the special primes on the
/// primes of digit g, and zero on the others. Its limbs are those of the level and then those of the special
/// primes.
pub struct SwitchingKey {
    pub to_opening: bool,
    /// The box makes an empty place one word. In line it would take 512 old bytes of the stack to the heap.
    pub map: Option<Box<Automorphism>>,
    pub level: usize,
    pub special: usize,
    /// The first prime of each digit.
    pub starts: &'static [usize],
    /// This bounds a stored row's error in norm. KEY_BOUNDS.one times it bounds any row's at each embedding.
    pub error: f64,
    /// The rows in centred words, as Context::put_row stores them.
    pub rows: Vec<Halves>,
}

impl SwitchingKey {
    /// The primes of each digit at a level.
    pub fn digits(&self, level: usize) -> Vec<Vec<usize>> {
        let ends = self.starts[1..].iter().chain([&level]);
        let all = self.starts.iter().zip(ends).map(|(&a, &b)| Vec::from_iter(a..b.min(level)));
        all.filter(|digit| !digit.is_empty()).collect()
    }

    pub fn auto(&self) -> &Automorphism {
        self.map.as_deref().expect("a key of a map")
    }
}

/// Cuts each slice into pieces of one size, and lists the pieces of all slices by their place.
pub fn columns<'a, T>(slices: impl IntoIterator<Item = &'a mut [T]>, size: usize) -> Vec<Vec<&'a mut [T]>> {
    let mut pieces = Vec::from_iter(slices.into_iter().map(|slice| slice.chunks_mut(size)));
    let count = pieces.iter().map(|pieces| pieces.len()).max().unwrap_or(0);
    (0..count).map(|_| pieces.iter_mut().filter_map(Iterator::next).collect()).collect()
}

/// Lists the limbs of all halves by their prime.
pub fn by_prime<'a>(halves: impl IntoIterator<Item = &'a mut Limbs>) -> Vec<Vec<&'a mut [u32]>> {
    let mut out: Vec<Vec<_>> = vec![];
    for half in halves {
        out.resize_with(out.len().max(half.len()), Vec::new);
        out.iter_mut().zip(half.iter_mut()).for_each(|(list, limb)| list.push(limb));
    }
    out
}

/// The limbs of both halves, prime by prime.
pub fn pairs([c0, c1]: &mut Halves) -> Vec<[&mut [u32]; 2]> {
    c0.iter_mut().zip(c1.iter_mut()).map(|(a, b)| [a, b]).collect()
}

/// Two halves whose words are unknown.
pub fn halves(limbs: usize) -> Halves {
    [Limbs::new(limbs), Limbs::new(limbs)]
}

pub fn zeros(limbs: usize) -> Halves {
    [Limbs::zeros(limbs), Limbs::zeros(limbs)]
}

/// The places in PRIMES of the first level primes and the first special ones.
pub fn places(level: usize, special: usize) -> Vec<usize> {
    (0..level).chain(LEVELS..LEVELS + special).collect()
}

/// The product of the primes at these places.
pub fn size(places: &[usize]) -> f64 {
    places.iter().map(|&i| PRIMES[i] as f64).product()
}

/// The product of the count primes below a level, modulo the largest power of p.
pub fn dropped(level: usize, count: usize) -> Factor {
    PRIMES[level - count..level].iter().fold(1, |product, &p| mul_full(product, p as Factor))
}

/// The scalars, the constant, the level and the factor of one linear combination.
pub type Job = (Vec<Factor>, Factor, usize, Factor);
/// Short elements for the scalars and the constant of a job.
type Scalars = (Vec<Cyclotomic5>, Cyclotomic5);

/// A sum of products before its key switch: the terms at 1, sk and sk^2.
pub struct Product {
    pub c: [Limbs; 3],
    pub level: usize,
    pub factor: Factor,
    pub e: u32,
    pub bound: Option<NoiseBound>,
}

pub struct Context {
    pub kernels: Vec<Kernel>,
    /// pi^e for e from 1 up.
    pub powers: [PiPower; FULL as usize],
    /// The values of the basis of Z[zeta_5] on the four parts of each limb.
    basis: Vec<[[u64; 4]; 4]>,
    /// For a list of primes, its extension to each prime.
    extensions: Cache<Vec<usize>, Vec<Extension>>,
    pub embedding: Embedding,
}

#[cfg(test)]
impl Product {
    /// A sum of products whose three terms a test forms itself.
    pub fn listed(c: [Limbs; 3], level: usize, factor: u64, e: u32, bound: Option<NoiseBound>) -> Self {
        Self { c, level, factor, e, bound }
    }
}

impl Context {
    pub fn new() -> Self {
        Self::with(Kernel::new)
    }

    /// The tables on the kernels that this call makes.
    pub fn with(kernel: fn(&[usize], u64) -> Kernel) -> Self {
        let basis = |&p: &u64| {
            let omega = Tables::new(&[5, 7, 11], p).omega[0];
            from_fn(|part| from_fn(|b| powm(omega, power_of_generator(5, b + part) as u64, p)))
        };
        Self {
            kernels: PRIMES.par_iter().map(|&p| kernel(&[5, 7, 11], p)).collect(),
            powers: from_fn(|e| PiPower::new(e as u32 + 1)),
            basis: PRIMES.iter().map(basis).collect(),
            extensions: Cache::default(),
            embedding: Embedding::new(),
        }
    }

    pub fn power(&self, e: u32) -> &PiPower {
        &self.powers[e as usize - 1]
    }

    /// The values of an element of Z[zeta_5] on the four parts of limb i.
    pub fn parts(&self, x: Cyclotomic5, i: usize) -> [u64; 4] {
        let p = PRIMES[i];
        let term = |b: [u64; 4], k: usize| mulm(x[k].rem_euclid(p as i64) as u64, b[k], p);
        self.basis[i].map(|b| (0..4).map(|k| term(b, k)).sum::<u64>() % p)
    }

    /// pi^e on the four parts of limb i, and its inverse.
    pub fn pi(&self, e: u32, i: usize) -> [u64; 4] {
        self.parts(self.power(e).value, i)
    }

    pub fn pi_inverse(&self, e: u32, i: usize) -> [u64; 4] {
        self.pi(e, i).map(|x| invm(x, PRIMES[i]))
    }

    pub fn scale_parts(&self, a: &mut [u32], i: usize, k: [u64; 4]) {
        a.chunks_mut(PART).zip(k).for_each(|(part, k)| self.kernels[i].smul(part, k));
    }

    /// Integer coefficients of size below 2^62 to slots modulo prime i. Missing coefficients keep the limb's values.
    pub fn to_slots(&self, limb: &mut [u32], x: &[i64], i: usize) {
        let (kernel, count) = (&self.kernels[i], x.len().min(limb.len()));
        reduce(&mut limb[..count], x, PRIMES[i]);
        kernel.ntt(limb);
        kernel.smul(limb, kernel.r());
    }

    pub fn plain(&self, x: &[i64], level: usize) -> Plaintext {
        let mut slots = Limbs::new(level);
        slots.slices_mut().into_par_iter().enumerate().for_each(|(i, limb)| self.to_slots(limb, x, i));
        Plaintext { slots, embedded: self.embedding.embed_int(x) }
    }

    /// Reads a ciphertext modulo pi^4 in place of pi, so that its noise becomes the upper digits of the
    /// message.
    pub fn widen(&self, mut a: Ciphertext) -> Ciphertext {
        assert_eq!((a.e, a.factor % power_of_p(1)), (1, 1));
        pairs(&mut a.c).into_par_iter().enumerate().for_each(|(i, halves)| {
            let (pi, inverse) = (self.pi(1, i), self.pi_inverse(FULL, i));
            for limb in halves {
                self.scale_parts(limb, i, from_fn(|c| mulm(pi[c], inverse[c], PRIMES[i])));
            }
        });
        (a.e, a.factor) = (FULL, 1);
        a
    }

    /// Reads a ciphertext modulo pi at the scale of pi^4 with no product, so that v becomes pi^3 v.
    pub fn raise(&self, a: &mut Ciphertext) {
        let k = [(noise::pi_power(FULL - a.e), 1e-9)];
        a.bound = bounds(&[a]).map(|x| Arc::new(NoiseBound::lincomb(&x, &k, [Complex::default(); 2]).seal()));
        a.e = FULL;
    }

    /// A copy on the primes of a lower level.
    pub fn truncate(&self, a: &Ciphertext, level: usize) -> Ciphertext {
        let mut c = halves(level);
        pairs(&mut c).into_par_iter().enumerate().for_each(|(i, [c0, c1])| {
            c0.copy_from_slice(&a.c[0][i]);
            c1.copy_from_slice(&a.c[1][i]);
        });
        Ciphertext { c, level, factor: a.factor, e: a.e, bound: a.bound.clone() }
    }

    /// a + b, or a - b, in place, at the level of a.
    pub fn add_assign(&self, a: &mut Ciphertext, b: &Ciphertext, minus: bool) {
        let m = power_of_p(a.e);
        assert!((a.factor % m, a.e) == (b.factor % m, b.e) && b.level >= a.level);
        let k = [1.0, if minus { -1.0 } else { 1.0 }].map(|k| ([Complex::new(k, 0.0); 2], 0.0));
        a.bound =
            bounds(&[a, b]).map(|x| Arc::new(NoiseBound::lincomb(&x, &k, [Complex::default(); 2]).seal()));
        pairs(&mut a.c).into_par_iter().enumerate().for_each(|(i, halves)| {
            for (x, y) in halves.into_iter().zip(&b.c) {
                if minus { self.kernels[i].sub(x, &y[i]) } else { self.kernels[i].add(x, &y[i]) }
            }
        });
    }

    pub fn add(&self, a: &Ciphertext, b: &Ciphertext, minus: bool) -> Ciphertext {
        let mut out = self.truncate(a, a.level.min(b.level));
        self.add_assign(&mut out, b, minus);
        out
    }

    /// The short elements for the scalars of a job, reduced modulo pi^e.
    fn scalars(&self, a: &[&Ciphertext], (k, k0, _, factor): &Job, e: u32) -> Scalars {
        let scalar = |k: Factor, inverse: Factor| {
            self.power(e).scalar(mul_full(mul_full(k % power_of_p(FULL), *factor), inverse))
        };
        (a.iter().zip(k).map(|(a, &k)| scalar(k, inverse_full(a.factor))).collect(), scalar(*k0, 1))
    }

    /// For each part of limb i, the residues of the scalars and then of the constant as a phase, which is k0
    /// / pi^e.
    fn on_parts(&self, (k, k0): &Scalars, e: u32, i: usize) -> [Vec<u64>; 4] {
        let (values, over) =
            (Vec::from_iter(k.iter().chain([k0]).map(|&k| self.parts(k, i))), self.pi_inverse(e, i));
        from_fn(|part| {
            let mut row = Vec::from_iter(values.iter().map(|value| value[part]));
            row[k.len()] = product([row[k.len()], over[part], self.kernels[i].r()], PRIMES[i]);
            row
        })
    }

    /// The sum of k_j a_j, plus k0, with the scalars reduced modulo pi^e.
    pub fn lincomb_mod(&self, a: &[&Ciphertext], job: Job, e: u32) -> Ciphertext {
        let (scalars, (level, factor)) = (self.scalars(a, &job, e), (job.2, job.3));
        assert!(a.iter().all(|x| x.e == a[0].e && x.level >= level));
        let mut c = halves(level);
        pairs(&mut c).into_par_iter().enumerate().for_each(|(i, halves)| {
            let (kernel, k) = (&self.kernels[i], self.on_parts(&scalars, a[0].e, i));
            for (s, half) in halves.into_iter().enumerate() {
                for (part, (out, k)) in half.chunks_mut(PART).zip(&k).enumerate() {
                    let ins = Vec::from_iter(a.iter().map(|x| &x.c[s][i][part * PART..]));
                    kernel.lincomb(out, &ins, &k[..a.len()]);
                    if s == 0 && k[a.len()] != 0 {
                        out.chunks_mut(ROW).for_each(|row| kernel.add(row, &[k[a.len()] as u32; ROW]));
                    }
                }
            }
        });
        let bound = bounds(a).map(|x| {
            let (constant, error) = noise::scalar(scalars.1);
            let k = Vec::from_iter(scalars.0.iter().map(|&k| noise::scalar(k)));
            let mut v = NoiseBound::lincomb(&x, &k, constant);
            v.e.iter_mut().for_each(|e| *e += error);
            Arc::new(v.seal())
        });
        Ciphertext { c, level, factor, e: a[0].e, bound }
    }

    pub fn lincomb(
        &self,
        a: &[&Ciphertext],
        k: &[Factor],
        k0: Factor,
        level: usize,
        factor: Factor,
    ) -> Ciphertext {
        self.lincomb_mod(a, (k.to_vec(), k0, level, factor), a[0].e)
    }

    /// Sums of products of *leaves* with the ciphertexts right, where each leaf is a linear combination of
    /// the ciphertexts base. A group has one job for each right factor and a last job for a term that joins
    /// the sum and gives it its level and factor. All groups come from one pass over the inputs, and no leaf
    /// is stored.
    pub fn leaf_products(
        &self,
        base: &[&Ciphertext],
        right: &[&Ciphertext],
        groups: &[Vec<Job>],
    ) -> Vec<Product> {
        let (e, m) = (base[0].e, right.len());
        let scalars = |jobs: &Vec<Job>| Vec::from_iter(jobs.iter().map(|job| self.scalars(base, job, e)));
        let scalars = Vec::from_iter(groups.iter().map(scalars));
        let bound = |scalars: &Vec<Scalars>| {
            let values =
                |(k, k0): &Scalars| (k.iter().map(|&k| noise::scalar(k)).collect(), noise::scalar(*k0));
            let leaves =
                NoiseBound::lincomb_many(&bounds(base)?, &Vec::from_iter(scalars.iter().map(values)));
            let pairs = Vec::from_iter(leaves.iter().zip(bounds(right)?));
            Some(NoiseBound::mul_sum(&pairs, Some(&leaves[m])))
        };
        let empty = |(jobs, scalars): (&Vec<Job>, _)| {
            let (level, factor) = (jobs[m].2, jobs[m].3);
            assert!(jobs.len() == m + 1 && base.iter().chain(right).all(|x| x.e == e && x.level >= level));
            Product { c: from_fn(|_| Limbs::new(level)), level, factor, e, bound: bound(scalars) }
        };
        let mut out: Vec<Product> = groups.par_iter().zip(&scalars).map(empty).collect();
        let limbs = by_prime(out.iter_mut().flat_map(|product| &mut product.c));
        limbs.into_par_iter().enumerate().for_each(|(i, outs)| {
            let live = groups.iter().zip(&scalars).filter(|(jobs, _)| jobs[m].2 > i);
            let rows = Vec::from_iter(live.flat_map(|(_, jobs)| jobs).map(|job| self.on_parts(job, e, i)));
            for (part, (outs, pi)) in columns(outs, PART).into_iter().zip(self.pi(e, i)).enumerate() {
                // A product of two phases over pi^e lacks one factor pi^e, which the leaves take.
                let factor = |j: usize| if j % (m + 1) < m { pi } else { 1 };
                let row = |(j, row): (usize, &[Vec<u64>; 4])| {
                    Vec::from_iter(row[part].iter().map(|&k| mulm(k, factor(j), PRIMES[i])))
                };
                let k = Vec::from_iter(rows.iter().enumerate().flat_map(row));
                let [b, g] = [base, right].map(|list| parts_of(list.iter().copied(), i, part));
                let mut outs = outs.into_iter();
                let mut outs = Vec::from_iter((0..outs.len() / 3).map(|_| from_fn(|_| outs.next().unwrap())));
                self.kernels[i].leaf_products(&mut outs, [&b[0], &b[1]], [&g[0], &g[1]], &k);
            }
        });
        out
    }

    /// The sum of plaintexts times ciphertexts of one level and exponent, with the first ciphertext's factor.
    pub fn ptdot(&self, a: &[&Ciphertext], plain: &[&Plaintext]) -> Ciphertext {
        let (level, e) = (a[0].level, a[0].e);
        assert!(a.iter().all(|x| x.e == e && x.level == level));
        let mut c = halves(level);
        pairs(&mut c).into_par_iter().enumerate().for_each(|(i, [o0, o1])| {
            let d = Vec::from_iter(plain.iter().map(|p| &p.slots[i]));
            let [k0, k1] = [0, 1].map(|s| Vec::from_iter(a.iter().map(|x| &x.c[s][i])));
            self.kernels[i].dot2(o0, o1, &d, &k0, &k1);
        });
        let embedded = Vec::from_iter(plain.iter().map(|p| &p.embedded));
        let bound = bounds(a).map(|x| Arc::new(NoiseBound::ptdot(&x, &embedded, |j| j).seal()));
        Ciphertext { c, level, factor: a[0].factor, e, bound }
    }

    pub fn ptmul(&self, a: &Ciphertext, plain: &Plaintext) -> Ciphertext {
        self.ptdot(&[a], &[plain])
    }

    /// Adds a plaintext to a ciphertext modulo pi. The public part of the bound gains its embeddings.
    pub fn add_plain(&self, a: &mut Ciphertext, plain: &Plaintext) {
        assert_eq!(a.e, 1);
        a.c[0].slices_mut().into_par_iter().enumerate().for_each(|(i, x)| {
            let mut over = plain.slots[i].to_vec();
            self.scale_parts(&mut over, i, self.pi_inverse(1, i));
            self.kernels[i].add(x, &over);
        });
        a.bound = a.bound.take().map(|bound| Arc::new(bound.plus_public(&plain.embedded)));
    }
}

/// One part of limb i of the halves c0 of these ciphertexts, and of their halves c1.
pub fn parts_of<'a>(
    list: impl Iterator<Item = &'a Ciphertext> + Clone,
    i: usize,
    part: usize,
) -> [Vec<&'a [u32]>; 2] {
    [0, 1].map(|s| list.clone().map(|x| &x.c[s][i][part * PART..][..PART]).collect())
}

/// The bounds of the inputs, or None if one has none or lies under the opening key.
pub fn bounds<'a>(a: &[&'a Ciphertext]) -> Option<Vec<&'a NoiseBound>> {
    a.iter().map(|c| c.bound.as_deref().filter(|x| !x.sub)).collect()
}

/// The bound on the image of a under a map, before the key switch.
pub fn rotated(a: &Ciphertext, map: &Automorphism) -> Option<NoiseBound> {
    Some(bounds(&[a])?[0].rotated(&map.kept))
}

#[cfg(test)]
mod tests;
