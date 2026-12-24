//! The small ring Z[X, ζ7, ζ11] modulo Q, in which the opening key and its shares live.
//!
//! An element has 60 rows of 256 coefficients, in the basis of the primitive roots of unity of orders 7 and
//! 11. The unit of the ring has 1 at X^0 of each row. Modulo Q an element is held as six limbs of 15,360
//! words, in one of two forms. *Residues* are coefficients in [0, p). *Slots* are the evaluation form, in the
//! order of the main ring and with the Montgomery factor of the kernel.
//!
//! These calls serve secrets. They run on the portable kernel and on one thread, do not branch on the values
//! of a vector or divide them, and wipe each result but the public ones on drop. A call of Ring that may take a
//! share also overwrites the stack below it when it ends. Each call panics on a vector too short for it. Only
//! from_integers, from_residues and add_constant panic on input limbs over 15,360 values.
use crate::kernel::{Portable, Tables, entry, exponent, invm, mulm, power_of_generator, powm};
use zeroize::Zeroizing;

pub use crate::kernel::{ROW, Words};

pub(crate) mod public;

/// The coefficients of an element.
pub const DEGREE: usize = 60 * ROW;
/// The count of primes of Q.
pub const LIMBS: usize = 6;
/// The primes of Q, which are the first six of the chain (bgv::PRIMES), written again here so that this module
/// translates to Lean without bgv.
pub const PRIMES: [u64; LIMBS] =
    [232_798_721, 234_572_801, 232_207_361, 231_024_641, 236_346_881, 236_938_241];
/// Extracted ciphertexts hold their value at X^0, and unwanted sums at the other powers of X^16.
pub const STRIDE: usize = 16;
/// A lock key has values at X^0 to X^15 of each row alone. So its product with such a ciphertext keeps the
/// unwanted sums away from these 960 places.
pub const LOCK_KEY_LEN: usize = 60 * STRIDE;
/// The 960 places are read as four polynomials of 240 coefficients.
pub const COLUMN: usize = LOCK_KEY_LEN / 4;

/// The bytes of stack that a call on a share overwrites. The deepest one reaches about 2 kB down.
pub(crate) const STACK: usize = 1 << 13;

/// The place in an element of the run of 16 values that starts at this place of a lock key.
fn placed(at: usize) -> usize {
    at / STRIDE * ROW
}

/// The start of each run in a lock key and in an element.
pub(crate) fn lock_runs() -> impl Iterator<Item = [usize; 2]> {
    (0..LOCK_KEY_LEN).step_by(STRIDE).map(|at| [at, placed(at)])
}

/// The 960 places of one limb of an element.
fn read_limb(out: &mut [u32], all: &[u32]) {
    for run in 0..LOCK_KEY_LEN / STRIDE {
        let (at, from) = (run * STRIDE, placed(run * STRIDE));
        out[at..at + STRIDE].copy_from_slice(&all[from..from + STRIDE]);
    }
}

/// Values modulo 1, in units of 2^-128.
pub type Fractions = Zeroizing<Vec<u128>>;

/// A ciphertext in slots. Its phase is c0 + c1 ok, for the opening key ok.
#[derive(Clone)]
pub struct Ciphertext {
    /// The half that carries the payload.
    pub c0: Words,
    /// The half that meets the key.
    pub c1: Words,
}

/// A public matrix over Z[X]/(X^256 + 1) in evaluation form, by limb, row and column.
pub struct Multipliers {
    values: Vec<u32>,
    rows: usize,
    columns: usize,
}

/// The tables of one prime: the transforms of the whole ring and of one row.
struct Limb {
    whole: Portable,
    /// The place of each row, and of each slot of a row, in the order of the ring's own transform.
    rows: Vec<usize>,
    order: [u8; ROW],
    row: Portable,
    /// The inverse of Q/p modulo p.
    crt: u64,
}

/// The tables of the small ring.
pub struct Ring([Limb; LIMBS]);

impl Default for Ring {
    fn default() -> Self {
        Self::new()
    }
}

pub(crate) fn zeros(count: usize) -> Words {
    Zeroizing::new(vec![0; count])
}

/// The residue of an integer of size below 2^62. Adding a multiple of p above 2^62 makes it positive (a wrap
/// for x < 0). Barrett's quotient leaves a rest below 2p. Below p, rest - p wraps, so min picks the rest.
#[inline(always)]
fn residue(x: i64, p: u64, reciprocal: u64) -> u32 {
    let y = (x as u64).wrapping_add((reciprocal / 4 + 1) * p);
    let quotient = ((y as u128).wrapping_mul(reciprocal as u128) >> 64) as u64;
    let rest = y.wrapping_sub(quotient.wrapping_mul(p)) as u32;
    rest.min(rest.wrapping_sub(p as u32))
}

/// The residues of integers of size below 2^62 modulo a prime below 2^31, with no branch or division on them.
pub fn reduce(out: &mut [u32], x: &[i64], p: u64) {
    assert!(x.len() >= out.len());
    let reciprocal = u64::MAX / p;
    for i in 0..out.len() {
        out[i] = residue(x[i], p, reciprocal);
    }
}

/// The product modulo m of the primes other than skip.
fn product_but(skip: u64, m: u64) -> u64 {
    let mut product = 1;
    for i in 0..LIMBS {
        if PRIMES[i] != skip {
            product = mulm(product, PRIMES[i] % m, m);
        }
    }
    product
}

/// round(Q num / den) modulo each prime. It is (Q num + den/2 - rest)/den, and Q vanishes modulo the prime.
pub(crate) fn scaled(num: u64, den: u64) -> [u64; LIMBS] {
    let rest = (mulm(product_but(0, den), num % den, den) + den / 2) % den;
    let mut out = [0; LIMBS];
    for i in 0..LIMBS {
        let p = PRIMES[i];
        out[i] = mulm((den / 2 % p + p - rest % p) % p, invm(den, p), p);
    }
    out
}

/// Adds y / p modulo 1, within one unit. The product with low stays below 2^92.
fn add_fractions(out: &mut [u128], y: &[u32], p: u64) {
    assert!(y.len() >= out.len());
    let (high, low) = (u128::MAX / p as u128, ((u128::MAX % p as u128 + 1) << 64) / p as u128);
    for t in 0..out.len() {
        let y = y[t] as u128;
        out[t] = out[t].wrapping_add(y.wrapping_mul(high)).wrapping_add(y.wrapping_mul(low) >> 64);
    }
}

/// The sum over the limbs of y_i / p_i modulo 1, within seven units (6 + 6/2^36 at most).
fn sum_fractions(y: &[u32], count: usize) -> Fractions {
    let (n, mut out) = (y.len() / LIMBS, Zeroizing::new(vec![0u128; count]));
    for i in 0..LIMBS {
        add_fractions(&mut out, &y[i * n..], PRIMES[i]);
    }
    out
}

/// The odd k with base^k = x.
fn odd_log(base: u64, x: u64, p: u64) -> usize {
    let mut k = 1;
    while powm(base, k as u64, p) != x {
        k += 2;
        assert!(k < 512);
    }
    k
}

/// The e with base^(g^e) = x, for the generator g of the prime r.
fn generator_log(base: u64, x: u64, r: usize, p: u64) -> usize {
    let mut e = 0;
    while powm(base, power_of_generator(r, e) as u64, p) != x {
        e += 1;
        assert!(e < r - 1);
    }
    e
}

#[inline(always)]
fn gather(out: &mut [u32], row: &[u32], order: &[u8; ROW]) {
    assert!(out.len() == ROW && row.len() == ROW);
    for j in 0..ROW {
        out[j] = row[order[j] as usize];
    }
}

#[inline(always)]
pub(crate) fn scatter(row: &mut [u32], slots: &[u32], order: &[u8; ROW]) {
    assert!(row.len() == ROW && slots.len() == ROW);
    for j in 0..ROW {
        row[order[j] as usize] = slots[j];
    }
}

impl Limb {
    fn new(p: u64) -> Self {
        let (big, small) = (Tables::new(&[5, 7, 11], p), Tables::new(&[7, 11], p));
        let k = odd_log(small.psi, big.psi, p);
        let a = generator_log(small.omega[0], big.omega[1], 7, p);
        let b = generator_log(small.omega[1], big.omega[2], 11, p);
        let (mut rows, mut order) = (Vec::new(), [0; ROW]);
        for r in 0..60 {
            rows.push((r / 10 + a) % 6 * 10 + (r % 10 + b) % 10);
        }
        for j in 0..ROW {
            order[j] = entry(exponent(j) * k) as u8;
        }
        Self {
            whole: Portable::new(&[7, 11], p),
            rows,
            order,
            row: Portable::new(&[], p),
            crt: invm(product_but(p, p), p),
        }
    }

    fn slots(&self, out: &mut [u32], x: &[u32]) {
        let mut a = zeros(DEGREE);
        a[..x.len()].copy_from_slice(x);
        self.whole.ntt(&mut a);
        for r in 0..60 {
            let at = self.rows[r] * ROW;
            gather(&mut out[r * ROW..(r + 1) * ROW], &a[at..at + ROW], &self.order);
        }
        self.whole.smul(out, self.whole.r());
    }

    fn coefficients(&self, out: &mut [u32], v: &[u32], scale: u64) {
        for r in 0..60 {
            let at = self.rows[r] * ROW;
            scatter(&mut out[at..at + ROW], &v[r * ROW..(r + 1) * ROW], &self.order);
        }
        let p = self.whole.p();
        self.whole.intt(out, mulm(invm(self.whole.r(), p), scale, p));
    }

    fn multiplier(&self, out: &mut [u32], a: &[i64], scale: u64) {
        let p = self.row.p();
        reduce(out, a, p);
        self.row.ntt(out);
        self.row.smul(out, mulm(mulm(self.row.r(), scale % p, p), self.crt, p));
    }

    fn multipliers(&self, out: &mut [u32], a: &[Vec<Vec<i64>>], scale: &[u64]) {
        let columns = scale.len();
        for x in 0..out.len() / ROW {
            self.multiplier(
                &mut out[x * ROW..(x + 1) * ROW],
                &a[x / columns][x % columns],
                scale[x % columns],
            );
        }
    }

    /// Fills the four columns of each vector, whose limb starts at the word at, and puts them in evaluation
    /// form.
    fn columns(&self, x: &mut [u32], vectors: &[Words], at: usize) {
        for column in 0..x.len() / ROW {
            let from = at + column % 4 * COLUMN;
            x[column * ROW..column * ROW + COLUMN].copy_from_slice(&vectors[column / 4][from..from + COLUMN]);
            self.row.ntt(&mut x[column * ROW..(column + 1) * ROW]);
        }
    }

    fn multiply_row(&self, out: &mut [u32], values: &[u32], x: &[u32], columns: usize) {
        for column in 0..columns {
            self.row.mac(out, &values[column * ROW..], &x[column * ROW..]);
        }
        self.row.intt(out, 1);
    }

    fn multiply_rows(&self, out: &mut [u32], values: &[u32], x: &[u32], columns: usize) {
        for r in 0..out.len() / ROW {
            self.multiply_row(&mut out[r * ROW..(r + 1) * ROW], &values[r * (columns * ROW)..], x, columns);
        }
    }
}

fn limbs() -> [Limb; LIMBS] {
    let p = PRIMES;
    [Limb::new(p[0]), Limb::new(p[1]), Limb::new(p[2]), Limb::new(p[3]), Limb::new(p[4]), Limb::new(p[5])]
}

/// The factor of each term for limb i.
fn column(k: &[[u64; LIMBS]], i: usize) -> Vec<u64> {
    let mut out = Vec::new();
    for j in 0..k.len() {
        out.push(k[j][i]);
    }
    out
}

impl Ring {
    /// Forms the tables.
    pub fn new() -> Self {
        Self(limbs())
    }

    /// Slots from integer coefficients of size below 2^62. Coefficients past the given ones are zero.
    pub fn from_integers(&self, x: &[i64]) -> Words {
        ct::wiped!(STACK, {
            let (n, mut residues) = (x.len(), zeros(LIMBS * x.len()));
            for i in 0..LIMBS {
                reduce(&mut residues[i * n..(i + 1) * n], x, PRIMES[i]);
            }
            self.from_residues(&residues)
        })
    }

    /// Slots from six limbs of residues of one length. Coefficients past the given ones are zero.
    pub fn from_residues(&self, x: &[u32]) -> Words {
        ct::wiped!(STACK, {
            let (n, mut out) = (x.len() / LIMBS, zeros(LIMBS * DEGREE));
            for i in 0..LIMBS {
                self.0[i].slots(&mut out[i * DEGREE..(i + 1) * DEGREE], &x[i * n..(i + 1) * n]);
            }
            out
        })
    }

    fn coefficients(&self, v: &[u32], scale: &[u64; LIMBS]) -> Words {
        let mut out = zeros(LIMBS * DEGREE);
        for i in 0..LIMBS {
            self.0[i].coefficients(
                &mut out[i * DEGREE..(i + 1) * DEGREE],
                &v[i * DEGREE..(i + 1) * DEGREE],
                scale[i],
            );
        }
        out
    }

    /// The first count residues of each limb of an element in slots.
    pub fn residues(&self, v: &[u32], count: usize) -> Words {
        ct::wiped!(STACK, {
            let (all, mut out) = (self.coefficients(v, &[1; LIMBS]), zeros(LIMBS * count));
            for i in 0..LIMBS {
                out[i * count..(i + 1) * count].copy_from_slice(&all[i * DEGREE..i * DEGREE + count]);
            }
            out
        })
    }

    /// Slots without the Montgomery factor, for hashing.
    pub fn plain(&self, v: &[u32]) -> Words {
        ct::wiped!(STACK, {
            let (mut out, mut k) = (Zeroizing::new(v.to_vec()), [0; LIMBS]);
            for i in 0..LIMBS {
                k[i] = invm(self.0[i].whole.r(), PRIMES[i]);
            }
            self.scale(&mut out, &k);
            out
        })
    }

    /// The way back.
    pub fn from_plain(&self, v: &[u32]) -> Words {
        ct::wiped!(STACK, {
            let (mut out, mut k) = (Zeroizing::new(v.to_vec()), [0; LIMBS]);
            for i in 0..LIMBS {
                k[i] = self.0[i].whole.r();
            }
            self.scale(&mut out, &k);
            out
        })
    }

    /// The product of two elements in slots.
    pub fn mul(&self, a: &[u32], b: &[u32]) -> Words {
        ct::wiped!(STACK, {
            let mut out = zeros(LIMBS * DEGREE);
            for i in 0..LIMBS {
                self.0[i].whole.mul(
                    &mut out[i * DEGREE..(i + 1) * DEGREE],
                    &a[i * DEGREE..],
                    &b[i * DEGREE..],
                );
            }
            out
        })
    }

    /// Adds b to a. Sums, differences and multiples serve slots and residues alike, with six limbs of any one
    /// length.
    pub fn add(&self, a: &mut [u32], b: &[u32]) {
        ct::wiped!(STACK, {
            let n = a.len() / LIMBS;
            for i in 0..LIMBS {
                self.0[i].whole.add(&mut a[i * n..(i + 1) * n], &b[i * n..(i + 1) * n]);
            }
        })
    }

    /// Subtracts b from a.
    pub fn subtract(&self, a: &mut [u32], b: &[u32]) {
        ct::wiped!(STACK, {
            let n = a.len() / LIMBS;
            for i in 0..LIMBS {
                self.0[i].whole.sub(&mut a[i * n..(i + 1) * n], &b[i * n..(i + 1) * n]);
            }
        })
    }

    /// Multiplies limb i by k[i].
    pub fn scale(&self, a: &mut [u32], k: &[u64; LIMBS]) {
        ct::wiped!(STACK, {
            let n = a.len() / LIMBS;
            for i in 0..LIMBS {
                self.0[i].whole.smul(&mut a[i * n..(i + 1) * n], k[i]);
            }
        })
    }

    /// The sum over j of k_j a_j, where each factor k_j is given modulo each prime.
    pub fn combine(&self, a: &[Words], k: &[[u64; LIMBS]]) -> Words {
        ct::wiped!(STACK, {
            let (n, mut out) = (a[0].len() / LIMBS, zeros(a[0].len()));
            for i in 0..LIMBS {
                self.0[i].whole.lincomb_at(&mut out[i * n..(i + 1) * n], a, i * n, &column(k, i));
            }
            out
        })
    }

    /// The first count coefficients of an element in slots, as fractions of Q within seven units.
    pub fn fractions(&self, v: &[u32], count: usize) -> Fractions {
        ct::wiped!(STACK, {
            let mut scale = [0; LIMBS];
            for i in 0..LIMBS {
                scale[i] = self.0[i].crt;
            }
            sum_fractions(&self.coefficients(v, &scale), count)
        })
    }

    /// Residues as fractions of Q, within seven units.
    pub fn residue_fractions(&self, x: &[u32]) -> Fractions {
        ct::wiped!(STACK, {
            let (mut y, mut k) = (Zeroizing::new(x.to_vec()), [0; LIMBS]);
            for i in 0..LIMBS {
                k[i] = self.0[i].crt;
            }
            self.scale(&mut y, &k);
            sum_fractions(&y, x.len() / LIMBS)
        })
    }

    /// round(Q num / den) modulo each prime.
    pub fn scaled(&self, num: u64, den: u64) -> [u64; LIMBS] {
        scaled(num, den)
    }

    /// Adds round(Q num / den) times the unit of the ring to the phase.
    pub fn add_constant(&self, c: &mut Ciphertext, num: u64, den: u64) {
        let (x, n) = (scaled(num, den), c.c0.len() / LIMBS);
        for i in 0..LIMBS {
            let unit = vec![mulm(x[i], self.0[i].whole.r(), PRIMES[i]) as u32; DEGREE];
            self.0[i].whole.add(&mut c.c0[i * n..(i + 1) * n], &unit);
        }
    }

    /// v(X) times a ciphertext.
    pub fn times_x(&self, v: &[i64; ROW], c: &Ciphertext) -> Ciphertext {
        let mut rows = Vec::with_capacity(DEGREE);
        for _ in 0..DEGREE / ROW {
            rows.extend_from_slice(v);
        }
        let x = self.from_integers(&rows);
        Ciphertext { c0: self.mul(&x, &c.c0), c1: self.mul(&x, &c.c1) }
    }

    /// The values of an element in slots at X^0 to X^15 of each row, as residues. The value at row r and X^i
    /// has the index 16 r + i. The other coefficients of a phase depend on secrets in other ways, and are
    /// wiped here.
    pub fn lock_coefficients(&self, v: &[u32]) -> Words {
        ct::wiped!(STACK, {
            let (all, mut out) = (self.coefficients(v, &[1; LIMBS]), zeros(LIMBS * LOCK_KEY_LEN));
            for i in 0..LIMBS {
                read_limb(
                    &mut out[i * LOCK_KEY_LEN..(i + 1) * LOCK_KEY_LEN],
                    &all[i * DEGREE..(i + 1) * DEGREE],
                );
            }
            out
        })
    }

    /// The matrix with these entries of 256 coefficients, by row and column, with column c times scale c.
    pub fn multipliers(&self, a: &[Vec<Vec<i64>>], scale: &[u64]) -> Multipliers {
        let (rows, columns) = (a.len(), scale.len());
        let n = rows * columns * ROW;
        let mut values = vec![0u32; LIMBS * n];
        for i in 0..LIMBS {
            self.0[i].multipliers(&mut values[i * n..(i + 1) * n], a, scale);
        }
        Multipliers { values, rows, columns }
    }

    /// The matrix times a vector of polynomials, as fractions of Q. Each input has 960 values a limb, which
    /// fill four columns of 240 coefficients, and the last 16 coefficients of a column are zero.
    pub fn multiply_columns(&self, a: &Multipliers, vectors: &[Words]) -> Fractions {
        ct::wiped!(STACK, {
            let (m, n) = (a.columns * ROW, a.rows * ROW);
            let (mut x, mut out) = (zeros(LIMBS * m), zeros(LIMBS * n));
            for i in 0..LIMBS {
                self.0[i].columns(&mut x[i * m..(i + 1) * m], vectors, i * LOCK_KEY_LEN);
            }
            for i in 0..LIMBS {
                let values = &a.values[i * (n * a.columns)..];
                self.0[i].multiply_rows(&mut out[i * n..(i + 1) * n], values, &x[i * m..], a.columns);
            }
            sum_fractions(&out, n)
        })
    }
}

#[cfg(test)]
mod tests;
