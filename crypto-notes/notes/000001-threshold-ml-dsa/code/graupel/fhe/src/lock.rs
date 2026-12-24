//! The products of a ciphertext with the lock keys.
//!
//! A lock key D is a short secret of the small ring that no party holds. The table has a GSW encryption of
//! each lock key under the opening key. The external product of a ciphertext with it is a ciphertext whose
//! phase is D times the phase of the input, plus noise of a fixed worst case. If the input encrypts zero, the
//! product holds noise alone. If it does not, the product holds a multiple of D, from which the protocol
//! forms an LWE mask.
//!
//! All parties must get equal words, so each rounding here is exact in integers. All inputs are public, and no
//! call starts a thread.
use crate::kernel::{invm, mulm};
use crate::opening::public::{PublicLimb, PublicRing};
use crate::opening::{Ciphertext, DEGREE, LIMBS, Words, zeros};
use crate::table::{Source, lock_rows};

/// Four lock keys guard the four digits of the opened statistic in base p, and one guards the reject bit.
pub const LOCK_KEYS: usize = 5;
/// A lock row has limbs for the six primes of Q and for two special primes, whose product is Q'.
const SPECIAL: usize = 2;
const WIDE: usize = LIMBS + SPECIAL;
/// Each half of a ciphertext splits into two digits of three primes.
const DIGIT: usize = 3;
/// The low words of wide sums have 30 bits, so that all products are of two 32-bit values.
const LOW: u128 = (1 << 30) - 1;

/// The GSW encryptions of up to five lock keys, four rows for each. [Lock::products] needs all five.
pub struct Lock {
    limbs: Vec<PublicLimb>,
    /// The limbs of all rows, by row, half and prime, in the slot order of the small ring's own transform.
    rows: Vec<u32>,
}

/// start times the product of all primes but number skip, modulo p. opening has a like call over Q's primes alone;
/// this one takes the list, since a lock row also spans the special primes.
fn product_but(primes: &[u64], skip: usize, start: u64, p: u64) -> u64 {
    let mut product = start;
    for i in 0..primes.len() {
        if i != skip {
            product = mulm(product, primes[i] % p, p);
        }
    }
    product
}

/// An element x centred modulo the product q of K primes, in a form that moves to other primes. With y_i = x
/// (q/p_i)^-1 modulo p_i, the sum of y_i q/p_i is x + v q, where v is the integer nearest to the sum over q.
/// No tie occurs, since q is odd.
struct Centred<const K: usize> {
    primes: [u64; K],
    /// The limbs y_i, and then v.
    terms: Vec<u32>,
}

/// The high and the low words of q/p_i, and of the thresholds q/2, 3q/2 and so on.
fn wide_constants<const K: usize>(primes: &[u64; K]) -> ([[u64; 2]; K], [[u64; 2]; K]) {
    let mut q = 1u128;
    for i in 0..K {
        q *= primes[i] as u128;
    }
    let (mut others, mut thresholds) = ([[0; 2]; K], [[0; 2]; K]);
    for i in 0..K {
        let (other, threshold) = (q / primes[i] as u128, (i as u128 + 1) * q - q / 2);
        others[i] = [(other >> 30) as u64, (other & LOW) as u64];
        thresholds[i] = [(threshold >> 30) as u64, (threshold & LOW) as u64];
    }
    (others, thresholds)
}

/// v at coefficient j: the count of thresholds that the sum of y_i q/p_i passes. For two primes below 2^30 or
/// three below 2^28, each sum stays below 2^62.
fn multiple<const K: usize>(y: &[u32], j: usize, others: &[[u64; 2]; K], thresholds: &[[u64; 2]; K]) -> u32 {
    let (mut high, mut low) = (0u64, 0u64);
    for i in 0..K {
        let y = y[i * DEGREE + j] as u64;
        high += y * others[i][0];
        low += y * others[i][1];
    }
    let (high, low, mut v) = (high + (low >> 30), low & LOW as u64, 0);
    for i in 0..K {
        v += (high >= thresholds[i][0] + (low < thresholds[i][1]) as u64) as u32;
    }
    v
}

impl<const K: usize> Centred<K> {
    /// From the limbs y_i.
    fn new(primes: [u64; K], mut terms: Vec<u32>) -> Self {
        let (others, thresholds) = wide_constants(&primes);
        for j in 0..DEGREE {
            let v = multiple(&terms, j, &others, &thresholds);
            terms.push(v);
        }
        Self { primes, terms }
    }

    /// From K limbs in slots, whose tables start at limbs[first].
    fn from_slots(limbs: &[PublicLimb], first: usize, slots: &[u32]) -> Self {
        let (mut primes, mut terms) = ([0; K], Vec::with_capacity((K + 1) * DEGREE));
        terms.extend_from_slice(slots);
        for i in 0..K {
            primes[i] = limbs[first + i].whole.p();
        }
        for i in 0..K {
            let kernel = &limbs[first + i].whole;
            let scale = invm(product_but(&primes, i, kernel.r(), primes[i]), primes[i]);
            kernel.intt(&mut terms[i * DEGREE..(i + 1) * DEGREE], scale);
        }
        Self::new(primes, terms)
    }

    /// The element in slots modulo the prime of another limb.
    fn on(&self, limb: &PublicLimb, out: &mut [u32]) {
        let (p, r, mut factors) = (limb.whole.p(), limb.whole.r(), Vec::with_capacity(K + 1));
        for i in 0..K {
            factors.push(product_but(&self.primes, i, r, p));
        }
        factors.push(p - product_but(&self.primes, K, r, p));
        limb.whole.lincomb_strided(out, &self.terms, DEGREE, &factors);
        limb.whole.ntt(out);
    }
}

impl Lock {
    /// Reads the rows of [lock_rows] in order. It gives None if a row is missing, has another length or holds
    /// a value out of range.
    pub fn load(source: Source) -> Option<Self> {
        let mut rows = Vec::new();
        for row in lock_rows() {
            rows.extend(source(&row).filter(|halves| row.holds(halves))?.concat());
        }
        Some(Self::from_rows(rows))
    }

    /// From the residues of four rows for each key by coefficient, listed by row, half and prime.
    fn from_rows(mut rows: Vec<u32>) -> Self {
        let limbs = PublicRing::new().0;
        for at in 0..rows.len() / DEGREE {
            let kernel = &limbs[at % WIDE].whole;
            kernel.ntt(&mut rows[at * DEGREE..(at + 1) * DEGREE]);
            kernel.smul(&mut rows[at * DEGREE..(at + 1) * DEGREE], kernel.r());
        }
        Self { rows, limbs }
    }

    /// Appends digit g of a half: its centred value modulo three primes of Q, on all eight limbs.
    fn append_digit(&self, half: &[u32], g: usize, digits: &mut Vec<u32>) {
        let (first, mut digit) = (DIGIT * g, vec![0; WIDE * DEGREE]);
        for i in first..first + DIGIT {
            self.limbs[i]
                .to_own_order(&half[i * DEGREE..(i + 1) * DEGREE], &mut digit[i * DEGREE..(i + 1) * DEGREE]);
        }
        let own = &digit[first * DEGREE..(first + DIGIT) * DEGREE];
        let centred = Centred::<DIGIT>::from_slots(&self.limbs, first, own);
        for i in 0..WIDE {
            if i < first || i >= first + DIGIT {
                centred.on(&self.limbs[i], &mut digit[i * DEGREE..(i + 1) * DEGREE]);
            }
        }
        digits.extend_from_slice(&digit);
    }

    /// The two digits of c0, and then those of c1.
    fn digits(&self, ct: &Ciphertext) -> Vec<u32> {
        let mut digits = Vec::with_capacity(4 * WIDE * DEGREE);
        self.append_digit(&ct.c0, 0, &mut digits);
        self.append_digit(&ct.c0, 1, &mut digits);
        self.append_digit(&ct.c1, 0, &mut digits);
        self.append_digit(&ct.c1, 1, &mut digits);
        digits
    }

    /// The nearest integers to x / Q', modulo Q, in the common order of slots.
    fn divided(&self, mut x: Vec<u32>) -> Words {
        let rest = Centred::<SPECIAL>::from_slots(&self.limbs, LIMBS, &x[LIMBS * DEGREE..]);
        let (mut out, mut moved) = (zeros(LIMBS * DEGREE), vec![0; DEGREE]);
        for i in 0..LIMBS {
            let (limb, p) = (&self.limbs[i], self.limbs[i].whole.p());
            rest.on(limb, &mut moved);
            limb.whole.sub(&mut x[i * DEGREE..(i + 1) * DEGREE], &moved);
            limb.whole.smul(
                &mut x[i * DEGREE..(i + 1) * DEGREE],
                invm(product_but(&rest.primes, SPECIAL, 1, p), p),
            );
            limb.to_common_order(&x[i * DEGREE..(i + 1) * DEGREE], &mut out[i * DEGREE..(i + 1) * DEGREE]);
        }
        out
    }

    /// Adds limb i of the four digits times limb i of one half of the four rows of a key.
    fn add_products(&self, out: &mut [u32], digits: &[u32], key: usize, half: usize, i: usize) {
        for g in 0..4 {
            let (digit, row) = ((g * WIDE + i) * DEGREE, (((4 * key + g) * 2 + half) * WIDE + i) * DEGREE);
            self.limbs[i].whole.mac(out, &digits[digit..digit + DEGREE], &self.rows[row..row + DEGREE]);
        }
    }

    /// One half of an external product: the sum of the digits times the rows, over Q'.
    fn half(&self, digits: &[u32], key: usize, half: usize) -> Words {
        let mut sum = vec![0; WIDE * DEGREE];
        for i in 0..WIDE {
            self.add_products(&mut sum[i * DEGREE..(i + 1) * DEGREE], digits, key, half, i);
        }
        self.divided(sum)
    }

    /// The external product with one lock key. The half c0 is empty unless both is set.
    fn product(&self, digits: &[u32], key: usize, both: bool) -> Ciphertext {
        let c0 = if both { self.half(digits, key, 0) } else { zeros(0) };
        Ciphertext { c0, c1: self.half(digits, key, 1) }
    }

    /// The products of two ciphertexts with the lock keys: delta, the statistic less its claimed value, meets
    /// the keys 0 to 3, and the reject bit meets key 4. Only the first party adds the halves c0 to its share
    /// of a phase, so they are empty unless first is set. A share of a product's phase may be read through
    /// [crate::opening::Ring::lock_coefficients] alone.
    pub fn products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS] {
        let (of_delta, of_reject) = (self.digits(delta), self.digits(reject));
        [
            self.product(&of_delta, 0, first),
            self.product(&of_delta, 1, first),
            self.product(&of_delta, 2, first),
            self.product(&of_delta, 3, first),
            self.product(&of_reject, 4, first),
        ]
    }
}

#[cfg(test)]
mod tests;
