//! The rows of the public table.
//!
//! A row is an RLWE ciphertext (c0, c1), held as residues modulo a list of primes, one limb for each prime.
//! The half c1 is uniform and comes from a public seed, so a table stores c0 alone. This module names the
//! rows and gives their shapes. How the halves are stored, hashed and expanded is left to the caller.
use crate::bgv::{LEVELS, PRIMES, places};
use crate::circuit::{BOTTOM, CONJUGATE_LEVEL, CONJUGATE_ROWS, SEED_ROWS};
use crate::keys::{self, SHAPES};
use crate::lock::LOCK_KEYS;
use crate::opening;
use crate::plaintext::DEGREE;

/// What a row encrypts. The first three kinds lie in the small ring under the opening key, and the others in
/// the main ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowKind {
    /// The key part s1, scaled by round(Q/q).
    SigningKey,
    /// Zero. Three such rows let a party test a share of the opening key.
    Zero,
    /// One of the four GSW rows of a lock key.
    Lock,
    /// The relinearization key, on the square of the main key.
    Relinearize,
    /// The switching key from the main key to the opening key. It alone of the main ring's rows lies under
    /// the opening key.
    ToOpening,
    /// The Galois key of X -> X^449, which rotates slots by 16.
    Rotate16,
    /// The Galois key of the Frobenius map.
    Frobenius,
    /// The Galois key of zeta_5 -> zeta_5^-1.
    InvertZeta5,
    /// The Galois key of X -> X^5, from which the short rotations of slots and of the seed rows are derived.
    RotateSource,
    /// The Galois key of zeta_11 -> zeta_11^2, from which its powers are derived.
    Zeta11Source,
    /// The Galois key of X -> X^-1 joined with zeta_7 -> zeta_7^2, from which both parts are derived.
    InvertSource,
    /// One row of the generator's seed.
    Seed,
    /// The conjugate key s*, laid out so that a product with the encrypted nonce gives x s*.
    ConjugateKey,
    /// The rounded autocorrelation Gamma of the key.
    Gamma,
}

impl RowKind {
    /// A name for domain separation, such as that of the hash that expands the uniform half.
    pub fn label(self) -> &'static str {
        match self {
            Self::SigningKey => "signing-key",
            Self::Zero => "zero",
            Self::Lock => "lock",
            Self::Relinearize => "relinearize",
            Self::ToOpening => "to-opening",
            Self::Rotate16 => "rotate-16",
            Self::Frobenius => "frobenius",
            Self::InvertZeta5 => "invert-zeta5",
            Self::RotateSource => "rotate-source",
            Self::Zeta11Source => "zeta11-source",
            Self::InvertSource => "invert-source",
            Self::Seed => "seed",
            Self::ConjugateKey => "conjugate-key",
            Self::Gamma => "gamma",
        }
    }

    /// The place in the list of switching keys, if the row belongs to one.
    pub(crate) fn key(self) -> Option<usize> {
        match self {
            Self::Relinearize => Some(keys::RELINEARIZE),
            Self::ToOpening => Some(keys::TO_OPENING),
            Self::Rotate16 => Some(keys::ROTATE_16_TOP),
            Self::Frobenius => Some(keys::FROBENIUS),
            Self::InvertZeta5 => Some(keys::INVERT_ZETA5),
            Self::RotateSource => Some(keys::ROTATE_SOURCE),
            Self::Zeta11Source => Some(keys::ZETA11_SOURCE),
            Self::InvertSource => Some(keys::INVERT_SOURCE),
            _ => None,
        }
    }
}

/// The shape of one row.
#[derive(Clone, Debug)]
pub struct Row {
    /// What the row encrypts.
    pub kind: RowKind,
    /// The row's number among those of its kind.
    pub number: usize,
    /// The primes of its limbs.
    pub primes: Vec<u64>,
    /// The values in one limb, which is the degree of the row's ring.
    pub count: usize,
}

impl Row {
    /// Whether both halves have the row's length, with each value below its prime.
    pub(crate) fn holds(&self, halves: &[Vec<u32>; 2]) -> bool {
        let fits = |half: &Vec<u32>| {
            let mut limbs = half.chunks(self.count).zip(&self.primes);
            half.len() == self.primes.len() * self.count
                && limbs.all(|(limb, &p)| limb.iter().all(|&value| u64::from(value) < p))
        };
        halves.iter().all(fits)
    }
}

/// Gives the halves c0 and c1 of a row as residues, limb after limb, or None if it has no such row. Rows of
/// the main ring come in slots (evaluation form), and rows of the small ring by coefficient.
pub type Source<'a> = &'a mut dyn FnMut(&Row) -> Option<[Vec<u32>; 2]>;

/// The switching keys that a table holds, in its order. All other keys are derived from these.
const STORED_KEYS: [RowKind; 8] = [
    RowKind::Relinearize,
    RowKind::ToOpening,
    RowKind::Rotate16,
    RowKind::Frobenius,
    RowKind::InvertZeta5,
    RowKind::RotateSource,
    RowKind::Zeta11Source,
    RowKind::InvertSource,
];

/// The rows of one kind in the main ring, on the first level primes of the chain and some special primes.
fn rows_of(kind: RowKind, count: usize, level: usize, special: usize) -> impl Iterator<Item = Row> {
    let primes: Vec<u64> = places(level, special).iter().map(|&i| PRIMES[i]).collect();
    (0..count).map(move |number| Row { kind, number, primes: primes.clone(), count: DEGREE })
}

/// The 48 rows of the main ring, in the order in which the evaluator loads them. A switching key has one row
/// for each digit.
pub fn main_rows() -> Vec<Row> {
    let mut rows = Vec::new();
    for kind in STORED_KEYS {
        let shape = &SHAPES[kind.key().expect("a stored key")];
        rows.extend(rows_of(kind, shape.starts.len(), shape.level, shape.special));
    }
    rows.extend(rows_of(RowKind::Seed, SEED_ROWS, LEVELS, 0));
    rows.extend(rows_of(RowKind::ConjugateKey, CONJUGATE_ROWS, CONJUGATE_LEVEL, 0));
    rows.extend(rows_of(RowKind::Gamma, 1, BOTTOM, 0));
    rows
}

/// The 20 lock rows, on the six primes of Q and two special primes. Row (h, g) of lock key k has the number 4
/// k + 2 h + g, and meets digit g of half h of a ciphertext.
pub fn lock_rows() -> Vec<Row> {
    let row = |number| Row {
        kind: RowKind::Lock,
        number,
        primes: opening::public::primes(),
        count: opening::DEGREE,
    };
    (0..4 * LOCK_KEYS).map(row).collect()
}

/// A row of the small ring on the six primes of Q: the row on s1, or an encryption of zero.
pub fn small_row(kind: RowKind, number: usize) -> Row {
    Row { kind, number, primes: opening::PRIMES.to_vec(), count: opening::DEGREE }
}

/// The place of a prime among those of the chain and the special ones.
pub(crate) fn place(prime: u64) -> usize {
    PRIMES.iter().position(|&p| p == prime).expect("a prime of the chain")
}
