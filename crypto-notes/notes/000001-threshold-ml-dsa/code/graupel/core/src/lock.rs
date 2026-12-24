//! The lock: it carries each party's unlock key, and hides it unless the coordinator returned the true v and the
//! attempt passed.
//!
//! With delta = v - v' and the verdict b' at the returned value v', the parties hold shares of
//!
//!   Lambda = sum over k < 4 of p^k (B_k g_k) delta/p^4, plus (B_4 g_4)(1 - b')/p, modulo 1,
//!
//! for five secret lock keys g_k and hashed matrices B_k. It is 0 if delta = 0 and b' = 1. Otherwise one term is a
//! module-LWE sample modulo p under an honest party's noise. Four keys serve delta, since p may divide it.
use crate::gate::{P, P4, POWERS};
use crate::hash::{self, Digest};
use crate::sharing::Weighted;
use crate::wire;
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::{Ciphertext, Fractions, ROW, Ring, Words};
use zeroize::Zeroizing;

/// The modulus of a coordinate of the lock.
pub const MODULUS: u64 = 1 << 11;
/// The bytes of an unlock key.
pub const UNLOCK_KEY: usize = 32;
/// The columns of each matrix B_k.
const COLUMNS: usize = 4;

/// Where the unlock keys lie: the bits that a coordinate carries, and the coordinates of one party and of all.
#[derive(Clone, Copy)]
pub struct Layout {
    /// The bits that a coordinate carries.
    pub bits: u32,
    /// The coordinates of one party.
    pub own: usize,
    /// The count of coordinates.
    pub count: usize,
}

impl Layout {
    /// The noise of more signers leaves room for fewer bits.
    pub fn of(signers: usize) -> Self {
        let bits = if signers <= 8 {
            4
        } else if signers <= 32 {
            3
        } else {
            2
        };
        let own = (8 * UNLOCK_KEY + bits - 1) / bits;
        Self { bits: bits as u32, own, count: own * signers }
    }

    /// Symbol n of a key, low bit first, with zero bits past the end. The one branch reads the length alone.
    fn symbol(self, key: &[u8], n: usize) -> u64 {
        let at = self.bits as usize * n;
        let next = if at / 8 + 1 < key.len() { key[at / 8 + 1] } else { 0 };
        (key[at / 8] as u64 + 256 * next as u64) >> (at % 8) & ((1 << self.bits) - 1)
    }

    /// Adds a key in the top bits of the coordinates of the signer at this place.
    pub fn add_key(self, place: usize, key: &[u8], x: &mut [u64]) {
        let (first, step) = (self.own * place, MODULUS >> self.bits);
        for n in 0..self.own {
            // Both terms lie below 2^11, so the sum cannot wrap.
            x[first + n] = x[first + n].wrapping_add(self.symbol(key, n).wrapping_mul(step)) & (MODULUS - 1);
        }
    }

    /// The key of the signer at this place, as the sum of all shares shows it.
    pub fn read_key(self, place: usize, sum: &[u64]) -> Vec<u8> {
        let (step, mut symbols, mut key) = (MODULUS >> self.bits, Vec::with_capacity(self.own), Vec::new());
        for n in 0..self.own {
            symbols.push((sum[self.own * place + n] + step / 2) % MODULUS / step);
        }
        wire::write(&mut key, &symbols, 1 << self.bits);
        key.truncate(UNLOCK_KEY);
        key
    }
}

/// What the matrices of one attempt depend on.
pub struct Context {
    /// The identifier of the batch.
    pub batch: Digest,
    /// The number of the attempt.
    pub attempt: usize,
    /// The commitment hash.
    pub c_tilde: [u8; 48],
    /// The value v' that the coordinator returned.
    pub v: u64,
}

/// The coefficients of B_k plus 384, below 769, for this many rows of four columns. For k < 4 they depend on
/// digit 3 - k of v', so that the coordinator cannot choose the factor on g_k after it has seen the matrix.
fn matrix(context: &Context, k: usize, rows: usize) -> Zeroizing<Vec<u64>> {
    let digit = if k < 4 { Some((context.v / POWERS[3 - k] % P) as usize) } else { None };
    hash::lock_matrix(&context.batch, context.attempt, &context.c_tilde, k, digit, rows * COLUMNS * ROW)
}

/// The five matrices side by side, row by row, on [-384, 384]. A row of polynomials gives 256 coordinates.
pub fn matrices(context: &Context, rows: usize) -> Vec<Vec<Vec<i64>>> {
    let mut all = vec![Vec::new(); rows];
    for k in 0..LOCK_KEYS {
        let values = matrix(context, k, rows);
        for row in 0..rows {
            for column in 0..COLUMNS {
                let mut polynomial = Vec::with_capacity(ROW);
                for j in 0..ROW {
                    polynomial.push(values[(row * COLUMNS + column) * ROW + j] as i64 - (P / 2) as i64);
                }
                all[row].push(polynomial);
            }
        }
    }
    all
}

/// From an encryption of v/p^4 to one of (v - v')/p^4.
pub fn difference(ring: &Ring, statistic: &Ciphertext, v: u64) -> Ciphertext {
    let (c0, c1) = (Zeroizing::new(statistic.c0.to_vec()), Zeroizing::new(statistic.c1.to_vec()));
    let mut delta = Ciphertext { c0, c1 };
    ring.add_constant(&mut delta, (P4 - v % P4) % P4, P4);
    delta
}

/// The factor on each column: p^k for k < 4, and 1 for k = 4.
pub fn scales() -> [u64; LOCK_KEYS * COLUMNS] {
    let mut scales = [0; LOCK_KEYS * COLUMNS];
    for column in 0..LOCK_KEYS * COLUMNS {
        scales[column] = POWERS[column / COLUMNS % 4];
    }
    scales
}

/// A party's share of Lambda, from the five encryptions of g_k delta/p^4 and g_4 (1 - b')/p. It reads each phase at
/// the coefficients of a lock key alone, since the others hold unrelated secret values.
pub fn share(
    ring: &Ring,
    key: &Weighted,
    products: &[Ciphertext; LOCK_KEYS],
    context: &Context,
    count: usize,
) -> Fractions {
    let mut phases: Vec<Words> = Vec::with_capacity(LOCK_KEYS);
    for k in 0..LOCK_KEYS {
        phases.push(ring.lock_coefficients(&key.phase(ring, &products[k])));
    }
    let multipliers = ring.multipliers(&matrices(context, (count + ROW - 1) / ROW), &scales());
    let mut lambda = ring.multiply_columns(&multipliers, &phases);
    lambda.truncate(count);
    lambda
}
