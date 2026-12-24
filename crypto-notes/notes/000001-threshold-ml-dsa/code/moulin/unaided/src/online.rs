//! The four online rounds of one attempt, as steps from returned sums to this party's next shares.
//!
//! 1. [open_w] opens the rounded commitment w.
//! 2. [open_v] picks the offset and the challenge, and opens the masked statistic v.
//! 3. [open_check] opens the check value delta on w, v and the claim b = 1, less the mask phi.
//! 4. [respond] sends the share of z under a cover. The covers cancel if phi plus the returned value is 0, which holds
//!    if all opened values were true and the attempt passed. Otherwise they sum to a uniform vector.
//!
//! No step tests a MAC, so a false sum shows only as a signature that does not come. The coordinator runs the same
//! steps on rows of zero shares, which gives it the pick, and [assemble] forms the signature. Zero-shares and digests
//! belong to the session.
use moulin_core::dist::CELLS;
use moulin_core::field::{F3, Fp, Fq, Q};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, Matrix, PublicKey};
use moulin_core::lift::phase;
use moulin_core::params::{KeyDist, Params};
use moulin_core::pick::{OffsetTable, Pick, pick};
use moulin_core::secret::Secret;
use moulin_core::statistic;

use crate::mac::{KEYS, Opening, Rows, element};
use crate::placement::{COVER_ROWS, DIGIT_ROWS, GRAM};

/// The values that hold the rounded w, two coefficients in each.
pub const PACKED: usize = KEYS * DIGIT_ROWS;
/// The places of z that one coordinate of the cover rows' terms covers.
const POWERS: usize = COVER_ROWS - 2;

/// The weights of a_1, a_2, a_3 in Ext_j(a), the value at j of the polynomial of degree below 3 that takes these
/// values at 1, 2, 3.
pub fn extension(j: usize) -> [Fp; KEYS] {
    let j = j as i64;
    [
        Fp::from_i64((j - 2) * (j - 3) / 2),
        Fp::from_i64(-(j - 1) * (j - 3)),
        Fp::from_i64((j - 1) * (j - 2) / 2),
    ]
}

/// The MAC rows of one attempt.
pub struct AttemptRows {
    /// 256 rows of three bare masks, which hide the packed w.
    pub digits: Rows,
    /// One row that carries the slots of x and of x times the key's masks, the Gram values' masks, and E + r.
    pub test: Rows,
    /// One row that carries the 120 indicators of r's cell.
    pub cells: Rows,
    /// 429 rows of one mask. Those of rows 1 to 3 are bare and form phi, and that of row j carries Ext_j(phi).
    pub cover: Rows,
}

/// A preprocessed attempt. It has no copy, so it meets one message at most.
pub struct Attempt {
    /// The returned sums of the packed w less its masks.
    pub masked_w: Vec<Fp>,
    /// The public part of the nonce (y, y').
    pub public: Vec<Fq>,
    /// This party's share of y, which is empty at the coordinator.
    pub y: Secret<Vec<Fq>>,
    pub rows: AttemptRows,
}

/// What all attempts of a batch read: the public key with its table of offsets, the parameter set, and the public
/// difference d of the key vector and its masks, as slots of s and as Gram values.
pub struct Loaded {
    pub key: PublicKey,
    pub table: OffsetTable,
    pub params: Params,
    pub slots: Vec<Fp>,
    pub gram: Vec<Fp>,
}

/// An attempt that has sent its share of w.
pub struct SentW {
    pub w: Opening,
    pub test: Rows,
    pub cells: Rows,
    pub last: Responder,
}

/// An attempt that has sent its share of v.
pub struct SentV {
    pub w_check: Secret<Vec<Fp>>,
    pub v: Opening,
    pub cells: Rows,
    pub pick: Pick,
    pub last: Responder,
}

/// An attempt that has sent its share of delta - phi.
pub struct SentCheck {
    pub pick: Pick,
    pub last: Responder,
}

/// What the last round reads.
pub struct Responder {
    pub cover: Rows,
    pub public: Vec<Fq>,
    pub y: Secret<Vec<Fq>>,
}

impl SentV {
    /// The offset and the challenge.
    pub fn pick(&self) -> &Pick {
        &self.pick
    }
}

/// Round 1: the shares of the packed w.
pub fn open_w(attempt: Attempt) -> (SentW, Secret<Vec<Fp>>) {
    let mut constants = Vec::with_capacity(DIGIT_ROWS);
    for r in 0..DIGIT_ROWS {
        constants.push(element(&attempt.masked_w, r));
    }
    let rows = attempt.rows;
    let w = rows.digits.elements(&constants);
    let shares = w.shares();
    let last = Responder { cover: rows.cover, public: attempt.public, y: attempt.y };
    (SentW { w, test: rows.test, cells: rows.cells, last }, shares)
}

/// w to 14 bits a coefficient: bits 0 to 13 and 21 to 34 of each returned value, plus the public part of w.
pub fn rounded_w(returned: &[Fp; PACKED], a: &Matrix, public: &[Fq]) -> Vec<u16> {
    let ay = a.times(&public[..LEN_L]);
    let mut w = Vec::with_capacity(LEN_K);
    for j in 0..LEN_K {
        let digit = returned[j / 2].value() >> (21 * (j % 2));
        w.push(((digit + phase(ay[j] + public[LEN_L + j]) as u64) & 0x3fff) as u16);
    }
    w
}

/// The form of the stored Gram values: a key of FIPS 204 stores Gamma' = Gamma / g_1^2, a lopsided key Gamma.
pub fn gram_form(params: &Params) -> statistic::Gram {
    if params.key == KeyDist::Fips204 { statistic::Gram::ScaleFree } else { statistic::Gram::Scaled }
}

/// v's factor on each value that the test row carries, and its constant. moulin-core applies the Gram values' scale.
pub fn test_form(loaded: &Loaded, pick: &Pick) -> (Vec<F3>, F3) {
    let plain =
        statistic::factors_on(gram_form(&loaded.params), &loaded.params, &pick.c, &pick.cc, &loaded.slots);
    let (mut factors, mut constant) = (Vec::with_capacity(plain.len()), Fp::ZERO);
    for k in 0..plain.len() {
        if k >= statistic::GRAM && k < statistic::GRAM + GRAM {
            constant = constant + plain[k] * loaded.gram[k - statistic::GRAM];
        }
        factors.push(F3::of(plain[k]));
    }
    (factors, F3::of(constant))
}

/// Round 2: on the returned w, the pick and the share of v. None if none of the 16 best offsets gives a challenge that
/// passes the filter, and the attempt then ends.
pub fn open_v(attempt: SentW, loaded: &Loaded, mu: &[u8; 64], w: &[Fp; PACKED]) -> Option<(SentV, Fp)> {
    let rounded = rounded_w(w, loaded.key.matrix(), &attempt.last.public);
    let pick = pick(&loaded.table, loaded.params.margin, mu, &rounded)?;
    let (factors, constant) = test_form(loaded, &pick);
    let v = attempt.test.combine(factors, &[constant]);
    // The factors lie in F_P, so v is the first coordinate.
    let share = v.shares()[0];
    let w_check = Secret::new(attempt.w.check(w).0.to_vec());
    Some((SentV { w_check, v, cells: attempt.cells, pick, last: attempt.last }, share))
}

/// Round 3: on the returned v, the share of delta - phi. The accept bit b is the sum of the indicators of the cells
/// that v admits, and the cell row checks b - 1 = 0.
pub fn open_check(attempt: SentV, params: &Params, v: Fp) -> (SentCheck, Secret<[Fp; KEYS]>) {
    let admitted = statistic::admitted(params, v);
    let mut factors = Vec::with_capacity(CELLS);
    for j in 0..CELLS {
        factors.push(if admitted[j] { F3::ONE } else { F3::ZERO });
    }
    let accept = attempt.cells.combine(factors, &[-F3::ONE]);
    let delta =
        element(&attempt.w_check, 0) + attempt.v.check(&[v, Fp::ZERO, Fp::ZERO]) + accept.check_zero();
    let cover = &attempt.last.cover;
    let phi = F3([cover.mask(0, 0), cover.mask(1, 0), cover.mask(2, 0)]);
    let share = Secret::new((delta - phi).0);
    (SentCheck { pick: attempt.pick, last: attempt.last }, share)
}

/// The check shares of the claims Ext_j(phi + returned) = 0, one for each cover row j.
fn cover_terms(cover: Rows, returned: &[Fp; KEYS]) -> Secret<Vec<F3>> {
    let mut constants = Vec::with_capacity(COVER_ROWS);
    for r in 0..COVER_ROWS {
        let weights = extension(r + 1);
        constants
            .push(F3::of(weights[0] * returned[0] + weights[1] * returned[1] + weights[2] * returned[2]));
    }
    cover.elements(&constants).check_each()
}

/// Adds j^g times a term of row j to place g of a run, for g from 0 on.
fn add_powers(run: &mut [Fp], j: Fp, term: Fp) {
    let mut term = term;
    for g in 0..run.len() {
        run[g] = run[g] + term;
        term = term * j;
    }
}

/// Adds the cover: place 427 l + g gains the sum over the rows j of j^g times coordinate l of row j's term. If
/// phi + returned is not 0, its extension vanishes at two rows at most, and any 427 rows give an invertible
/// Vandermonde matrix on uniform row keys.
fn add_cover(z: &mut [Fp], terms: &[F3]) {
    for l in 0..KEYS {
        let end = if l + 1 < KEYS { POWERS * (l + 1) } else { LEN_L };
        for r in 0..COVER_ROWS {
            add_powers(&mut z[POWERS * l..end], Fp::reduce(r as u64 + 1), terms[r].0[l]);
        }
    }
}

/// Round 4: the share z_i = y_i + c s_i mod q, read in [0, q), plus the cover mod P. The key share is the party's
/// additive share of s1 mod q.
pub fn respond(attempt: SentCheck, returned: &[Fp; KEYS], key_share: &[Fq; LEN_L]) -> Secret<Vec<Fp>> {
    let shift = Secret::new(Challenge::of(&attempt.pick.c).times(key_share));
    let mut z = Secret::new(Vec::with_capacity(LEN_L));
    for i in 0..LEN_L {
        z.push(Fp::reduce((attempt.last.y[i] + shift[i]).value() as u64));
    }
    add_cover(&mut z, &cover_terms(attempt.last.cover, returned));
    z
}

/// The coordinator's last step: each sum, read in [0, P), plus the offset and the public part of y is z mod q. It gives
/// the signature if the stock verifier's rule accepts it.
pub fn assemble(attempt: &SentCheck, key: &PublicKey, mu: &[u8; 64], sums: &[Fp; LEN_L]) -> Option<Vec<u8>> {
    let offset = attempt.pick.offset();
    let (mut z, mut w1) = (Vec::with_capacity(LEN_L), Vec::with_capacity(LEN_K));
    for i in 0..LEN_L {
        let value = (Fq::reduce(sums[i].value()) + Fq::from_i64(offset[i]) + attempt.last.public[i]).value();
        z.push(if value > Q / 2 { value as i64 - Q as i64 } else { value as i64 });
    }
    for i in 0..LEN_K {
        w1.push(attempt.pick.w1[i] as i64);
    }
    key.signature(mu, &attempt.pick.ctilde, &z, &w1)
}

#[cfg(test)]
mod tests;
