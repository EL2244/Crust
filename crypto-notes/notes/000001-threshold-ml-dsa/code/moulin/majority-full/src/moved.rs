//! Conversion of the key share of s1 from modulus P to modulus q in key generation (Algorithm 4, steps 7 to
//! 9, of specs/moulin-majority.md). Integers drawn from Chain(13) hide s1 in one padded sum modulo P. Dealt values
//! modulo q hide those integers in a second padded sum. The Tie test (`Test::SharesModQ`) binds both sums to
//! s1. The file also derives rho and the Tie weights from the late seed.
use crate::field::{Fp, Fq, P, Scalar};
use crate::hash::{Digest, g};
use crate::link::Link;
use crate::prep::Running;
use crate::quorum::Side;
use crate::secret::Secret;
use crate::wire::{Field, Route, Vector, read_values, write_values};
use crate::{End, Test, check};

/// The number of coefficients of s1.
pub const BASE: usize = 1_280;
/// The number of rows of the Tie test. Each row has a blind modulo P, a blind modulo q and one drawn integer
/// of wb.
pub const CHECKS: usize = 21;
pub const OMEGA: usize = 12;
/// The number of integers that a party draws for the conversion: those of wm, then those of wb.
pub const WIDE: usize = BASE + CHECKS;

/// The Tie weights, the matrix V, with one row of 1,280 entries for each row of the test.
pub type Weights = Vec<[i16; BASE]>;

/// Reduces a drawn integer modulo the field without a branch or a division on it. Adding a multiple of the
/// modulus near 2^62 makes the value positive before reduction.
pub fn of_wide<F: Scalar>(w: i128) -> F {
    let offset = (1 << 62) / F::MODULUS * F::MODULUS;
    F::reduce(offset.wrapping_add(w as u64))
}

/// Adds the pad of their field to these values and encodes them. The pairwise keys of S give the pad on rid.
fn padded<F: Scalar>(link: &Link, mut values: Secret<Vec<F>>) -> Secret<Vec<u8>> {
    link.pad(&mut values);
    Secret::new(write_values(&values))
}

/// The entry of a party of S in the padded sums: its values modulo P, then its values modulo q.
pub fn entry(link: &Link, x: Secret<Vec<Fp>>, y: Secret<Vec<Fq>>) -> Secret<Vec<u8>> {
    let mut entry = padded(link, x);
    entry.extend_from_slice(&padded(link, y));
    entry
}

/// The layout of the conversion round: one sum over S in each field, which all parties read.
pub fn summed(counts: [usize; 2]) -> Vec<Field> {
    let form = [Vector::values(counts[0]), Vector::values_q(counts[1])];
    vec![Field::new(Route::Summed, form).between(Side::Old, Side::All)]
}

/// The conversion round: one round of sums over S in both fields, which all parties read. Resharing uses this
/// round too.
pub async fn sums<R: Running>(
    role: &mut R,
    counts: [usize; 2],
    entry: Vec<u8>,
) -> Result<(Vec<Fp>, Vec<Fq>), End> {
    let received = role.carry(summed(counts), vec![entry]).await?;
    let (common, n) = (received.common(0), Vector::values(counts[0]).len());
    Ok((read_values(&common[..n]), read_values(&common[n..])))
}

/// The party's conversion entry: L (s1, b̂) less the drawn integers modulo P, and the drawn integers less L
/// (ŝ_q, b̂_q) modulo q. The call consumes the drawn integers, so that they are erased before the message
/// leaves.
pub fn hidden(link: &Link, s1: &[Fp], mb: &[Fp], mq: &[Fq], wide: Secret<Vec<i128>>) -> Vec<u8> {
    assert!(
        s1.len() + mb.len() == WIDE && mq.len() == WIDE && wide.len() == WIDE,
        "the conversion takes wm and wb"
    );
    clearing!(core::mem::take(&mut *twice!(hidden_entry(link, s1, mb, mq, &wide))))
}

/// One computation of the conversion entry. `hidden` runs it twice.
fn hidden_entry(link: &Link, s1: &[Fp], mb: &[Fp], mq: &[Fq], wide: &[i128]) -> Secret<Vec<u8>> {
    let p: Fp = link.quorum.weight(Side::Dealers, link.place);
    let q: Fq = link.quorum.weight(Side::Dealers, link.place);
    let (mut x, mut y) = (Secret::new(Vec::with_capacity(WIDE)), Secret::new(Vec::with_capacity(WIDE)));
    for i in 0..s1.len() {
        x.push(p * s1[i] - of_wide(wide[i]));
    }
    for i in s1.len()..WIDE {
        x.push(p * mb[i - s1.len()] - of_wide(wide[i]));
    }
    for i in 0..WIDE {
        y.push(of_wide::<Fq>(wide[i]) - q * mq[i]);
    }
    entry(link, x, y)
}

/// What the conversion sums give: d, centred modulo P and read modulo q, then d', and the sums modulo q.
pub struct Moved {
    dq: Vec<Fq>,
    db: Vec<Fp>,
    dw: Vec<Fq>,
}

/// Centres a public value modulo P and reads it modulo q.
fn narrow(x: Fp) -> Fq {
    Fq::from_i64(x.centred())
}

impl Moved {
    pub fn new((sums, dw): (Vec<Fp>, Vec<Fq>)) -> Self {
        let mut dq = vec![Fq::ZERO; BASE];
        for i in 0..BASE {
            dq[i] = narrow(sums[i]);
        }
        Self { dq, db: sums[BASE..].to_vec(), dw }
    }

    /// The Tie test: for each row l, the opened Y_l less d'_l, centred, less V_l · d must equal yq_l + V_l ·
    /// d_q + d'_q,l modulo q.
    pub fn test(&self, weights: &Weights, y: &[Fp], yq: &[Fq]) -> Result<(), End> {
        let (moved, hidden) =
            (rows(weights, &self.dq, &[Fq::ZERO; CHECKS]), rows(weights, &self.dw, &self.dw[BASE..]));
        let mut holds = true;
        for l in 0..CHECKS {
            holds = holds && narrow(y[l] - self.db[l]) - moved[l] == yq[l] + hidden[l];
        }
        check(Test::SharesModQ, holds)
    }

    /// The party's share of s1 modulo q: ŝ_q + d + d_q.
    pub fn share(&self, mq: &[Fq]) -> Secret<Vec<Fq>> {
        clearing!(self.shared(mq))
    }

    fn shared(&self, mq: &[Fq]) -> Secret<Vec<Fq>> {
        let count = mq.len().min(self.dq.len()).min(self.dw.len());
        let mut share = Secret::new(Vec::with_capacity(count));
        for i in 0..count {
            share.push(mq[i] + self.dq[i] + self.dw[i]);
        }
        share
    }
}

/// The Tie weights V: row l is the first 1,280 bytes of G("tie", rid, the late seed as twelve 44-bit values,
/// l as a u16), each less 128.
pub fn weights(rid: &Digest, omega: &[Fp]) -> Weights {
    assert_eq!(omega.len(), OMEGA, "the late seed has twelve values");
    let omega = write_values(omega);
    let mut weights = Vec::with_capacity(CHECKS);
    for l in 0..CHECKS as u16 {
        let bytes = g("tie", &[rid, &omega, &l.to_le_bytes()]).bytes::<BASE>();
        let mut vector = [0i16; BASE];
        for i in 0..BASE {
            vector[i] = bytes[i] as i16 - 128;
        }
        weights.push(vector);
    }
    weights
}

/// Computes rho from the late seed: its values 0 to 9 read as a number in base P, low digit first, modulo
/// 2^256 (section 3.3 of the signing layer).
pub fn rho(omega: &[Fp]) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    let mut d = 10;
    while d > 0 {
        d -= 1;
        // bytes = bytes * P + seed value d, modulo 2^256, one byte at a time with a carry.
        let mut carry = omega[d].value() as u128;
        for i in 0..32 {
            carry += bytes[i] as u128 * P as u128;
            bytes[i] = carry as u8;
            carry >>= 8;
        }
    }
    bytes
}

/// For each row l, V_l · x plus blind l, on the first 1,280 values of x. These are the rows that the Tie test
/// compares.
pub fn rows<F: Scalar>(weights: &Weights, x: &[F], masks: &[F]) -> Secret<Vec<F>> {
    let (count, x) = (weights.len().min(masks.len()), &x[..BASE]);
    let mut rows = Secret::new(Vec::with_capacity(count));
    let mut small = Vec::with_capacity(BASE);
    for l in 0..count {
        small.truncate(0);
        for i in 0..BASE {
            small.push(F::small(weights[l][i].into()));
        }
        rows.push(F::dot(&small, x) + masks[l]);
    }
    rows
}
