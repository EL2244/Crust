//! Calls on public elements of the small ring, on the fastest kernel that the processor offers. Shares of the
//! opening key go through [super::Ring] instead. The steps that meet a share on these tables, [crate::nonce]
//! and, under the feature flat, unlock::UnlockReader, build them on the portable kernel.
use super::{Ciphertext, DEGREE, LIMBS, Limb, ROW, gather, odd_log, reduce, scatter, zeros};
use crate::bgv::{LEVELS, PRIMES};
use crate::kernel::{Kernel, Tables, entry, exponent};
use std::array::from_fn;

/// The six primes of Q, and then two special primes.
pub(crate) fn primes() -> Vec<u64> {
    let mut out = PRIMES[..LIMBS].to_vec();
    out.extend_from_slice(&PRIMES[LEVELS..LEVELS + 2]);
    out
}

/// The tables of one prime. The transforms of the small ring and of one row start from their own roots of
/// unity, so each has its own order of slots, and a permutation leads to the common order of the main ring.
pub(crate) struct PublicLimb {
    pub whole: Kernel,
    rows: Vec<usize>,
    order: [u8; ROW],
    pub row: Kernel,
    pub row_order: [u8; ROW],
}

impl PublicLimb {
    /// The tables of one prime, on the portable kernel or on the fastest one.
    fn new(p: u64, portable: bool) -> Self {
        let (tables, mut row_order) = (Limb::new(p), [0; ROW]);
        let k = odd_log(Tables::new(&[], p).psi, Tables::new(&[5, 7, 11], p).psi, p);
        for j in 0..ROW {
            row_order[j] = entry(exponent(j) * k) as u8;
        }
        let (whole, row) = (Kernel::pick(portable, &[7, 11], p), Kernel::pick(portable, &[], p));
        Self { whole, rows: tables.rows, order: tables.order, row, row_order }
    }

    /// Slots from the common order to that of the small ring's transform.
    pub fn to_own_order(&self, slots: &[u32], out: &mut [u32]) {
        for r in 0..DEGREE / ROW {
            let at = self.rows[r] * ROW;
            scatter(&mut out[at..at + ROW], &slots[r * ROW..(r + 1) * ROW], &self.order);
        }
    }

    /// The way back.
    pub fn to_common_order(&self, own: &[u32], out: &mut [u32]) {
        for r in 0..DEGREE / ROW {
            let at = self.rows[r] * ROW;
            gather(&mut out[r * ROW..(r + 1) * ROW], &own[at..at + ROW], &self.order);
        }
    }
}

/// The tables of all eight primes.
pub(crate) struct PublicRing(pub Vec<PublicLimb>);

impl PublicRing {
    /// The tables on the fastest kernel.
    pub fn new() -> Self {
        Self::on(false)
    }

    /// The tables on the portable kernel, which serves every build and processor, or on the fastest one.
    pub fn on(portable: bool) -> Self {
        let (primes, mut limbs) = (primes(), Vec::new());
        for i in 0..primes.len() {
            limbs.push(PublicLimb::new(primes[i], portable));
        }
        Self(limbs)
    }

    /// The values of v(X) at the slots of one row, for each prime of Q. All rows of both rings have these
    /// values.
    pub fn on_row(&self, v: &[i64; ROW]) -> Vec<u32> {
        let mut out = vec![0; LIMBS * ROW];
        for (values, limb) in out.chunks_mut(ROW).zip(&self.0) {
            let mut own = [0; ROW];
            reduce(&mut own, v, limb.row.p());
            limb.row.ntt(&mut own);
            gather(values, &own, &limb.row_order);
            limb.row.smul(values, limb.row.r());
        }
        out
    }

    /// The sum of v(X^-1) times ct over the terms. It adds no noise of its own.
    pub fn conjugate_dot(&self, terms: Vec<([i64; ROW], &Ciphertext)>) -> Ciphertext {
        let conjugate = |v: [i64; ROW]| from_fn(|k| if k == 0 { v[0] } else { -v[ROW - k] });
        let terms = terms.into_iter().filter(|(v, _)| *v != [0; ROW]);
        let (values, cts): (Vec<_>, Vec<_>) = terms.map(|(v, ct)| (self.on_row(&conjugate(v)), ct)).unzip();
        let (mut c0, mut c1) = (zeros(LIMBS * DEGREE), zeros(LIMBS * DEGREE));
        for (r, (o0, o1)) in c0.chunks_mut(ROW).zip(c1.chunks_mut(ROW)).enumerate() {
            let limb = r * ROW / DEGREE;
            let d: Vec<&[u32]> = values.iter().map(|v| &v[limb * ROW..][..ROW]).collect();
            let (k0, k1): (Vec<_>, Vec<_>) =
                cts.iter().map(|ct| (&ct.c0[r * ROW..], &ct.c1[r * ROW..])).unzip();
            self.0[limb].row.dot2(o0, o1, &d, &k0, &k1);
        }
        Ciphertext { c0, c1 }
    }
}
