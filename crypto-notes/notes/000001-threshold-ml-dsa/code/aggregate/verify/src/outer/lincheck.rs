//! The linear check under the Keccak layers (outer proof, section 7.1).

use crate::Check;
use crate::Error;
use crate::Layout;
use crate::check;
use crate::outer::keccak_layers::Carried;
use crate::outer::keccak_layers::Form;
use crate::outer::keccak_layers::FrontTx;
use crate::outer::keccak_layers::Sizes;
use crate::outer::keccak_layers::Src;
use crate::outer::keccak_layers::bank_sum;
use crate::outer::keccak_layers::eq_array;
use crate::outer::keccak_layers::eq_factors;
use crate::outer::keccak_layers::kind_cls;
use crate::outer::keccak_layers::kind_j;
use crate::outer::keccak_layers::lam_dot;
use crate::outer::keccak_layers::lam_table;
use crate::outer::keccak_layers::layers;
use crate::outer::keccak_layers::round_chal;
use crate::outer::keccak_layers::theta_terms;
use crate::subfield::Fe;
use alloc::vec::Vec;

/// What the layers and the linear check give.
pub struct Front<F> {
    /// The point rp, in physical order.
    pub rho: Vec<F>,
    /// The claims s_z on bit z of the witness.
    pub slices: Vec<F>,
}

/// The input column of lane l in a row of this kind.
fn lane_col(kind: u8, l: usize) -> Option<usize> {
    match kind {
        0 => {
            if l < 16 {
                Some(l)
            } else if l == 23 {
                Some(22)
            } else {
                None
            }
        }
        1 => {
            if l < 16 {
                Some(l)
            } else if l >= 17 {
                Some(l - 1)
            } else {
                None
            }
        }
        4 | 5 => Some(24 + l),
        _ => None,
    }
}
/// The sums over z of lz_(z + d) t_z, in six steps.
fn corr<F: Fe>(rz: &[F; 6], t: &[F]) -> [F; 64] {
    let mut u = [F::ZERO; 64];
    for e in 0..64 {
        u[e] = t[e]
    }
    for k in 0..6 {
        let s = 1usize << k;
        let mut next = [F::ZERO; 64];
        for e in 0..64 {
            next[e] = u[e] + rz[k] * (u[e] + u[(e + s) % 64])
        }
        u = next;
    }
    let mut r = [F::ZERO; 64];
    for d in 0..64 {
        r[d] = u[(64 - d) % 64]
    }
    r
}
fn class_banks(sz: &Sizes, cls: usize) -> core::ops::Range<usize> {
    sz.class_banks(cls)
}

/// The carried constants of each kind.
fn constants<F: Fe>(rz: &[F; 6], carried: &[Carried<F>]) -> [F; 8] {
    let lam = lam_table(rz);
    let mut ck = [F::ZERO; 8];
    for n in 0..carried.len() {
        let c = carried[n];
        if let Src::Const(w) = c.src {
            ck[c.kind as usize] += c.cc * lam_dot(&lam, w)
        }
    }
    ck
}
/// eq(rho_j, j).
fn jf<F: Fe>(rho_j: F, j: usize) -> F {
    if j == 1 { rho_j } else { F::ONE + rho_j }
}
/// Adds the constants to the claim, each over the banks of its kind.
fn add_constants<F: Fe>(sz: &Sizes, rho_j: F, rho_b: &[F], ck: &[F; 8], mut claim: F) -> F {
    let factors = eq_factors(rho_b);
    for k in 0..8u8 {
        if ck[k as usize] != F::ZERO {
            let f = bank_sum(class_banks(sz, kind_cls(k)), &factors);
            claim += jf(rho_j, kind_j(k)) * f * ck[k as usize];
        }
    }
    claim
}
fn column_round<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F) -> Result<F, Error> {
    let (c0, c2) = (tx.read()?, tx.read()?);
    let x = round_chal(tx, 2)?;
    *claim = c0 + x * (*claim + c2 + x * c2);
    Ok(x)
}
fn column_rounds<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F, n: usize) -> Result<Vec<F>, Error> {
    let mut r = Vec::with_capacity(n);
    for _ in 0..n {
        r.push(column_round(tx, claim)?)
    }
    Ok(r)
}
fn read_slices<F: Fe>(tx: &mut impl FrontTx<F>) -> Result<Vec<F>, Error> {
    let s = tx.read_list(64)?;
    check(s.len() == 64, Check::Length)?;
    Ok(s)
}
/// qb of each kind.
fn kind_weights<F: Fe>(sz: &Sizes, rho_j: F, rho_b: &[F], rb: &[F]) -> [F; 8] {
    let n = rho_b.len().min(rb.len());
    let mut factors = Vec::with_capacity(n);
    for i in 0..n {
        let (a, b) = (rho_b[i], rb[i]);
        factors.push([(F::ONE + a) * (F::ONE + b), a * b])
    }
    let mut bcls = [F::ZERO; 4];
    for cls in 0..4 {
        bcls[cls] = bank_sum(class_banks(sz, cls), &factors)
    }
    let mut qb = [F::ZERO; 8];
    for k in 0..8u8 {
        qb[k as usize] = jf(rho_j, kind_j(k)) * bcls[kind_cls(k)]
    }
    qb
}
/// The sum of V_l Wt_l.
fn lane_sum<F: Fe>(kinds: &[u8], qb: &[F; 8], ec: &[F; 64], own: &[F; 25], column: &[F; 5]) -> F {
    let mut lhs = F::ZERO;
    for l in 0..25 {
        let mut vl = F::ZERO;
        for n in 0..kinds.len() {
            if let Some(c) = lane_col(kinds[n], l) {
                vl += qb[kinds[n] as usize] * ec[c]
            }
        }
        if vl != F::ZERO {
            lhs += vl * (own[l] + column[l % 5])
        }
    }
    lhs
}
/// The sum over the carried columns.
fn carried_sum<F: Fe>(carried: &[Carried<F>], qb: &[F; 8], ec: &[F; 64]) -> F {
    let mut carr = F::ZERO;
    for n in 0..carried.len() {
        let c = carried[n];
        if let Src::Col(col) = c.src
            && (col as usize) < 64
        {
            carr += qb[c.kind as usize] * c.cc * ec[col as usize]
        }
    }
    carr
}

/// The linear check.
pub fn bottom<F: Fe>(tx: &mut impl FrontTx<F>, lay: &Layout, form: Form<F>) -> Result<Front<F>, Error> {
    let sz = Sizes::of(lay)?;
    let (lu, lf) = (sz.lu, sz.lf);
    let Form { gam, rz, rho, carried, claim }: Form<F> = form;
    let (rho_u, rho_j, rho_b) = (&rho[..lu], rho[lu], &rho[lu + 1..]);
    let ck = constants(&rz, &carried);
    let mut claim = add_constants(&sz, rho_j, rho_b, &ck, claim);
    let r = column_rounds(tx, &mut claim, 6 + lf)?;
    let (rc_, rb) = (&r[..6], &r[6..]);
    let s = read_slices(tx)?;
    let ec: [F; 64] = eq_array(rc_);
    let qb = kind_weights(&sz, rho_j, rho_b, rb);
    let rr = corr(&rz, &s);
    let (own, column) = theta_terms(&gam, &rr);
    let mut lhs = lane_sum(&[0, 1, 4, 5], &qb, &ec, &own, &column);
    lhs += rr[0] * carried_sum(&carried, &qb, &ec);
    check(lhs == claim, Check::Lincheck)?;
    let mut pt = Vec::with_capacity(lu + 6 + sz.lb);
    pt.extend_from_slice(rho_u);
    pt.extend_from_slice(rc_);
    pt.extend_from_slice(rb);
    pt.resize(lu + 6 + sz.lb, F::ZERO);
    Ok(Front { rho: pt, slices: s })
}

/// Step 3 of the verifier.
pub fn front<F: Fe>(tx: &mut impl FrontTx<F>, lay: &Layout) -> Result<Front<F>, Error> {
    let form = layers(tx, lay)?;
    bottom(tx, lay, form)
}
