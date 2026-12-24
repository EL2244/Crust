//! The verifier of the outer proof (shared tools, section 7). Its challenges lie in E2.
mod keccak;
mod opening;

use crate::Refusal;
use crate::code::lift;
use crate::constants::System;
use crate::field::{E2, E4, Field, emb, eq, eq_at, eq_table, lam};
use crate::oracle::outer_key;
use crate::outer_hash::{Rounds, ceil_log2, nonce_width};
use crate::tables::{TermList, Tied};

/// One plain round of degree 2, which the linear check and the end of the opening share.
fn plain(t: &mut Rounds, claim: &mut E2) -> Result<E2, Refusal> {
    let c = t.reads(2)?;
    t.pow(2)?;
    let r = t.chal();
    *claim = c[0] + r * (*claim + c[1] + r * c[1]);
    Ok(r)
}

/// frob on each coordinate.
fn frob(p: &mut [E2]) {
    for i in 0..p.len() {
        p[i] *= p[i];
    }
}

/// NB: the sum of the widths of the nonces that a run of OuterVerify takes.
pub fn nonce_bits(sys: &System) -> usize {
    let pow = |deg: usize| nonce_width(ceil_log2(deg as u64) + 14);
    let lf = keccak::lf(sys);
    let fv = 7 + lf;
    // Keccak: the top layer, five lower layers and the linear check.
    let mut nb = pow(13 + fv) + pow(5) + 5 * (9 * pow(3) + fv * pow(2) + pow(5)) + (6 + lf) * pow(2);
    for k in 0..9 + fv {
        nb += pow(keccak::top_degree(k, lf));
    }
    // Steps 4 to 6.
    nb += pow(sys.m + 7) + (sys.m - 5) * pow(3) + 5 * pow(4) + nonce_width(sys.gm);
    // The opening: folds, merges and queries of each level, then the last rounds.
    let mut n = sys.mu;
    for level in &sys.levels {
        nb += level.k * pow(4) + (level.k - 1) * pow(1) + nonce_width(level.gq);
        n -= level.k;
    }
    nb + n * pow(2)
}

/// T_bits of step 4, the ring switch: it packs the claims on bits 0 to 63 into one claim on words.
fn ring_switch(delta: &[E2], mut s: Vec<E2>) -> E2 {
    let weight = eq_table(delta);
    let mut total = E2::ZERO;
    for i in 0..64 {
        let mut word = E2::ZERO;
        for z in 0..64 {
            word += lift::<E2>(1 << z) * s[z];
        }
        total += weight[i] * word;
        frob(&mut s);
    }
    total
}

/// Step 5: the products of rows become three values va, vb, vc of the matrices at the row point rx.
fn rows(t: &mut Rounds, tau: &[E2], rho: E2) -> Result<(Vec<E2>, [E4; 3]), Refusal> {
    let mut claim = E2::ZERO;
    let mut rx = vec![E2::ZERO; tau.len()];
    for k in (5..tau.len()).rev() {
        let m = t.reads(2)?;
        t.pow(3)?;
        let r = t.chal();
        claim += r * (r + E2::ONE) * m[1] + (r + tau[k]) * m[0];
        rx[k] = r;
    }
    for k in (0..5).rev() {
        let c = t.reads(3)?;
        t.pow(4)?;
        let r = t.chal();
        claim = c[0] + r * (claim + c[1] + c[2]) + r * r * (c[1] + r * c[2]);
        rx[k] = r;
    }
    let v = [t.read4()?, t.read4()?, t.read4()?];
    // Rows with xg = 0 count one by one, and rows with xg = 1 as sums of 16.
    let wl = (E2::ONE + tau[4]) * (E2::ONE + rx[4]) * eq(&tau[..4], &rx[..4]) + tau[4] * rx[4];
    if wl * lam(rho, v[0] * v[1] + v[2]) != claim {
        return Err(Refusal::Proof("rows"));
    }
    Ok((rx, v))
}

/// The weight w0 of step 7: what steps 3 to 6 drew.
struct W0<'a> {
    sys: &'a System,
    terms: &'a TermList,
    delta: Vec<E2>,
    rp: Vec<E2>,
    rx: Vec<E2>,
    rs: Vec<E2>,
    rh: E2,
    ts: Vec<E2>,
    m1: E2,
    m2: E2,
}

impl W0<'_> {
    /// w0(p) at the physical point p: the bits, the matrices and the statement.
    fn at(&self, p: &[E2]) -> E2 {
        let sys = self.sys;
        let weight = eq_table(&self.delta);
        let (mut rp, mut bits) = (self.rp.clone(), E2::ZERO);
        for i in 0..64 {
            bits += weight[i] * eq(&rp, p);
            frob(&mut rp);
        }
        // y = logical(p), and P = y || 0 || rx || 0 || rs || 0 on the stack of tables.
        let y = [&p[6..12], &p[..6], &p[12..]].concat();
        let mut stack = vec![E4::ZERO; self.terms.nv()];
        for i in 0..sys.mu {
            stack[i] = emb(y[i]);
        }
        for i in 0..sys.m {
            stack[sys.big_mu + i] = emb(self.rx[i]);
        }
        for i in 0..2 {
            stack[sys.big_mu + sys.big_mr + i] = emb(self.rs[i]);
        }
        let place = ((1 << sys.mu) - sys.cut - (1 << sys.sl)) >> sys.sl;
        bits + self.m1 * lam(self.rh, self.terms.tab(&stack))
            + self.m2 * eq(&self.ts, &y[..sys.sl]) * eq_at(&y[sys.sl..], place)
    }
}

/// OuterVerify(system, id, stmt, proof), with the term list that is tied to the system.
pub fn outer_verify(
    sys: &System,
    tied: &Tied,
    id: &[u8; 64],
    stmt: &[u64],
    proof: &[u64],
) -> Result<(), Refusal> {
    // Word 0 of a statement is 1; neither the key nor the transcript holds it.
    let formed = !stmt.is_empty() && stmt[0] == 1 && stmt.len() <= 1 << sys.sl;
    if !tied.serves.contains(&sys.byte) || !formed {
        return Err(Refusal::Unsupported);
    }
    let terms = &tied.terms;
    // Step 1.
    // Every outer call of the run is made under this one key.
    let key = outer_key(sys.byte, id, stmt);
    let mut t = Rounds::new(sys.byte, key, proof, nonce_bits(sys).div_ceil(64))?;
    t.absorb(&crate::words_of(id));
    t.absorb(&[0]);
    t.absorb(&stmt[1..]);
    let counter = t.hint(1)?;
    t.absorb(counter);
    let root = t.read_root()?;
    // Steps 2 to 5.
    let samples = opening::points_and_halves(&mut t)?;
    let (rp, s) = keccak::keccak(&mut t, sys)?;
    t.pow(sys.m as u64 + 7)?;
    let delta = t.chals(6);
    let tau = t.chals(sys.m);
    let rho = t.chal();
    let t_bits = ring_switch(&delta, s);
    let (rx, v) = rows(&mut t, &tau, rho)?;
    // Step 6: one linear claim on W. The fourth matrix has the value zero.
    t.nonce(sys.gm)?;
    let rs = t.chals(2);
    let rh = t.chal();
    let ts = t.chals(sys.sl);
    let (m1, m2) = (t.chal(), t.chal());
    let mut claim = t_bits;
    for i in 0..3 {
        claim += m1 * eq_at(&rs, i as u64) * lam(rh, v[i]);
    }
    let weight = eq_table(&ts);
    for i in 0..stmt.len() {
        claim += m2 * weight[i] * lift(stmt[i]);
    }
    // Steps 7 and 8, with the rule of section 3 on the bits of the nonce block from NB on.
    let w0 = W0 { sys, terms, delta, rp, rx, rs, rh, ts, m1, m2 };
    opening::open(&mut t, sys, &key, claim, &w0, root, samples)?;
    if !t.proof.done() {
        return Err(Refusal::Proof("words left"));
    }
    if !t.block_rest_zero() {
        return Err(Refusal::Proof("nonce block"));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
