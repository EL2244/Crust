//! OuterVerify (tools 7).
use crate::keccak::{keccak, top_degrees};
use crate::system::System;
use crate::tables::TermList;
use crate::{Checked, ROWS, Refusal, STATEMENT, ensure};
use shared::Checks;
use shared::binary::{E, E2, E4, K, emb, eq, eq_at, eq_table, inner, lam, ring_switch, switched_weight};
use shared::hash::{Family, OUTER};
use shared::outer_opening::{open, points_and_halves};
use shared::transcript::{Transcript, nonce_width, pow_value};

/// NB: the sum of the widths of the nonces that the steps take.
pub fn nonce_bits(s: &System) -> usize {
    let (l, pow) = (&s.layout, |degree| nonce_width(pow_value(degree)));
    let fv = l.lu + 1 + l.lf();
    let mut nb = pow(13 + fv) + top_degrees(l).into_iter().map(pow).sum::<usize>() + pow(5);
    nb += 5 * (9 * pow(3) + fv * pow(2) + pow(5)) + (6 + l.lf()) * pow(2);
    nb += pow(l.m + 7) + (l.m - 5) * pow(3) + 5 * pow(4) + s.gm.map_or(0, nonce_width);
    let mut n = l.mu;
    for &(k, _, gq, _) in s.levels {
        nb += k * pow(4) + (k - 1) * pow(1) + nonce_width(gq);
        n -= k;
    }
    nb + n * pow(2)
}

/// The tests on the statement, st, and the words that step 1 absorbs first. Digests of trees have hw words.
pub(crate) fn start<'a>(
    hw: usize,
    s: &System,
    (id, stmt): (&[u64], &[u64]),
    proof: &'a [u64],
    checks: &'a mut Checks,
) -> Checked<Transcript<'a>> {
    ensure(stmt.first() == Some(&1) && stmt.len() <= 1 << s.layout.sl, Refusal::Proof(STATEMENT))?;
    let (family, known) = (Family { digest_words: hw, ..OUTER }, [id, &[0], &stmt[1..]].concat());
    Ok(Transcript::new(&family, s.byte.unwrap_or(0), &known, proof, checks))
}

/// The rounds of step 5. It returns rx, the claim and wl.
pub(crate) fn row_rounds<const D: usize>(
    t: &mut Transcript,
    tau: &[E<D>],
    nonces: bool,
) -> Checked<(Vec<E<D>>, E<D>, E<D>)> {
    let (mut rx, mut claim) = (vec![E::ZERO; tau.len()], E::ZERO);
    for k in (0..tau.len()).rev() {
        let c: Vec<E<D>> = t.reads(if k < 5 { 3 } else { 2 })?;
        if nonces {
            t.pow(if k < 5 { 4 } else { 3 })?;
        }
        let r = t.chal();
        claim = match k < 5 {
            true => c[0] + r * (claim + c[1] + c[2]) + r * r * (c[1] + r * c[2]),
            false => claim + r * (r + E::ONE) * c[1] + (r + tau[k]) * c[0],
        };
        rx[k] = r;
    }
    let wl = (E::ONE + tau[4]) * (E::ONE + rx[4]) * eq(&tau[..4], &rx[..4]) + tau[4] * rx[4];
    Ok((rx, claim, wl))
}

/// OuterVerify(system, id, stmt, proof), with the system's term list.
pub(crate) fn outer_verify(
    s: &System,
    terms: &TermList,
    statement: (&[u64], &[u64]),
    proof: &[u64],
    checks: &mut Checks,
) -> Checked<()> {
    let (l, nb, stmt) = (&s.layout, nonce_bits(s), statement.1);
    let mut t = start(4, s, statement, proof, checks)?;
    t.take_nonce_block(nb)?;
    t.read_k(1)?;
    let root = t.read_root()?;
    let samples = points_and_halves(&mut t)?;
    let [rp, slices] = keccak::<2>(&mut t, l, |t, degree| Ok(t.pow(degree)?))?;
    // Steps 4 and 5.
    t.pow(l.m + 7)?;
    let (delta, tau, rho) = (eq_table(&t.chals(6)), t.chals(l.m), t.chal());
    let (rx, claim, wl) = row_rounds(&mut t, &tau, true)?;
    let v: Vec<E4> = t.reads(3)?;
    t.require(wl * lam(rho, v[0] * v[1] + v[2]) == claim, ROWS)?;
    // Step 6.
    t.nonce(s.gm.unwrap_or(0), shared::Check::OpeningNonce)?;
    let (rs, rh, ts, m) = (t.chals(2), t.chal(), t.chals(l.sl), t.chals(2));
    let t_rows = inner(&eq_table(&rs), &[v[0], v[1], v[2]].map(|x| lam(rh, x)));
    let t_st: E2 = eq_table(&ts).iter().zip(stmt).map(|(e, &word)| e.scale(K(word))).sum();
    let claim = ring_switch(&delta, &slices) + m[0] * t_rows + m[1] * t_st;
    // Steps 7 and 8.
    let w0 = |p: &[E2]| {
        let y = l.logical(p);
        let point: Vec<E4> = s.fresh_point(&y, &rx, &rs, E::ZERO).into_iter().map(emb).collect();
        let place = eq(&ts, &y[..l.sl]) * eq_at(&y[l.sl..], (l.top() >> l.sl) - 1);
        switched_weight(&delta, &rp, p) + m[0] * lam(rh, terms.tab(&point)) + m[1] * place
    };
    let columns = l.top() >> (l.mu - s.levels[0].0);
    open(&mut t, s.levels, (l.mu, columns), claim, w0, root, samples)?;
    Ok(t.end(nb)?)
}
