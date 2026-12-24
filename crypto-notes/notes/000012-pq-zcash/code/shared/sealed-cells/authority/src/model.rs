//! The relations of A.3 again, on plain integers, for comparison with the circuits.
//! Each function returns the root (signer: the new tally) if the witness meets the relation.
use crate::relation::*;
use crate::signer::*;
use values::value;
use values::*;

fn flag(x: u64) -> Option<bool> {
    (x < 2).then_some(x == 1)
}
fn must(ok: bool) -> Option<()> {
    ok.then_some(())
}

pub fn p(pr: &value::Params, w: &value::Witness) -> Option<Dg> {
    let (su, x, limit) = (pr.suite, &w.fact, 1u64 << 51);
    let (first, last) = (flag(x.first)?, flag(x.last)?);
    let (g1, g2) = (cv(su, w.e[0], &w.e_mask[0]), cv(su, w.e[1], &w.e_mask[1]));
    let mut u = if first {
        must(x.lk == gates(&g1, &g2) && w.e[0] <= w.output[0].v && w.e[1] <= w.output[0].v)?;
        (1u64 << 62).wrapping_sub(x.out)
    } else {
        must(x.lk == g1 && x.out == 0)?;
        w.e[0]
    };
    must(u < 1 << 63)?;
    for j in 0..2 {
        let (s, o) = (&w.input[j], &w.output[j]);
        must(s.nf(su) == x.nf[j] && s.v < limit && s.meta.amt < limit)?;
        let val = if flag(s.meta.mode)? {
            must(s.v == 0)?;
            s.meta.amt
        } else {
            s.v.checked_sub(s.meta.amt)?
        };
        let mut y = s.leaf(su);
        for l in 0..pr.levels() {
            let (side, sib) = s.path.get(l).copied().unwrap_or((0, Z));
            y = if flag(side as u64)? { tree_node(&sib, &y) } else { tree_node(&y, &sib) };
        }
        must(val == 0 || y == x.root)?;
        must(o.v < limit && commitment_x(su, o.v, &x.nf[j], &o.rcm, &o.pk) == x.cm[j])?;
        u = u.wrapping_add(val).wrapping_sub(o.v);
        must(u < 1 << 63)?;
    }
    must(x.rk == policy_commitment(su, &w.input[0].pol, &w.input[1].pol, &w.rk_mask))?;
    must(if last { u == 1 << 62 && x.lk_next == Z } else { x.lk_next == cv(su, u, &w.next_mask) })?;
    Some(x.digest())
}

pub fn signer(p: &Params, s: &Seat, msg: &Dg, mut st: Tally) -> Option<Tally> {
    must(s.raw.is_none() && s.t < 16 && p.scheme.verify(&s.kd, &s.msg, &s.sig))?;
    let (act, new) = (flag(s.act)?, flag(s.new)?);
    if !act {
        return Some(st);
    }
    let (ak, idx) = (policy(p.suite, p.alg, s.t, &s.kr, &s.mask), s.idx % 16);
    let mut y = member_leaf(&s.kd, &s.uw);
    for l in 0..4 {
        y = kh(PN[l], &if idx >> l & 1 == 1 { [s.path[l], y] } else { [y, s.path[l]] }.concat());
    }
    must(y == s.kr && s.msg == *msg)?;
    if new {
        must(st.need == 0)?;
        st = Tally { need: s.t, last: 0, ak: [ak, st.ak[0], st.ak[1], st.ak[2]] };
    } else {
        must(ak == st.ak[0])?;
    }
    must(st.need >= 1 && st.last <= idx)?;
    Some(Tally { need: st.need - 1, last: idx + 1, ak: st.ak })
}

pub fn au0(p: &Params, w: &Start) -> Option<Dg> {
    let st = w.seats.iter().try_fold(Tally::default(), |st, s| signer(p, s, &w.msg, st))?;
    Some(if flag(w.keep)? { sn(&Z, &ok(&st, &w.msg)) } else { Z })
}

pub fn au(p: &Params, child: &Dg, w: &Step) -> Option<Dg> {
    let (r, m) = (rk_list(&w.rk), classes(&w.m));
    let (on_p, on_o) = (flag(w.on_p)?, flag(w.on_o)?);
    must(w.cov < 1 << 32 && w.state.need < 256 && w.state.last < 256)?;
    must(!(on_p || on_o) || *child == sn(&w.p, &w.o))?;
    must(if on_p { w.p == part(w.cov, &m, &r) } else { w.cov == 0 })?;
    must(if on_o { w.o == ok(&w.state, &w.msg) } else { w.state == Tally::default() })?;
    let st = signer(p, &w.seat, &w.msg, w.state)?;
    let set: Vec<usize> = (0..3).filter(|k| w.close[*k] != 0).collect();
    must(set.len() <= 1 && w.close.iter().all(|b| *b < 2))?;
    let mut mask = 0;
    for (i, b) in w.mask.iter().enumerate() {
        mask |= (flag(*b)? as u64) << i;
    }
    let mut ak = st.ak;
    for j in 1..4 {
        if flag(w.replace[j - 1])? {
            ak[j] = ak[0];
        }
    }
    match set.first() {
        Some(k) => must(st.need == 0 && w.msg == message(&w.m[*k], mask) && !ak.contains(&Z))?,
        None => must(mask == 0)?,
    }
    for i in 0..MAX_CELLS {
        let o = w.open.get(i).cloned().unwrap_or_default();
        let pick = |q: [u64; 2]| Some(ak[flag(q[0])? as usize + 2 * flag(q[1])? as usize]);
        let y = [pick(o.pick[0])?, pick(o.pick[1])?];
        must(o.raw.is_none_or(|x| x == y))?;
        let rk = w.rk.get(i).copied().unwrap_or(Z);
        must(mask >> i & 1 == 0 || rk == policy_commitment(p.suite, &y[0], &y[1], &o.mask))?;
    }
    must(mask & w.cov == 0)?;
    Some(sn(&part(w.cov | mask, &m, &r), &if flag(w.keep)? { ok(&st, &w.msg) } else { Z }))
}

pub fn join(kids: &[Dg], w: &Join) -> Option<Dg> {
    for i in 0..2 {
        must(w.cov[i] < 1 << 32 && kids[i] == sn(&part(w.cov[i], &w.m, &w.r), &w.o[i]))?;
    }
    must(w.cov[0] & w.cov[1] == 0)?;
    Some(sn(&part(w.cov[0] | w.cov[1], &w.m, &w.r), &Z))
}
