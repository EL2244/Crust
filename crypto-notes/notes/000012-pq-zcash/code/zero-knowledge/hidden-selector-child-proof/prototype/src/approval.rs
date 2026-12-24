//! The approval circuit: sixteen signature checks for the two sides of a cell.
use crate::cell::*;
use base::*;
use prover::circuit::*;

pub const D_APPROVAL: u64 = 51;
/// Indices of the approval circuit and the wrap in the small registry.
pub const APPROVAL: usize = 1;
pub const WRAP: usize = 2;
pub const CHECKS: usize = 16;
/// Blocks kept for the part of the circuit that is not repeated.
pub const TOP: usize = 80;

#[derive(Clone, Default)]
pub struct Side {
    pub e: u64,
    pub msg: Dg,
    pub policy: Policy,
}
#[derive(Clone, Default)]
pub struct Approvals {
    pub side: [Side; 2],
    /// (side, check)
    pub rows: Vec<(u64, Row)>,
}
impl Approvals {
    pub fn words(&self) -> Vec<u64> {
        let f = |s: &Side| if s.e == 1 { [s.msg, s.policy.hash()].concat() } else { vec![0; 8] };
        hint("ap.words", &[f(&self.side[0]), f(&self.side[1]), vec![self.side[0].e + 2 * self.side[1].e]].concat())
    }
    pub fn statement(&self) -> Dg {
        chain(D_APPROVAL, &self.words())
    }
}

pub fn circuit(c: &mut Cx, s: Schemes, w: &Approvals) {
    if c.mode != Mode::Native {
        c.parallel(TOP, CHECKS);
    }
    let mut x: Vec<Kv> = w.words()[..16].iter().map(|v| c.word(*v)).collect();
    let e = [0, 1].map(|j| bit(c, "ap.e", hint("ap.e", &[w.side[0].e, w.side[1].e])[j]));
    x.push(e[0].xor(&e[1].scale(2)));
    let a = chain_in(c, D_APPROVAL, &x);
    let mut open = vec![];
    for j in 0..2 {
        let (pw, pol) = hk_in(c, "pol", &[A::N(&hint("ap.open", &w.side[j].policy.words()))]);
        chk(c, "ap.pol", |c| eq_if(c, &e[j], &pol, &x[8 * j + 4..8 * j + 8]));
        open.push(pw);
    }
    // per side: message, key root and scheme word
    let want = |j: usize| [&x[8 * j..8 * j + 4], &open[j][3..], &open[j][..1]].concat();
    let (mut count, mut last) = ([Kv::default(), Kv::default()], Kv::default());
    for k in 0..CHECKS {
        let (sd, r) = w.rows.get(k).cloned().unwrap_or_default();
        let g = c.copy(k, |c| signature(c, s, &r));
        let (act, side) = (bit(c, "ap.act", r.act), bit(c, "ap.side", sd));
        let (t, word) = (sel(c, &side, &want(0), &want(1)), alg_word(c, s, &g.scheme));
        chk(c, "ap.msg", |c| eq_if(c, &act, &g.msg, &t[..4]));
        chk(c, "ap.leaf", |c| eq_if(c, &act, &g.root, &t[4..8]));
        zero_if(c, "ap.tie", &act, &word.xor(&t[8]));
        let number = g.idx.xor(&side.scale(16));
        let l = lt(c, &number, &last);
        zero_if(c, "ap.order", &act, &l);
        let next = addc(c, &number, 1);
        last = c.selk(&act, &last, &next);
        let on1 = c.mulk(&act, &side);
        count = [add(c, &count[0], &act.xor(&on1)), add(c, &count[1], &on1)];
    }
    for j in 0..2 {
        let t = c.mulk(&e[j], &open[j][2]);
        chk(c, "ap.count", |c| c.eqk(&t, &count[j]));
    }
    (0..7).for_each(|i| c.public(1 + i, a.get(i).unwrap_or(&Kv::default())));
}
