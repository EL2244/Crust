//! From notes to a stamp.

use super::*;
use prime_rows::auth::{c0, Link};

/// Links that one AuthWalk of the two-child circuit unwinds.
pub const LINKS: usize = 16;

/// The witness of AuthWalk: the state that it opens and the links, from the top of the chain.
#[derive(Clone, Default)]
pub struct Walk {
    pub avk: Dg,
    pub m: Dg,
    pub top: Dg,
    /// One more than the last signer's seat.
    pub seat: u64,
    /// Whether the state comes from an earlier walk.
    pub resumed: bool,
    pub links: Vec<Link>,
}

impl Lay<'_, '_> {
    pub(super) fn funds(&mut self) {
        let (w, start, after) = (self.w, self.start, self.after_lists);
        let [l, r, x] = self.input.clone();
        let one = self.m.k(1);
        if self.row("SpendAttach", start) {
            self.m.eq(l.w(2), r.w(0));
            self.m.at_most(r.n(1), MAXV);
            let nf = nullifiers(self.m, r.w(3), l.n(0));
            self.out(SPH, &[r.n(1)], [&nf[0], l.w(1), l.w(2), r.w(2), &nf[1]]);
        }
        if self.row("SpendRoot", start) {
            let (keys, pk) = self.m.hash("pk", &[N(&w.note.ak), N(&w.note.nk)]);
            self.m.eq(&pk, l.w(3));
            let alpha = self.m.h("sp", &[N(&w.output.theta), W(l.w(2))]);
            let rk = self.m.h("rk", &[W(&alpha), W(&keys[..4])]);
            let d = action_root_in(self.m, &rk, l.w(0), l.w(4));
            let list = pack(self.m, ACT, &[&d]);
            self.out(ACTS, &[l.n(0)], [NONE, l.w(1), &list, NONE, NONE]);
        }
        if self.row("OutputAttach", start) {
            let (rcm, pk, v) = (self.m.c.digest(&w.output.rcm), self.m.c.digest(&w.output.pk), self.m.c.word(w.output.v));
            self.m.at_most(&v, MAXV);
            self.out(OUH, &[&v], [&rcm, &pk, NONE, NONE, NONE]);
        }
        if self.row("OutputRoot", start) {
            let note = [&l.0[4..12], &iw(&[l.n(0)])].concat();
            let alpha = self.m.h("ou", &[N(&w.output.theta), W(&note)]);
            let rk = self.m.h("rk", &[W(&alpha), N(&w.output.au)]);
            let [cm, pad] = ["cm", "pad"].map(|t| self.m.h(t, &[W(&note), W(&rk)]));
            self.m.nonzero(&cm);
            self.m.nonzero(&pad);
            let d = action_root_in(self.m, &rk, &cm, &pad);
            let (list, a) = (pack(self.m, ACT, &[&d]), self.m.c.digest(&w.anchor));
            let net = negate72(self.m, l.n(0));
            self.out(ACTS, &[&net[0], &net[1]], [NONE, &a, &list, NONE, NONE]);
        }
        let y = self.sums.as_ref().map_or(Dv::default(), |s| s.right.names[0].clone());
        if self.row("ActSum Gather StackAct StackStamp", start) {
            self.m.eq(l.w(1), r.w(1));
        }
        if self.row("ActSum", start) {
            let net = add72(self.m, [l.n(0), l.n(1)], [r.n(0), r.n(1)]);
            self.out(ACTS, &[&net[0], &net[1]], [NONE, l.w(1), &y, NONE, NONE]);
        }
        if self.row("FeeJoin FeeStart", after) {
            let (f, cap, lifted) = fee_in(self.m, &w.fee);
            if self.only("FeeJoin") {
                let (max, zero) = (self.m.k(MAXV), Kv::default());
                let left = add72(self.m, [l.n(0), l.n(1)], [&max, &zero]);
                let right = add(self.m.c, &lifted, &cap);
                self.m.eq(&left, &[right, zero]);
                self.adds(&f);
                self.out(BUN, &[], [NONE, l.w(1), &y, NONE, NONE]);
            }
            if self.only("FeeStart") {
                let max = self.m.k(MAXV);
                self.m.eq(&[cap, lifted], &[Kv::default(), max]);
                let (list, a) = (pack(self.m, ACT, &[&f]), self.m.c.digest(&w.anchor));
                self.out(BUN, &[], [NONE, &a, &list, NONE, NONE]);
            }
        }
        let mut at = after;
        if self.row("AuthWalk WalkJoin WalkJoinClose", after) {
            let (roots, state) = self.walk(&r);
            self.adds(&roots);
            at = self.m.pos();
            self.only("AuthWalk");
            self.out(AUTHS, &[], [NONE, NONE, &y, &state, r.w(4)]);
            self.only("WalkJoin WalkJoinClose");
            self.m.zero(&state);
        }
        if self.row("AuthJoin JoinClose", start) {
            self.m.zero(r.w(3));
        }
        if self.row("AuthJoin WalkJoin WalkJoinClose JoinClose", start) {
            let later = self.m.c.less(l.w(3), r.w(4));
            self.m.eq1(&later, &one);
            self.only("AuthJoin WalkJoin");
            self.out(BUN, &[], [NONE, l.w(1), &y, r.w(4), NONE]);
        }
        if self.row("Close WalkJoinClose JoinClose", at) {
            let alone = self.m.selector(self.p.mask("Close"));
            let list = self.m.select(&alone, &y, l.w(2));
            let word = self.m.h("wd", &[W(&list)]);
            let list = pack(self.m, WD, &[&word]);
            self.end_of_sums = self.end_of_sums.max(self.m.pos());
            self.out(STAMP, &[], [NONE, l.w(1), &list, NONE, NONE]);
        }
        if self.row("Gather Gather1 LiftGather", start) {
            self.out(STAMP, &[], [NONE, l.w(1), &y, NONE, NONE]);
        }
        if self.row("LiftGather", after) {
            self.m.eq(l.w(1), x.w(1));
            on_stretch(self.m, &one, r.w(1), &x, None, &w.member, DL);
            self.end_of_sums = self.end_of_sums.max(self.m.pos());
        }
        if self.row("IdStamp IdBun IdAct IdAuths IdRange", start) {
            self.out_as(0, l);
        }
    }

    /// Unwinds one or more links. Gives their approval roots, 0 in idle slots, and the new state.
    fn walk(&mut self, auths: &Head) -> (Vec<Kv>, Vec<Kv>) {
        let (m, w) = (&mut *self.m, &self.w.walk);
        let (q, signed) = m.hash("as", &[N(&[w.avk, w.m, w.top].concat()), N(&[w.seat]), A::Z(3)]);
        let (walked, resumed) = (m.h("aw", &[W(&q[..12])]), m.bit(w.resumed));
        let state = m.select(&resumed, &signed, &walked);
        m.eq(&state, auths.w(3));
        let done = m.unary(LINKS, w.links.len().clamp(1, LINKS) - 1);
        let (mut chain, mut roots) = (vec![q[8..12].to_vec()], vec![]);
        for i in 0..LINKS {
            let link = w.links.get(i).cloned().unwrap_or_default();
            let live = if i == 0 { m.k(1) } else { not(m.c, &done[i - 1]) };
            let kind = m.bit(link.kind == 1);
            let au = m.h("ak", &[W(&q[..4]), N(&link.beta)]);
            let word = m.hash_either(&kind, ["rk", "fcw"], &[N(&link.x), W(&au)]).1;
            let (below, above) = m.hash("c", &[N(&link.below), W(&iw(&[&kind])), W(&word)]);
            m.eq_if(&live, &above, &chain[i]);
            chain.push(below[..4].to_vec());
            let root = m.hash_either(&kind, ["au", "af"], &[W(&word), W(&q[4..8])]).1;
            roots.extend(gate(m.c, &live, &root));
        }
        let end = pick(m.c, &hot(&done), &chain[1..]);
        let first = m.constant(&c0());
        let finished = m.bit(vals(&end) == c0());
        let more = not(m.c, &finished);
        m.eq_if(&finished, &end, &first);
        m.nonzero_if(&more, &xor(&end, &first));
        let state = m.h("aw", &[W(&q[..8]), W(&end)]);
        let state = gate(m.c, &more, &state);
        self.modes.extend(done.into_iter().chain([resumed, finished]));
        (roots, state)
    }
}
