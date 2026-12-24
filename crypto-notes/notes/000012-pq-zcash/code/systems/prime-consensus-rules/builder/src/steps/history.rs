//! From banks to an unspent note, and the cursors of long Binds and ClearJoins.

use super::*;

impl Lay<'_, '_> {
    pub(super) fn history(&mut self) {
        let (w, start) = (self.w, self.start);
        let [l, r, x] = self.input.clone();
        let one = self.m.k(1);
        if self.row("ClearOpen ClearExtend", start) {
            let extend = self.m.selector(self.p.mask("ClearExtend"));
            let bank = Head(self.m.select(&extend, &l.0, &r.0));
            let word = self.m.c.digest(&w.word);
            self.m.at_most(bank.n(0), ELAST - 1);
            absent(self.m, &bank, &word, &w.cell);
            let first = self.m.h("s0", &[W(&iw(&[bank.n(0)]))]);
            let chain = self.m.select(&extend, &first, l.w(2));
            let chain = self.m.h("sq", &[W(&chain), W(&word)]);
            let next = add(self.m.c, bank.n(0), &one);
            self.only("ClearOpen");
            self.out(SEG, &[l.n(0), &next], [l.w(0), l.w(1), &chain, NONE, NONE]);
            self.only("ClearExtend");
            self.m.eq(&[l.w(1), &l.0[2..3]].concat(), &[r.w(0), &r.0[1..2]].concat());
            self.out(SEG, &[l.n(0), &next], [l.w(0), r.w(1), &chain, NONE, NONE]);
        }
        if self.row("ClearJoin JoinEnd", start) {
            self.m.eq(&[l.w(1), &l.0[2..3]].concat(), &[r.w(0), &r.0[1..2]].concat());
        }
        self.joins();
        self.binds();
        if self.row("JoinStart", start) {
            let (s0, e) = (self.m.c.digest(&w.word), self.m.c.word(w.epoch));
            let right = self.m.h("s0", &[W(&iw(&[&e]))]);
            self.out(JOINCUR, &[&e], [&s0, &s0, &right, NONE, NONE]);
        }
        if self.row("JoinEnd", start) {
            let end = add(self.m.c, x.n(0), x.n(1));
            self.m.eq(&[l.w(2), r.w(2), &r.0[1..3]].concat(), &[x.w(0), x.w(2), &[x.n(0).clone(), end]].concat());
            self.out(SEG, &[l.n(0), r.n(1)], [l.w(0), r.w(1), x.w(1), NONE, NONE]);
        }
        if self.row("NoteStart", start) {
            let n = note_start(self.m, &w.note);
            self.out(SECRET, &[&n.e0, n.v()], [&n.nid, &n.cm, &n.pk, &n.mk, NONE]);
        }
        if self.row("LiveOpen", start) {
            let (cm, list) = in_list(self.m, &w.member, TG, DL);
            self.m.eq(&cm, l.w(1));
            self.m.nonzero(&cm);
            let a = self.m.h("st", &[N(&w.anchor), W(&iw(&[l.n(0)])), W(&list)]);
            self.out(LIVE, &[l.n(0)], [NONE, &a, l.w(0), NONE, NONE]);
        }
        if self.row("OldLiveOpen", start) {
            let (cm, bank) = in_bank(self.m, &w.member);
            self.m.nonzero(&cm);
            let next = add(self.m.c, l.n(0), &one);
            self.m.eq(&[&cm[..], &bank, &l.0[4..12]].concat(), &[l.w(3), r.w(3), &r.0[4..12]].concat());
            self.m.eq(&l.0[1..4], &[r.n(0).clone(), next, r.n(0).clone()]);
            self.out(LIVE, &[l.n(1)], [NONE, l.w(1), l.w(2), NONE, NONE]);
        }
        if self.row("LiveExtend LiveCross", start) {
            self.m.eq(&[l.w(2), &l.0[1..2]].concat(), &[r.w(2), &r.0[1..2]].concat());
            self.out(LIVE, &[r.n(1)], [NONE, r.w(1), l.w(2), NONE, NONE]);
            self.only("LiveExtend");
            self.m.eq(l.w(1), r.w(0));
            self.only("LiveCross");
            let next = add(self.m.c, r.n(0), &one);
            let entry = self.m.h("ep", &[W(l.w(1)), W(&iw(&[r.n(1)]))]);
            self.m.eq(&[&entry[..], &[next]].concat(), &[r.w(1), &r.0[2..3]].concat());
        }
        if self.row("StretchStart", start) {
            let (a, e, n) = (self.m.c.digest(&w.anchor), self.m.c.word(w.epoch), self.m.c.digest(&w.word));
            self.m.at_most(&e, ELAST);
            let a1 = tick_in(self.m, &a, &e, &n);
            let name = pack(self.m, ANC, &[&a1]);
            self.out(STRETCH, &[], [&a, &a1, &name, NONE, NONE]);
        }
        if self.row("StretchJoin", start) {
            self.m.eq(l.w(1), r.w(0));
            let larger = gt(self.m.c, r.n(0), l.n(0));
            let most = self.m.select(&larger, &l.0[1..2], &r.0[1..2]);
            let dep = add(self.m.c, &most[0], &one);
            let name = self.m.h("jn", &[W(l.w(2)), W(r.w(2))]);
            self.out(STRETCH, &[&dep], [l.w(0), r.w(1), &name, NONE, NONE]);
        }
        for (name, ty) in [("LiveShift", LIVE), ("ActExtend", ACTS), ("BunExtend", BUN), ("StampExtend", STAMP)] {
            self.row(name, start);
            self.out_as(ty, Head([&l.0[..8], r.w(1), &l.0[12..]].concat()));
        }
        if self.row("LiveShift ActExtend BunExtend StampExtend", start) {
            on_stretch(self.m, &one, l.w(1), &r, None, &w.member, DL);
        }
    }

    /// ClearJoin and the move of a JoinCur: both chains grow by the same words.
    fn joins(&mut self) {
        let [l, r, _] = self.input.clone();
        if !self.row("ClearJoin JoinMove", self.start) {
            return;
        }
        let m = &mut *self.m;
        let moving = m.selector(self.p.mask("JoinMove"));
        let first = m.h("s0", &[W(&iw(&[r.n(0)]))]);
        let mut chains = vec![m.select(&moving, &[l.w(2), &first].concat(), &l.0[8..16])];
        for i in 0..self.p.moves {
            let word = self.w.words.get(i).copied().unwrap_or(Z);
            let (message, left) = m.hash("sq", &[W(&chains[i][..4]), N(&word)]);
            let right = m.h("sq", &[W(&chains[i][4..]), W(&message[4..])]);
            chains.push([left, right].concat());
        }
        let (end, u) = m.freely().pick(self.w.words.len(), &chains);
        let from = m.select(&moving, &r.0[1..2], &l.0[2..3]);
        let count = m.fresh(&num(&hot(&u)));
        let to = add(m.c, &from[0], &count);
        self.only("ClearJoin");
        self.m.eq(&[&end[4..], &[to.clone()]].concat(), &[r.w(2), &r.0[2..3]].concat());
        self.out(SEG, &[l.n(0), r.n(1)], [l.w(0), r.w(1), &end[..4], NONE, NONE]);
        self.only("JoinMove");
        self.out(JOINCUR, &[l.n(0), &to], [l.w(0), &end[..4], &end[4..], NONE, NONE]);
    }

    /// Bind and the three steps of a BindCur, which holds the root of the Secret's header.
    fn binds(&mut self) {
        let (w, start) = (self.w, self.start);
        let [l, r, _] = self.input.clone();
        if self.row("BindStart", start) {
            let es = self.m.c.word(w.epoch);
            let chain = self.m.h("s0", &[W(&iw(&[&es]))]);
            let secret = self.roots[0].clone();
            self.out(BINDCUR, &[&es], [&secret, &chain, NONE, NONE, NONE]);
        }
        if !self.row("BindMove BindEnd", start) {
            return;
        }
        let (held, root) = self.m.hash("hd", &[N(&w.header)]);
        let (held, at) = (Head(held), self.m.pos());
        self.only("BindMove");
        self.m.eq(&root, l.w(0));
        if self.only("BindEnd") {
            let end = add(self.m.c, r.n(0), r.n(1));
            self.m.eq(&[&root[..], l.w(2), &l.0[1..3]].concat(), &[r.w(0), r.w(1), &[r.n(0).clone(), end]].concat());
            self.out(CLEAR, &[l.n(0), l.n(1), held.n(0)], [l.w(0), l.w(1), held.w(0), held.w(1), NONE]);
        }
        let mut first = Dv::default();
        if self.row("Bind", start) {
            first = self.m.h("s0", &[W(&iw(&[l.n(0)]))]);
        }
        self.row("Bind BindMove", at);
        let m = &mut *self.m;
        let (moving, one) = (m.selector(self.p.mask("BindMove")), m.k(1));
        let reached = add(m.c, l.n(0), l.n(1));
        let begin = m.select(&moving, &[&first[..], &l.0[1..2], r.w(3)].concat(), &[l.w(1), &[reached], held.w(3)].concat());
        let mut states = vec![begin[..5].to_vec()];
        let live = m.freely().unary(self.p.moves, w.moves.min(self.p.moves - 1));
        for i in 0..self.p.moves - 1 {
            let nf = m.h("nf", &[W(&begin[5..]), W(&states[i][4..]), A::Z(3)]);
            let on = not(m.c, &live[i]);
            m.nonzero_if(&on, &nf);
            let chain = m.h("sq", &[W(&states[i][..4]), W(&nf)]);
            let next = add(m.c, &states[i][4], &one);
            states.push([&chain[..], &[next]].concat());
        }
        let end = pick(m.c, &hot(&live), &states);
        let count = sub(m.c, &end[4], l.n(0));
        self.only("Bind");
        self.m.eq(&end, &[l.w(2), &l.0[2..3]].concat());
        self.out(CLEAR, &[l.n(0), l.n(1), r.n(0)], [l.w(0), l.w(1), r.w(0), r.w(1), NONE]);
        self.only("BindMove");
        self.out(BINDCUR, &[l.n(0), &count], [l.w(0), &end[..4], NONE, NONE, NONE]);
    }
}
