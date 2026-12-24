//! Trees of banks, Ranges and Bags.

use super::*;

impl Lay<'_, '_> {
    pub(super) fn trees(&mut self) {
        let (w, start) = (self.w, self.start);
        let [l, r, _] = self.input.clone();
        if self.row("BankPair PairJoin TreeJoin", start) {
            let net = |h: &Head| [&h.0[1..2], &h.0[4..16]].concat();
            self.m.eq(&net(&l), &net(&r));
            self.row("BankPair", start);
            let (x, y) = (leaf_of(self.m, &l), leaf_of(self.m, &r));
            self.out(PAIR, &[l.n(0)], [l.w(0), l.w(1), l.w(2), &x, &y]);
            self.row("PairJoin", start);
            self.out(PAIR, &[l.n(0)], [l.w(0), l.w(1), l.w(2), l.w(3), r.w(3)]);
            self.row("TreeJoin", start);
            let root = self.m.h("bt", &[W(&l.0[16..]), W(&r.0[16..])]);
            self.out(TREE, &[l.n(0)], [l.w(0), l.w(1), l.w(2), &root, NONE]);
        }
        if self.row("Raise", start) {
            let root = self.m.h("bt", &[W(l.w(3)), W(l.w(3)), W(l.w(3)), W(l.w(3))]);
            self.out(TREE, &[l.n(0)], [l.w(0), l.w(1), l.w(2), &root, NONE]);
        }
        if self.row("TreeDown", start) {
            let below = self.m.c.digest(&w.levels.last().map_or(Z, |x| x.0[x.1.min(3)]));
            let root = tree_up(self.m, &below, &w.levels);
            self.m.eq(&root, l.w(3));
            self.out(TREE, &[l.n(0)], [l.w(0), l.w(1), l.w(2), &below, NONE]);
        }
        if self.row("TreeOpen", start) {
            let (depth, bits) = (self.m.c.word(w.header[2]), self.m.c.word(w.header[3]));
            let bank = self.m.c.digest(&hw(&w.header, 3));
            let h = Head::of(self.m.k(BANK), &[l.n(0), &depth, &bits], [l.w(0), l.w(1), l.w(2), &bank, NONE]);
            self.m.at_most(&depth, DEEPEST);
            self.m.at_most(&bits, u32::MAX as u64);
            let leaf = leaf_of(self.m, &h);
            self.m.eq(&leaf, l.w(3));
            self.out_as(BANK, h);
        }
        for (ty, begin, open) in [
            (TREE, "RangeStartTree", "RangeOpenTree"),
            (SEG, "RangeStartSeg", "RangeOpenSeg"),
            (STRETCH, "RangeStartStretch", "RangeOpenStretch"),
        ] {
            if self.row(begin, start) {
                let root = self.m.h(range_tag(ty), &[W(&l.0)]);
                self.out(RANGE, &[], [NONE, NONE, &root, NONE, NONE]);
            }
            if self.row(open, start) {
                let h = range_open(self.m, ty, &l, &w.header, &w.up, RANGE_PATH);
                self.out_as(ty, h);
            }
        }
        if self.row("RangeJoin", start) {
            let root = self.m.h("rn", &[W(l.w(2)), W(r.w(2))]);
            self.out(RANGE, &[], [NONE, NONE, &root, NONE, NONE]);
        }
        if self.row("RangeEmpty", start) {
            self.out(RANGE, &[], [NONE; 5]);
        }
        if self.row("RangeSub", start) {
            let word = |i: usize| w.words.get(i).copied().unwrap_or(Z);
            let (both, root) = self.m.hash("rn", &[N(&word(0)), N(&word(1))]);
            self.m.eq(&root, l.w(2));
            let side = self.m.freely().bit(w.sides[0]);
            let kept = self.m.select(&side, &both[..4], &both[4..]);
            self.out(RANGE, &[], [NONE, NONE, &kept, NONE, NONE]);
        }
        if self.row("Bag1 Bag2", start) {
            self.bag();
        }
    }

    /// Each word is 0, a word of an input Bag, or the root of an input that is not a Bag.
    /// Places: 0 is the zero word, 1 to 5 come from the first input and 6 to 10 from the second.
    fn bag(&mut self) {
        let mut offered = vec![zk(4)];
        let two = self.m.selector(self.p.mask("Bag2"));
        for (i, (h, root)) in self.input.iter().zip(&self.roots).take(2).enumerate() {
            let m = &mut *self.m;
            let (is_bag, ty) = (m.bit(h.ty().v() == BAG), m.k(BAG));
            let other = not(m.c, &is_bag);
            m.eq_if(&is_bag, &h.0[..1], &[ty.clone()]);
            m.nonzero_if(&other, &[h.ty().xor(&ty)]);
            let alone = [&root[..], &zk(16)].concat();
            let mut words = m.select(&is_bag, &alone, &h.0[4..]);
            if i == 1 {
                words = gate(m.c, &two, &words);
            }
            offered.extend(words.chunks(4).map(|x| x.to_vec()));
        }
        let words = self.w.picks.map(|at| self.m.freely().pick(at, &offered).0);
        self.out(BAG, &[], words.each_ref().map(|x| &x[..]));
    }
}

/// RangeOpen: a header of the type, at most "deep" nodes below the Range's root.
pub(super) fn range_open(m: &mut Mux, ty: u64, range: &Head, header: &Hd, up: &Up, deep: usize) -> Head {
    let ty_wire = m.k(ty);
    let (h, leaf) = m.hash(range_tag(ty), &[W(&[ty_wire]), N(&header[1..])]);
    let nodes = m.climb("rn", &leaf, up, deep).0;
    let root = m.pick(up.len(), &nodes).0;
    m.eq(&root, range.w(2));
    Head(h)
}

/// One node of a tree of banks from four children: BankPair or PairJoin on each half, then TreeJoin.
pub fn four(c: &mut Cx, kids: &[Dv], w: &[Hd; 4]) -> Dv {
    let pass = |m: &mut Mux, kids: &[Dv]| {
        m.adders = false;
        let (mut heads, mut words) = (vec![], vec![]);
        for pair in 0..2 {
            let banks = m.bit(w[2 * pair][0] == BANK);
            let ty = m.k(TREE).xor(&banks.scale(TREE ^ BANK));
            for i in [2 * pair, 2 * pair + 1] {
                let (h, root) = m.hash("hd", &[W(&[ty.clone()]), N(&w[i][1..])]);
                m.eq(&root, &kids[i]);
                let h = Head(h);
                let leaf = leaf_of(m, &h);
                words.extend(m.select(&banks, h.w(3), &leaf));
                heads.push(h);
            }
        }
        let net = |h: &Head| [&h.0[1..2], &h.0[4..16]].concat();
        for h in &heads[1..] {
            m.eq(&net(h), &net(&heads[0]));
        }
        let (root, l) = (m.h("bt", &[W(&words)]), &heads[0]);
        m.at_most(l.n(0), ELAST);
        let out = Head::of(m.k(TREE), &[l.n(0)], [l.w(0), l.w(1), l.w(2), &root, NONE]);
        m.h("hd", &[W(&out.0)])
    };
    mux::run(c, 1, 0, kids, &pass).0
}
