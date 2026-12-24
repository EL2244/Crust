//! Indexing an epoch.

use super::*;

/// The fields of a Routed, with 2^depth.
struct Part {
    e: Kv,
    a0: Vec<Kv>,
    a1: Vec<Kv>,
    r0: Vec<Kv>,
    depth: Kv,
    bits: Kv,
    dep: Kv,
    set: Vec<Kv>,
    power: Kv,
}

impl Lay<'_, '_> {
    /// Input i as a Routed: itself, a Flat where that is allowed, or a side of a Halves by Choose.
    fn part(&mut self, i: usize) -> Option<Part> {
        let mask = self.p.asking(i, |x| x == Routed || x == RoutedOrFlat);
        if mask == 0 {
            return None;
        }
        let (m, h) = (&mut *self.m, self.input[i].clone());
        m.under(mask);
        let types = [ROUTED, HALVES, FLAT];
        let which = hot(&m.unary(3, types.iter().position(|t| *t == h.ty().v()).unwrap_or(0)));
        let mut ty = Kv::default();
        for (b, t) in which.iter().zip(types) {
            ty.acc(&b.scale(t));
        }
        m.eq1(&ty, h.ty());
        let halves = &which[1];
        let side = m.freely().bit(self.w.sides[i]);
        let second = m.c.mulk(&side, halves);
        let p = power(m, h.n(1));
        let step = m.c.mulk(&second, &p);
        let (depth, bits) = (m.sum(h.n(1), halves, 6), m.sum(h.n(2), &step, 33));
        let whole = not(m.c, halves);
        let dep = m.c.mulk(&whole, &h.w(4)[0]);
        m.at_most(&dep, DJ as u64);
        let set = m.select(&second, h.w(3), h.w(4));
        let power = m.select(halves, &[p.clone()], &[p.scale(2)]).remove(0);
        m.under(self.p.asking(i, |x| x == Routed));
        m.zero(&which[2..]);
        if i == 0 {
            m.under(self.p.mask("Choose"));
            m.zero(&[whole]);
        }
        self.modes.push(second);
        let [a0, a1, r0] = [0, 1, 2].map(|j| h.w(j).to_vec());
        Some(Part { e: h.n(0).clone(), a0, a1, r0, depth, bits, dep, set, power })
    }

    fn out_part(&mut self, ty: u64, p: &Part, a1: &[Kv], set: &[Kv], last: &[Kv]) {
        self.out(ty, &[&p.e, &p.depth, &p.bits], [&p.a0, a1, &p.r0, set, last]);
    }

    pub(super) fn index(&mut self) {
        let (w, start) = (self.w, self.start);
        let [l, ..] = self.input.clone();
        let zero = Kv::default();
        if self.row("HeapStart HeapAdd HeapRoute StampRoute EmptyRoute", start) {
            let (a, e, n, r0) =
                (self.m.c.digest(&w.anchor), self.m.c.word(w.epoch), self.m.c.digest(&w.word), self.m.c.digest(&w.r0));
            self.row("HeapRoute StampRoute EmptyRoute", start);
            self.m.nonzero(&r0);
            self.row("HeapStart StampRoute", start);
            let a1 = tick_in(self.m, &a, &e, &n);
            self.only("HeapStart");
            self.out(HEAP, &[&e], [&a, &a1, &n, NONE, NONE]);
            self.only("StampRoute");
            self.out(ROUTED, &[&e], [&a, &a1, &r0, &n, NONE]);
            self.row("HeapAdd", start);
            let a1 = tick_in(self.m, l.w(1), l.n(0), &n);
            let (set, one) = (self.m.h("jn", &[W(l.w(2)), W(&n)]), self.m.k(1));
            let dep = add(self.m.c, l.n(1), &one);
            self.out(HEAP, &[l.n(0), &dep], [l.w(0), &a1, &set, NONE, NONE]);
            self.only("HeapRoute");
            self.out(ROUTED, &[l.n(0)], [l.w(0), l.w(1), &r0, l.w(2), &l.0[2..3]]);
            self.only("EmptyRoute");
            let empty = self.m.constant(&eps(TG));
            self.out(ROUTED, &[&e], [&a, &a, &r0, &empty, NONE]);
        }
        let (first, second) = (self.part(0), self.part(1));
        let lists = self.sums.is_some().then(|| self.names());
        let mut deeper = zero.clone();
        if let (Some(x), Some(y)) = (&first, &second) {
            self.row("RoutedJoin JoinHalve JoinFlatten JoinStore", start);
            let shared = |p: &Part| [&p.r0[..], &[p.e.clone(), p.depth.clone(), p.bits.clone()]].concat();
            self.m.eq(&[&shared(x)[..], &x.a1].concat(), &[&shared(y)[..], &y.a0].concat());
            let (larger, one) = (self.m.above(&y.dep, &x.dep, 5), self.m.k(1));
            let most = self.m.select(&larger, &[x.dep.clone()], &[y.dep.clone()]);
            deeper = self.m.sum(&most[0], &one, 5);
            self.m.at_most(&deeper, DJ as u64);
            if self.only("RoutedJoin") {
                let set = self.m.h("jn", &[W(&x.set), W(&y.set)]);
                self.out_part(ROUTED, x, &y.a1, &set, &[deeper.clone()]);
            }
            if self.only("JoinHalve JoinFlatten JoinStore") {
                self.m.eq(&lists.as_ref().unwrap().0.concat(), &[&x.set[..], &y.set].concat());
            }
        }
        if let (Some(x), true) = (&first, self.row("Choose", start)) {
            self.out_part(ROUTED, x, &x.a1, &x.set, NONE);
        }
        let Some((left, right)) = lists else { return };
        let mut at = self.after_lists;
        // one input: its name is a list, or the join of two lists
        if let (Some(x), true) = (&first, self.row("Halve Flatten Store", at)) {
            let joined = self.m.bit(x.set.iter().zip(&left[0]).any(|(a, b)| a.v() != b.v()));
            let both = self.m.h("jn", &[W(&left[0]), W(&left[1])]);
            let name = self.m.select(&joined, &left[0], &both);
            self.m.eq(&name, &x.set);
            let (single, empty) = (not(self.m.c, &joined), self.sums.as_ref().unwrap().empty.clone());
            self.m.eq_if(&single, &left[1], &empty);
            self.modes.push(joined);
            at = self.m.pos();
        }
        let stamps = self.row("StampsHalve StampsFlatten", self.after_lists).then(|| self.stamps(&left));
        self.end_of_sums = self.end_of_sums.max(at).max(self.m.pos());
        for (halve, flatten, x, last, dep) in [
            ("Halve", "Flatten", &first, &first, first.as_ref().map(|x| x.dep.clone())),
            ("JoinHalve", "JoinFlatten", &first, &second, Some(deeper)),
            ("StampsHalve", "StampsFlatten", &stamps, &stamps, stamps.as_ref().map(|x| x.dep.clone())),
        ] {
            let (Some(x), Some(last), Some(dep)) = (x, last, dep) else { continue };
            self.only(halve);
            self.out_part(HALVES, x, &last.a1, &right[0], &right[1]);
            self.only(flatten);
            self.out_part(FLAT, x, &last.a1, &right[0], &[dep]);
        }
        if self.only("Halve JoinHalve StampsHalve") {
            self.sides(first.as_ref(), stamps.as_ref());
        }
        if let (Some(x), true) = (&first, self.row("Store JoinStore", at)) {
            let joined = self.m.selector(self.p.mask("JoinStore"));
            let last = second.map_or(x.a1.clone(), |y| self.m.select(&joined, &x.a1, &y.a1));
            self.store(x, &last, &right[0]);
        }
    }

    /// EmptyRoute, StampRoute, or two StampRoutes and RoutedJoin, on the lists of the left side.
    fn stamps(&mut self, lists: &[Dv; 2]) -> Part {
        let (m, w) = (&mut *self.m, self.w);
        let (a0, e, r0) = (m.c.digest(&w.anchor), m.c.word(w.epoch), m.c.digest(&w.r0));
        m.nonzero(&r0);
        let off = m.freely().unary(3, w.stamps.min(2));
        let (empty, mut a1) = (m.constant(&eps(TG)), a0.to_vec());
        for (n, off) in lists.iter().zip(&off) {
            let on = not(m.c, off);
            m.nonzero_if(&on, &xor(n, &empty));
            m.eq_if(off, n, &empty);
            let next = m.h("st", &[W(&a1), W(&iw(&[&e])), W(n)]);
            a1 = m.select(off, &next, &a1);
        }
        self.modes.extend_from_slice(&off[..2]);
        let (zero, dep) = (Kv::default(), not(m.c, &off[1]));
        Part { e, a0: a0.to_vec(), a1, r0: r0.to_vec(), depth: zero.clone(), bits: zero, dep, set: vec![], power: m.k(1) }
    }

    /// Halve's test of the routes: the bit at the current depth is 0 in the first list and 1 in the second.
    fn sides(&mut self, child: Option<&Part>, stamps: Option<&Part>) {
        let fields = |p: &Part| [&p.r0[..], &[p.power.clone(), p.depth.clone()]].concat();
        let from_stamps = self.m.selector(self.p.mask("StampsHalve"));
        let f = match (child, stamps) {
            (Some(x), Some(y)) => self.m.select(&from_stamps, &fields(x), &fields(y)),
            _ => fields(child.or(stamps).unwrap()),
        };
        self.m.at_most(&f[5], DEEPEST - 1);
        let right = &self.sums.as_ref().unwrap().right;
        if !self.m.adders {
            let (on, size) = (self.m.gated(&self.m.k(1)), self.p.right.words());
            let wanted: Vec<Kv> = right.second.iter().map(|s| self.m.c.mulk(s, &on)).collect();
            return traced_to(self.m, &f[..4], &right.words, &f[5], 1, size, &|run, _| wanted[run].clone());
        }
        let bit = self.m.gated(&f[4]);
        let wanted: Vec<Kv> = right.second.iter().map(|s| self.m.c.mulk(s, &bit)).collect();
        let size = self.p.right.words();
        routed_to(self.m, &f[..4], &right.words, &f[4], &|i| wanted[i / size].clone());
    }

    fn store(&mut self, x: &Part, last: &[Kv], bank: &Dv) {
        let m = &mut *self.m;
        m.at_most(&x.e, ELAST - 1);
        let entry = m.h("ep", &[N(&self.w.anchor), W(&iw(&[&x.e]))]);
        m.eq(&entry, &x.a0);
        let one = m.k(1);
        let next = m.sum(&x.e, &one, 20);
        let next = m.h("ep", &[W(last), W(&iw(&[&next]))]);
        let power = m.fresh(&x.power);
        let words = &self.sums.as_ref().unwrap().right.words;
        if m.adders {
            routed_to(m, &x.r0, words, &power.scale((1 << CB) - 1), &|i| power.scale((i / CELL) as u64));
        } else {
            traced_to(m, &x.r0, words, &x.depth, CB, CELL, &|cell, bit| one.scale((cell >> bit & 1) as u64));
        }
        self.end_of_sums = self.m.pos();
        self.out_part(BANK, x, &next, bank, NONE);
    }
}
