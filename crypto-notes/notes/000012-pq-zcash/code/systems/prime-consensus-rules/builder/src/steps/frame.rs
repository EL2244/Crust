//! What all steps share: headers in, general checks, the multiset test and the header out.

use super::*;

impl<'a, 'b> Lay<'a, 'b> {
    /// Opens the inputs' headers and ties each to a child or to a word of the Bag.
    pub(super) fn open(m: &'a mut Mux<'b>, p: &'a Program, w: &'a Step, kids: &[Dv]) -> Lay<'a, 'b> {
        let all = m.all();
        let mut sources: Vec<Vec<Kv>> = kids.iter().map(|k| k.to_vec()).collect();
        let mut bag = Head(zk(24));
        if p.bags {
            let on = m.bit(w.bag.is_some());
            let (h, root) = m.hash("hd", &[N(&w.bag.unwrap_or_default())]);
            bag = Head(h);
            let (ty, off) = (m.k(BAG), not(m.c, &on));
            m.eq_if(&on, &[&root[..], &bag.0[..1]].concat(), &[&kids[0][..], &[ty]].concat());
            m.eq_if(&off, &bag.0[4..], &zk(20));
            sources.extend((0..5).map(|i| bag.w(i).to_vec()));
        }
        let mut input = [Head(zk(24)), Head(zk(24)), Head(zk(24))];
        let mut roots: [Dv; 3] = Default::default();
        for i in 0..3 {
            let used = p.asking(i, |x| x != No);
            if used == 0 {
                continue;
            }
            m.under(all);
            let (h, root) = m.hash("hd", &[N(&w.inputs[i])]);
            let source = if p.bags {
                let at = sources.iter().position(|s| vals(s) == val(&root)).unwrap_or(0);
                m.pick(at, &sources).0
            } else {
                sources[i].clone()
            };
            m.under(used);
            m.eq(&root, &source);
            for ty in 1..=JOINCUR {
                m.under(p.asking(i, |x| x == Is(ty)));
                let ty = m.k(ty);
                m.eq1(&h[0], &ty);
            }
            input[i] = Head(h);
            roots[i] = root;
            let routed = p.asking(i, |x| x == Routed || x == RoutedOrFlat);
            general(m, &input[i], &|ty| p.asking(i, |x| x == Is(ty)) | if ty == HALVES { routed } else { 0 });
        }
        let start = m.pos();
        let (modes, added, outputs) = (vec![], vec![], vec![]);
        Lay { m, p, w, input, roots, bag, start, after_lists: start, end_of_sums: start, sums: None, modes, added, outputs }
    }

    /// Starts these steps at a place of the bank. False if the circuit has none of them.
    pub(super) fn row(&mut self, names: &str, pos: usize) -> bool {
        self.m.at(self.p.mask(names), pos);
        self.m.mask() != 0
    }
    /// Narrows or widens the current steps; the place stays.
    pub(super) fn only(&mut self, names: &str) -> bool {
        self.row(names, self.m.pos())
    }
    pub(super) fn out(&mut self, ty: u64, n: &[&Kv], words: [&[Kv]; 5]) {
        let h = Head::of(self.m.k(ty), n, words);
        self.out_as(ty, h);
    }
    /// An output whose general checks are those of the type ty.
    pub(super) fn out_as(&mut self, ty: u64, h: Head) {
        if self.m.mask() != 0 {
            self.outputs.push((self.m.mask(), ty, h));
        }
    }
    /// The words that the current steps add to the left side.
    pub(super) fn adds(&mut self, words: &[Kv]) {
        self.added.push((self.m.mask(), words.to_vec()));
        self.end_of_sums = self.end_of_sums.max(self.m.pos());
    }
    /// Names of the two lists on the left and the two on the right.
    pub(super) fn names(&self) -> ([Dv; 2], [Dv; 2]) {
        let s = self.sums.as_ref().unwrap();
        (s.left.names.clone(), s.right.names.clone())
    }

    pub(super) fn open_sums(&mut self) {
        if !self.row(SUMS, self.start) {
            return;
        }
        let tg = self.p.mask("Halve JoinHalve StampsHalve Flatten JoinFlatten StampsFlatten Store JoinStore");
        let wd = self.p.mask("Gather Gather1 LiftGather");
        let (tg, wd) = (self.m.selector(tg), self.m.selector(wd));
        let by_kind = |m: &Mux, f: &dyn Fn(u64) -> u64| m.k(f(ACT)).xor(&tg.scale(f(ACT) ^ f(TG))).xor(&wd.scale(f(ACT) ^ f(WD)));
        let kind = by_kind(self.m, &|k| k);
        let empty: Vec<Kv> = (0..4).map(|i| by_kind(self.m, &|k| eps(k)[i])).collect();
        let left = open_lists(self.m, self.p.left, &kind, &self.w.left);
        let right = if self.p.mask("Store") != 0 {
            assert!(self.p.mask("Store JoinStore") == self.m.all());
            let (words, name) = open_bank(self.m, &self.w.cells);
            Opened { names: [name, dv(&empty)], words, second: vec![] }
        } else {
            open_lists(self.m, self.p.right, &kind, &self.w.right)
        };
        self.after_lists = self.m.pos();
        self.end_of_sums = self.after_lists;
        self.only("Flatten JoinFlatten StampsFlatten ActSum FeeJoin AuthWalk AuthJoin WalkJoin WalkJoinClose JoinClose");
        self.m.eq(&right.names[1], &empty);
        self.only("FeeJoin Gather1");
        self.m.eq(&left.names[1], &empty);
        self.only("AuthWalk");
        self.m.eq(&left.names[0], &empty);
        self.only("ActSum FeeJoin AuthJoin WalkJoin WalkJoinClose JoinClose Gather Gather1 LiftGather");
        self.m.eq(&left.names[0], self.input[0].w(2));
        self.only("ActSum AuthWalk AuthJoin WalkJoin WalkJoinClose JoinClose Gather LiftGather");
        self.m.eq(&left.names[1], self.input[1].w(2));
        self.sums = Some(Sums { left, right, empty });
    }

    /// N2: the members on the left and the added words are the members on the right.
    pub(super) fn test_sums(&mut self, kids: &[Dv]) {
        let Some(s) = self.sums.take() else { return };
        self.row(SUMS, self.end_of_sums);
        let sums = self.m.mask();
        let added = std::mem::take(&mut self.added);
        let (mut extra, mut extra_name) = (vec![], Dv::default());
        if let Some(n) = added.iter().map(|a| a.1.len()).max() {
            let mut v = added.iter().find(|a| self.m.chosen(a.0)).map_or(vec![], |a| vals(&a.1));
            v.resize(n, 0);
            v[0] = self.m.computed(&v[..1])[0];
            if let Some(x) = self.m.swapped("added", 0, &v[..4]) {
                v[..4].copy_from_slice(&x);
            }
            (extra, extra_name) = self.m.hash("ch", &[N(&v), A::Z(4 * CH - n)]);
            extra.truncate(n);
            let mut rest = sums;
            for (mask, mut words) in added {
                words.resize(n, Kv::default());
                self.m.under(mask);
                self.m.eq(&extra, &words);
                rest &= !mask;
            }
            self.m.under(rest);
            self.m.zero(&extra);
            self.m.under(sums);
        }
        let mut step = self.m.k(self.p.id << 8);
        for k in 0..self.p.steps.len() {
            step.acc(&self.m.selector(1 << k).scale(k as u64));
        }
        let mut modes = Kv::default();
        for (i, b) in self.modes.iter().enumerate() {
            modes.acc(&b.scale(1 << i));
        }
        let zero = Dv::default();
        let kid = |i: usize| if i < self.p.kids { &kids[i] } else { &zero };
        let id = iw(&[&step, &modes]);
        let context = [&kids[self.p.kids][..], &id, kid(0), kid(1), &self.roots[0], &self.roots[1]];
        let names = [&s.left.names[0][..], &s.left.names[1], &extra_name, &s.right.names[0], &s.right.names[1]];
        let coins = challenges(self.m, &context, names);
        let a = product(self.m, &coins, &[s.left.words, extra].concat());
        let b = product(self.m, &coins, &s.right.words);
        self.m.eq_field(&a, &b);
    }

    /// Hashes the chosen step's header.
    pub(super) fn close(self) -> (Hd, Dv) {
        let Lay { m, outputs, .. } = self;
        let covered = outputs.iter().fold(0, |s, o| {
            assert!(s & o.0 == 0, "two outputs");
            s | o.0
        });
        assert!(covered == m.all(), "a step has no output");
        let header: Hd = vals(&outputs.iter().find(|o| m.chosen(o.0)).unwrap().2 .0).try_into().unwrap();
        m.at(m.all(), m.top());
        let claimed = m.computed(&header);
        let (h, root) = m.hash("hd", &[N(&claimed)]);
        for o in &outputs {
            m.under(o.0);
            m.eq(&h, &o.2 .0);
        }
        general(m, &Head(h), &|ty| outputs.iter().filter(|o| o.1 == ty).fold(0, |s, o| s | o.0));
        (header, root)
    }
}

/// The general checks on a header: epochs at most ELAST, and joins nested at most DJ deep.
/// "of" gives the steps for which the header has a type.
fn general(m: &mut Mux, h: &Head, of: &dyn Fn(u64) -> Mask) {
    let epochs = [HEAP, ROUTED, HALVES, BANK, PAIR, TREE, SEG, SECRET, CLEAR, LIVE, FLAT, BINDCUR, JOINCUR];
    let checks: [(&[u64], &Kv, u64); 6] = [
        (&epochs, h.n(0), ELAST),
        (&[SEG, CLEAR], h.n(1), ELAST),
        (&[CLEAR], h.n(2), ELAST),
        (&[STRETCH], h.n(0), DJ as u64),
        (&[HEAP], h.n(1), DJ as u64),
        (&[ROUTED, FLAT], &h.w(4)[0], DJ as u64),
    ];
    for (types, x, bound) in checks {
        m.under(types.iter().fold(0, |s, t| s | of(*t)));
        if m.mask() != 0 {
            m.at_most(x, bound);
        }
    }
}
