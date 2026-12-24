//! Two shortcuts that need no multiset test: Stack, of (X4), and a lift along ticks, of (X3)(b).

use super::*;

impl Lay<'_, '_> {
    pub(super) fn shortcuts(&mut self) {
        let [l, r, _] = self.input.clone();
        if self.row("StackAct StackStamp", self.start) {
            let stamps = self.m.selector(self.p.mask("StackStamp"));
            let list = stack(self.m, &self.m.k(ACT).xor(&stamps.scale(ACT ^ WD)), [l.w(2), r.w(2)], &self.w.left);
            self.only("StackStamp");
            self.out(STAMP, &[], [NONE, l.w(1), &list, NONE, NONE]);
            self.only("StackAct");
            let net = add72(self.m, [l.n(0), l.n(1)], [r.n(0), r.n(1)]);
            self.out(ACTS, &[&net[0], &net[1]], [NONE, l.w(1), &list, NONE, NONE]);
        }
        if self.row("TickLive TickAct TickBun TickStamp", self.start) {
            let end = ticks(self.m, l.w(1), self.w, self.p.moves);
            for (name, ty) in [("TickLive", LIVE), ("TickAct", ACTS), ("TickBun", BUN), ("TickStamp", STAMP)] {
                self.only(name);
                self.out_as(ty, Head([&l.0[..8], &end, &l.0[12..]].concat()));
            }
        }
    }
}

/// Both lists are opened one level and raised by empty subtrees to a common depth d < 9. The new list has depth d + 1.
fn stack(m: &mut Mux, kind: &Kv, names: [&[Kv]; 2], lists: &[List; 2]) -> Dv {
    let common = hot(&m.freely().unary(DL, lists[0].depth.max(lists[1].depth).min(DL - 1)));
    let mut reached = vec![];
    let roots = [0, 1].map(|i| {
        let from = m.unary(DL, lists[i].depth.min(DL - 1));
        let at = hot(&from);
        let (q, name) = m.hash("list", &[W(&iw(&[kind, &num(&at)])), N(&lists[i].root())]);
        m.eq(&name, names[i]);
        let mut levels = vec![q[4..].to_vec()];
        for h in 1..DL {
            let void = m.constant(&em(h - 1));
            let raised = m.h("nd", &[W(&levels[h - 1]), W(&void)]);
            levels.push(m.select(&at[h], &raised, &q[4..]));
        }
        reached.push(from);
        pick(m.c, &common, &levels)
    });
    let one = m.k(1);
    let mut depth = Kv::default();
    for h in 0..DL {
        m.eq_if(&common[h], &[reached[0][h].clone(), reached[1][h].clone()], &[one.clone(), one.clone()]);
        depth.acc(&common[h].scale(h as u64 + 1));
    }
    let root = m.h("nd", &[W(&roots[0]), W(&roots[1])]);
    m.h("list", &[W(&iw(&[kind, &depth])), W(&root)])
}

/// The anchor after a run of ticks from a, all in one epoch.
fn ticks(m: &mut Mux, a: &[Kv], w: &Step, most: usize) -> Vec<Kv> {
    let (e, empty) = (m.c.word(w.epoch), m.constant(&eps(TG)));
    m.at_most(&e, ELAST);
    let done = m.freely().unary(most + 1, w.words.len().min(most));
    let mut anchors = vec![a.to_vec()];
    for i in 0..most {
        let (q, next) = m.hash("st", &[W(&anchors[i]), W(&iw(&[&e])), N(&w.words.get(i).copied().unwrap_or(Z))]);
        let live = not(m.c, &done[i]);
        m.nonzero_if(&live, &xor(&q[8..], &empty));
        anchors.push(next.to_vec());
    }
    pick(m.c, &hot(&done), &anchors)
}
