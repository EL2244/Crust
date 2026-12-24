//! The relations of the new steps: the linking step, and the steps that take proofs of rows.
use crate::alg::*;
use ledger::keys::ALG;
use ledger::net::{C, SEAT_BITS as D};
use prover::hash::Dg;

/// The ledger's tags, and the new ones.
pub mod tag {
    pub use ledger::net::tag::{ANCHOR, CELL, DS, ITEM, KEYLEAF, LS, MEMBER, OW, POLICY, RANGE, RK, SN, SPAN};
    pub use ring_proofs::twice::{KEYS, LINKS, ROW_FACT};
    pub const GROUP: u64 = 205;
    pub const LINK_FACT: u64 = 1090;
}
/// Steps of a lift, depth of a pick, groups in a linking step.
pub const LIFT: usize = 14;
pub const PICK: usize = 5;
pub const GROUPS: usize = 16;

/// A step's anchor with its opening, and the child's output: its word and anchor, which is the step's, 0, or lifts.
#[derive(Clone, Default)]
pub struct Kid {
    pub anchor: Dg,
    pub epoch: u64,
    pub roots: [Dg; 3],
    pub word: Dg,
    pub low: Dg,
    pub lift: bool,
    pub free: bool,
    pub path: [(bool, Dg); LIFT],
}
/// Gives (anchor, child's word, child's output).
fn kid<A: Alg>(a: &mut A, k: &Kid) -> (A::W, A::W, A::W) {
    let (anchor, word, low, lift, free) = (a.w(&k.anchor), a.w(&k.word), a.w(&k.low), a.b(k.lift), a.b(k.free));
    let (z, stay) = (a.zero(), a.not(&lift));
    let same = a.sel(&free, &z, &anchor);
    a.eq_w("anchor", &stay, &low, &same);
    let (e, n0) = (a.n(k.epoch), a.cn(0));
    let (e, r) = (a.num2(&e, &n0), k.roots.map(|x| a.w(&x)));
    let opened = a.h(tag::ANCHOR, &[&e, &r[0], &r[1], &r[2]]);
    a.eq_w("liftAn", &lift, &anchor, &opened);
    let top = a.climb(tag::SPAN, &low, &k.path).0;
    a.eq_w("liftIn", &lift, &top, &r[2]);
    let out = a.h(tag::ITEM, &[&word, &low]);
    (anchor, word, out)
}

/// A word `stop` levels below the child's word; each level has a side, a tag (chain or join) and a sibling.
#[derive(Clone, Default)]
pub struct Pick {
    pub word: Dg,
    pub up: [(bool, bool, Dg); PICK],
    pub stop: usize,
}
fn pick<A: Alg>(a: &mut A, p: &Pick, root: &A::W) -> A::W {
    let word = a.w(&p.word);
    let (mut x, mut any) = (word.clone(), a.cb(false));
    for i in 0..=PICK {
        let stop = a.b(p.stop == i);
        a.eq_w("pick", &stop, &x, root);
        any = a.or(&any, &stop);
        if i < PICK {
            let (side, chain) = (a.b(p.up[i].0), a.b(p.up[i].1));
            x = a.node((Some(&chain), tag::LS, tag::SN), &side, &x, &p.up[i].2);
        }
    }
    let t = a.cb(true);
    a.is("pickStops", &t, &any);
    word
}
/// Neighbors are hashed level by level; a clear bit keeps the left word.
pub fn join<A: Alg>(a: &mut A, l: &[A::W], bits: Option<&[A::B]>) -> A::W {
    let (mut l, mut i) = (l.to_vec(), 0);
    while l.len() > 1 {
        let mut up = vec![];
        for p in l.chunks(2) {
            up.push(if p.len() == 1 {
                p[0].clone()
            } else {
                let h = a.h(tag::SN, &[&p[0], &p[1]]);
                i += 1;
                bits.map_or(h.clone(), |b| a.sel(&b[i - 1], &h, &p[0]))
            });
        }
        l = up;
    }
    l.remove(0)
}

/// One shifted key of a link proof. If `on`, its seat word `lk` lies in the account's tree.
#[derive(Clone, Default)]
pub struct Seat {
    pub on: bool,
    pub other: Dg,
    pub lk: Dg,
    pub kd: Dg,
    pub path: [(bool, Dg); D],
}
/// One group: the opening of its descriptor, and of the one before it.
#[derive(Clone, Default)]
pub struct Group {
    pub word: Dg,
    pub select: bool,
    pub join: bool,
    pub head: bool,
    pub j: u64,
    pub zeta: Dg,
    pub beta: [Dg; C],
    pub rest: Dg,
    /// a head's predecessor, unopened
    pub prev: Dg,
    pub prev_zeta: Dg,
    pub prev_beta: Dg,
    pub prev_ak: [Dg; C - 1],
    pub prev_rest: Dg,
}
#[derive(Clone, Default)]
pub struct Link {
    pub kid: Kid,
    pub pick: Pick,
    pub t: u64,
    pub root: Dg,
    pub hv: Dg,
    pub lo: u64,
    pub hi: u64,
    pub seats: Vec<Seat>,
    pub groups: Vec<Group>,
}
/// What a relation shares with the frame of its step.
pub struct Ports<W> {
    pub out: W,
    /// the outputs of the children
    pub children: Vec<W>,
}

pub fn link_fact<A: Alg>(a: &mut A, cell: &A::W, j: &A::N, prev: &A::W, cc: &A::W) -> A::W {
    let (z, n0) = (a.zero(), a.cn(0));
    let j = a.num2(j, &n0);
    let g = a.h(tag::GROUP, &[cell, &z, &j, prev]);
    a.h(tag::LINK_FACT, &[&g, cc])
}
fn cell<A: Alg>(a: &mut A, zeta: &Dg, range: &A::W, ak: &[A::W], rest: &Dg) -> A::W {
    let (zeta, rest) = (a.w(zeta), a.w(rest));
    let gamma = a.h(tag::RANGE, &[&zeta, range]);
    let rk = a.h(tag::RK, &std::iter::once(&gamma).chain(ak).collect::<Vec<_>>());
    a.h(tag::CELL, &[&rk, &rest])
}

/// The linking step. It attaches link facts to up to 16 words of its child, for groups of one account and one range.
pub fn link<A: Alg>(a: &mut A, w: &Link) -> Ports<A::W> {
    assert_eq!(w.groups.len(), GROUPS);
    let (anchor, root, child) = kid(a, &w.kid);
    let u = pick(a, &w.pick, &root);
    let yes = a.cb(true);
    let (n0, n1) = (a.cn(0), a.cn(1));

    let (t, tree, hv) = (a.n(w.t), a.w(&w.root), a.w(&w.hv));
    let (alg, d, rows) = (a.cn(ALG), a.cn(D as u64), a.cn(w.seats.len() as u64));
    let terms = a.pack([&t, &alg, &d, &n0]);
    let avk = a.h(tag::POLICY, &[&terms, &tree, &hv]);
    let (pos, cap) = (a.le(&n1, &t), a.le(&t, &rows));
    a.is("threshold>0", &yes, &pos);
    a.is("threshold<=rows", &yes, &cap);

    let (mut count, mut public, mut kds, mut seen): (_, _, _, Vec<(A::B, A::N)>) = (n0.clone(), vec![], vec![], vec![]);
    for s in &w.seats {
        let (on, other, lk, kd) = (a.b(s.on), a.w(&s.other), a.w(&s.lk), a.w(&s.kd));
        let leaf = a.h(tag::KEYLEAF, &[&other, &lk]);
        let (top, sides) = a.climb(tag::MEMBER, &leaf, &s.path);
        a.eq_w("seat", &on, &top, &tree);
        let place = a.bits(&sides);
        for (on0, place0) in &seen {
            let (both, rises) = (a.and(&on, on0), a.lt(place0, &place));
            a.is("seatsRise", &both, &rises);
        }
        let one = a.bits(&[on.clone()]);
        count = a.add(&count, &one);
        seen.push((on, place));
        public.extend([lk, kd.clone()]);
        kds.push(kd);
    }
    let quorum = a.le(&t, &count);
    let kw = a.h(tag::KEYS, &kds.iter().collect::<Vec<_>>());
    let leaf = a.h(tag::LINKS, &public.iter().collect::<Vec<_>>());

    let (lo, hi) = (a.n(w.lo), a.n(w.hi));
    let (range, z) = (a.num2(&lo, &hi), a.zero());
    let (mut before, mut after, mut bits) = (vec![], vec![], vec![]);
    for (i, g) in w.groups.iter().enumerate() {
        let (word, select, head, j) = (a.w(&g.word), a.b(g.select), a.b(g.head), a.n(g.j));
        let ak_of = |a: &mut A, beta: &Dg| {
            let beta = a.w(beta);
            a.h(tag::OW, &[&avk, &beta])
        };
        let ak: Vec<_> = g.beta.iter().map(|b| ak_of(a, b)).collect();
        let own = cell(a, &g.zeta, &range, &ak, &g.rest);
        let mut prev_ak = vec![ak_of(a, &g.prev_beta)];
        prev_ak.extend(g.prev_ak.iter().map(|x| a.w(x)));
        let (opened, prev) = (cell(a, &g.prev_zeta, &range, &prev_ak, &g.prev_rest), a.w(&g.prev));
        let tail = a.not(&head);
        let (heads, follows) = (a.and(&select, &head), a.and(&select, &tail));
        let (below, later) = (a.lt(&j, &hi), a.lt(&lo, &j));
        a.is("j<hi", &select, &below);
        a.eq_n("headIsGroup0", &heads, &j, &n0);
        a.eq_n("headIsFirst", &heads, &j, &lo);
        a.is("quorum", &heads, &quorum);
        a.is("followerIsLater", &follows, &later);
        a.eq_w("inherits", &follows, &prev, &opened);
        let cc = a.sel(&head, &kw, &z);
        let fact = link_fact(a, &own, &j, &prev, &cc);
        let both = a.h(tag::SN, &[&word, &fact]);
        after.push(a.sel(&select, &both, &word));
        before.push(word);
        if i + 1 < GROUPS {
            bits.push(a.b(g.join));
        }
    }
    let (inner, outer) = (join(a, &before, Some(&bits)), join(a, &after, Some(&bits)));
    a.eq_w("opens", &yes, &inner, &u);
    Ports { out: a.h(tag::ITEM, &[&outer, &anchor]), children: vec![child, leaf] }
}

/// The public word of a proof of rows: the full join of the row facts of some payments.
#[derive(Clone, Default)]
pub struct Facts {
    pub public: Dg,
    /// (kw, phi) of each payment
    pub open: Vec<(Dg, Dg)>,
}
/// Gives the public word and the facts. A typed step opens the word to them.
fn facts<A: Alg>(a: &mut A, typed: bool, w: &Facts) -> (A::W, Vec<A::W>) {
    let public = a.w(&w.public);
    let fact = |(kw, phi): &(Dg, Dg)| {
        let (kw, phi) = (a.w(kw), a.w(phi));
        a.h(tag::ROW_FACT, &[&kw, &phi])
    };
    let l: Vec<_> = w.open.iter().map(fact).collect();
    if typed {
        let (all, yes) = (join(a, &l, None), a.cb(true));
        a.eq_w("typed", &yes, &all, &public);
    }
    (public, l)
}
/// Joins the facts to its child's word.
pub fn rows<A: Alg>(a: &mut A, typed: bool, k: &Kid, w: &Facts) -> Ports<A::W> {
    let ((anchor, word, child), public) = (kid(a, k), facts(a, typed, w).0);
    let y = a.h(tag::SN, &[&word, &public]);
    Ports { out: a.h(tag::ITEM, &[&y, &anchor]), children: vec![child, public] }
}
/// Takes several proofs of rows, and outputs at the anchor 0 the join of their words, or the chain of the facts that it keeps.
#[derive(Clone, Default)]
pub struct Batch {
    pub proofs: Vec<Facts>,
    pub chain: bool,
    pub keep: Vec<bool>,
}
pub fn batch<A: Alg>(a: &mut A, typed: bool, w: &Batch) -> Ports<A::W> {
    let (children, l): (Vec<_>, Vec<_>) = w.proofs.iter().map(|p| facts(a, typed, p)).unzip();
    let (tree, z) = (join(a, &children, None), a.zero());
    let mut y = z.clone();
    for (x, keep) in l.concat().iter().zip(&w.keep) {
        let (keep, next) = (a.b(*keep), a.h(tag::LS, &[&y, x]));
        y = a.sel(&keep, &next, &y);
    }
    let chain = a.b(w.chain);
    y = a.sel(&chain, &y, &tree);
    Ports { out: a.h(tag::ITEM, &[&y, &z]), children }
}

/// The witness of a new step.
#[derive(Clone)]
pub enum Step {
    Link(Link),
    Rows(Kid, Facts),
    Batch(Batch),
}
impl Step {
    pub fn run<A: Alg>(&self, a: &mut A, typed: bool) -> Ports<A::W> {
        match self {
            Step::Link(w) => link(a, w),
            Step::Rows(k, w) => rows(a, typed, k, w),
            Step::Batch(w) => batch(a, typed, w),
        }
    }
}
