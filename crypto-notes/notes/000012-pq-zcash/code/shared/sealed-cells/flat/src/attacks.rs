//! Each attack gives the root that a validator expects, for a transaction whose cells are not all authorized.
//! It must fail on the full relation, and succeed once the named check is deleted.
use crate::ap::Signer;
use crate::sample::*;
use crate::*;
use base::Rng;
use prover::field::{kinv, kmul};
use values::*;

pub type Hints = Vec<(&'static str, Vec<u64>)>;
pub struct Forgery<S: Signer> {
    pub w: Witness<S::Witness>,
    pub root: Dg,
    pub hints: Hints,
}
/// The thief's own account, a victim of which it holds no key, and clubs with thresholds 2 and 3.
pub struct World<'a, S: Signer> {
    pub f: Form,
    pub s: &'a S,
    pub r: Rng,
    pub thief: Account,
    pub lone: Account,
    pub club: Account,
    pub three: Account,
}
impl<'a, S: Signer> World<'a, S> {
    pub fn new(f: Form, s: &'a S) -> Self {
        let mut r = Rng::new(7);
        let [thief, lone, club, three] = [(1, 1), (1, 1), (2, 3), (3, 3)].map(|(t, n)| Account::new(f.suite, s, &mut r, t, n));
        World { f, s, r, thief, lone, club, three }
    }
    /// One account for each cell, by letter.
    pub fn pay(&mut self, by: &str) -> Payment {
        let of = |x| match x {
            't' => &self.thief,
            'l' => &self.lone,
            'c' => &self.club,
            _ => &self.three,
        };
        Payment::new(self.f.suite, &mut self.r, &by.chars().map(|x| [of(x); 2]).collect::<Vec<_>>())
    }
    pub fn sig(&self, a: &Account, seat: usize, p: &Payment, class: usize, mask: u64, nw: bool, nm: bool) -> Check<S::Witness> {
        a.sign(self.s, seat, &p.m, class, mask).check(nw, nm)
    }
    /// The given checks, filled up with copies of the last; both inputs of cell i point at check at[i].
    pub fn lay(&self, p: &Payment, checks: Vec<Check<S::Witness>>, at: &[usize]) -> Forgery<S> {
        let mut w = Witness::empty(0);
        w.rk[..p.rk.len()].copy_from_slice(&p.rk);
        (w.m, w.checks) = (p.m, checks);
        let last = w.checks.last().unwrap().clone();
        w.checks.resize(self.f.r, Check { nw: 1, nm: 0, ..last });
        for (i, &j) in at.iter().enumerate() {
            w.slots[i] = Slot { covered: 1, pointer: [bits(j); 2], rk_mask: p.cells[i].as_ref().unwrap().mask };
        }
        Forgery { w, root: p.root(), hints: vec![] }
    }
    /// The thief's signature alone, on one cell of the lone victim.
    pub fn theft(&mut self) -> Forgery<S> {
        let p = self.pay("l");
        self.lay(&p, vec![self.sig(&self.thief, 0, &p, 0, 1, true, true)], &[0])
    }
    /// The thief's signature, with the fields of the victim's check that f copies.
    pub fn posing(&mut self, f: impl Fn(&mut Check<S::Witness>, &Check<S::Witness>)) -> Forgery<S> {
        let mut x = self.theft();
        let v = Signed { policy: self.lone.policy.clone(), seat: 0, mask: 1, class: 0, sig: Default::default() }.check(true, true);
        x.w.checks.iter_mut().for_each(|c| f(c, &v));
        x
    }
    /// Replaces the thief's cell i by one that opens to the given policy, as dummy inputs allow.
    pub fn recommit(&self, p: &mut Payment, i: usize, pol: Dg) {
        let o = p.cells[i].as_mut().unwrap();
        o.pol = [pol; 2];
        p.rk[i] = o.rk(self.f.suite);
    }
    /// Two proofs: cell 0 is the thief's and cell 1 the victim's. This is proof 1, which should cover cell 1.
    /// It covers the cells of mask, which the thief signs.
    pub fn side(&mut self, c0: u64, mask: u64) -> Forgery<S> {
        let mut p = self.pay("tl");
        let split = Split { side: 1, ..p.split(self.f.suite, &mut self.r, c0) };
        let mut x = self.lay(&p, vec![self.sig(&self.thief, 0, &p, 0, mask, true, true)], &[0][..mask as usize]);
        (x.w.split, x.root) = (split, root_of_side(1, &p.m, &p.rk));
        x
    }
}
fn scaled(x: u64, d: &Dg) -> Dg {
    d.map(|w| kmul(x, w))
}
fn xor(a: &Dg, b: &Dg) -> Dg {
    std::array::from_fn(|i| a[i] ^ b[i])
}

pub type Attack<S> = (&'static str, fn(&mut World<S>) -> Forgery<S>);
pub fn common<S: Signer>() -> Vec<Attack<S>> {
    vec![
        ("sig.check", |w| w.posing(|c, v| *c = Check { nw: c.nw, nm: c.nm, sig: c.sig.clone(), ..v.clone() })),
        ("sig.tie.key", |w| {
            let mut x = w.posing(|c, v| *c = Check { nw: c.nw, nm: c.nm, sig: c.sig.clone(), ..v.clone() });
            x.hints.push(("sig.tie.key", w.thief.policy.members[0].0.to_vec()));
            x
        }),
        ("sig.tie.msg", |w| {
            let (p, other) = (w.pay("l"), w.pay("l"));
            let mut x = w.lay(&p, vec![w.sig(&w.lone, 0, &other, 0, 1, true, true)], &[0]);
            x.hints.push(("sig.tie.msg", message(&other.m[0], 1).to_vec()));
            x
        }),
        ("a.msg.m", |w| {
            let (p, other) = (w.pay("l"), w.pay("l"));
            let mut x = w.lay(&p, vec![w.sig(&w.lone, 0, &other, 0, 1, true, true)], &[0]);
            x.hints.push(("a.msg.m", other.m[0].to_vec()));
            x
        }),
        ("a.k.bit", |w| {
            let (p, mut other) = (w.pay("l"), w.pay("l"));
            other.m[0] = xor(&p.m[0], &scaled(5, &xor(&p.m[0], &p.m[1])));
            let mut x = w.lay(&p, vec![w.sig(&w.lone, 0, &other, 0, 1, true, true)], &[0]);
            x.w.checks.iter_mut().for_each(|c| c.class[0] = 5);
            x
        }),
        ("sig.leaf", |w| w.posing(|c, v| (c.kr, c.pol_mask) = (v.kr, v.pol_mask))),
        // a selector that picks neither child of the top node
        ("sig.idx.bit", |w| {
            let top = [w.lone.policy.tree.0[3][0], w.lone.policy.tree.0[3][1]];
            w.posing(move |c, v| {
                (c.kr, c.pol_mask, c.raw) = (v.kr, v.pol_mask, Some(top));
                c.seat[3] = kinv(5);
            })
        }),
        ("sig.alg", |w| {
            let (mut p, q) = (w.pay("t"), &w.thief.policy);
            w.recommit(&mut p, 0, policy(w.f.suite, 77, q.t, &q.tree.root(), &q.mask));
            let mut x = w.lay(&p, vec![w.sig(&w.thief, 0, &p, 0, 1, true, true)], &[0]);
            x.hints.push(("sig.alg", vec![77]));
            x
        }),
        ("com.pol", |w| {
            let mut x = w.posing(|c, v| c.pol_mask = v.pol_mask);
            let q = &w.lone.policy;
            x.hints.push(("com.pol", kh("pol", &[&[q.alg, q.t][..], &q.tree.root()].concat()).to_vec()));
            x
        }),
        // two signatures count as three
        ("a.nw.bit", |w| {
            let p = w.pay("3");
            let second = Check { nw: 3, ..w.sig(&w.three, 1, &p, 0, 1, false, false) };
            w.lay(&p, vec![w.sig(&w.three, 0, &p, 0, 1, true, true), second], &[1])
        }),
        ("a.same", |w| {
            let p = w.pay("c");
            w.lay(&p, vec![w.sig(&w.thief, 0, &p, 0, 1, true, true), w.sig(&w.club, 1, &p, 0, 1, false, false)], &[1])
        }),
        ("a.order", |w| {
            let p = w.pay("c");
            w.lay(&p, vec![w.sig(&w.club, 1, &p, 0, 1, true, true), w.sig(&w.club, 1, &p, 0, 1, false, false)], &[1])
        }),
        ("a.need", |w| {
            let p = w.pay("c");
            w.lay(&p, vec![w.sig(&w.club, 0, &p, 0, 1, true, true)], &[0])
        }),
        // the thief's cell 1 stands for both bits of the cover
        ("cl.mask.bit", |w| {
            let (mut p, beta) = (w.pay("lt"), kmul(3, kinv(2)));
            w.recommit(&mut p, 1, scaled(beta, &w.thief.policy.pol));
            let mut x = w.lay(&p, vec![w.sig(&w.thief, 0, &p, 0, 3, true, true)], &[0, 0]);
            (x.w.slots[0].covered, x.w.slots[1].covered) = (0, beta);
            x
        }),
        // the thief's cell 1 cancels the bits that cell 0 sets in the word of an unfinished run
        ("cl.ai.bit", |w| {
            let (mut p, h) = (w.pay("ct"), kinv(2));
            w.recommit(&mut p, 1, xor(&scaled(1 ^ h, &w.thief.policy.pol), &scaled(h, &w.club.policy.pol)));
            let checks = vec![w.sig(&w.thief, 0, &p, 0, 3, true, true), w.sig(&w.club, 0, &p, 0, 3, true, false)];
            let mut x = w.lay(&p, checks, &[1, 0]);
            x.w.slots[1].pointer = [[h, 0, 0, 0]; 2];
            x
        }),
        ("a.pick", |w| {
            let mut x = w.theft();
            x.hints.push(("a.pick", [w.lone.policy.pol; 2].concat()));
            x
        }),
        ("com.rk", |w| {
            let mut x = w.theft();
            x.hints.push(("com.rk", kh("rk", &[w.lone.policy.pol; 2].concat()).to_vec()));
            x
        }),
        ("cl.rk", |w| w.theft()),
        // a cell under the zero policy, which nobody signs for
        ("a.spare", |w| {
            let mut p = w.pay("t");
            w.recommit(&mut p, 0, Z);
            w.lay(&p, vec![w.sig(&w.thief, 0, &p, 0, 1, true, true)], &[w.f.r])
        }),
        ("a.cov", |w| {
            let p = w.pay("l");
            w.lay(&p, vec![w.sig(&w.lone, 0, &p, 0, 3, true, true)], &[0])
        }),
        ("part.m", |w| {
            let (p, mut other) = (w.pay("l"), w.pay("l"));
            (other.rk, other.cells) = (p.rk.clone(), p.cells.clone());
            let mut x = w.lay(&other, vec![w.sig(&w.lone, 0, &other, 0, 1, true, true)], &[0]);
            x.root = p.root();
            x.hints.push(("part.m", classes(&p.m).to_vec()));
            x
        }),
        ("part.r", |w| {
            let (p, mut own) = (w.pay("l"), w.pay("t"));
            own.m = p.m;
            let mut x = w.lay(&own, vec![w.sig(&w.thief, 0, &own, 0, 1, true, true)], &[0]);
            x.root = p.root();
            x.hints.push(("part.r", rk_list(&p.rk).to_vec()));
            x
        }),
    ]
}
pub fn masks<S: Signer>() -> Vec<Attack<S>> {
    vec![
        // a count that runs on into the next mask
        ("a.nm.nw", |w| {
            let p = w.pay("tc");
            let first = [w.sig(&w.thief, 0, &p, 0, 1, true, true), w.sig(&w.club, 0, &p, 0, 1, true, false)];
            w.lay(&p, [&first[..], &[w.sig(&w.club, 1, &p, 0, 2, false, true)]].concat(), &[0, 2])
        }),
        ("a.disjoint", |w| {
            let p = w.pay("ttt");
            w.lay(&p, [3, 6, 2].map(|m| w.sig(&w.thief, 0, &p, 0, m, true, true)).to_vec(), &[0, 0, 1])
        }),
        ("a.keep.mask", |w| {
            let p = w.pay("ct");
            let first = [w.sig(&w.thief, 0, &p, 0, 3, true, true), w.sig(&w.club, 0, &p, 0, 3, true, false)];
            w.lay(&p, [&first[..], &[w.sig(&w.club, 1, &p, 0, 1, false, false)]].concat(), &[2, 0])
        }),
        ("a.keep.class", |w| {
            let p = w.pay("c");
            w.lay(&p, vec![w.sig(&w.club, 0, &p, 0, 1, true, true), w.sig(&w.club, 1, &p, 2, 1, false, false)], &[1])
        }),
        ("a.inmask", |w| {
            let p = w.pay("ll");
            w.lay(&p, vec![w.sig(&w.thief, 0, &p, 0, 1, true, true), w.sig(&w.lone, 0, &p, 0, 2, true, true)], &[1, 1])
        }),
    ]
}
pub fn two<S: Signer>() -> Vec<Attack<S>> {
    vec![
        ("two.cov", |w| w.side(1, 0)),
        ("two.rs", |w| {
            let mut x = w.side(1, 0);
            x.w.split.c0 = 3;
            x
        }),
        ("com.sp", |w| {
            let mut x = w.side(1, 0);
            x.w.split.c0 = 3;
            x.hints.push(("com.sp", vec![1, 0, 0, 0]));
            x
        }),
        ("two.sp", |w| {
            let mut x = w.side(1, 0);
            x.w.split.c0 = 3;
            x.hints.push(("two.sp", w.f.suite.com("sp", &[1, 0, 0, 0], &x.w.split.c0_mask).to_vec()));
            x
        }),
        ("two.side.bit", |w| {
            let mut x = w.side(1, 1);
            (x.w.split.side, x.w.split.all) = (1 | 3 << 24, 0);
            x
        }),
        ("two.two.bit", |w| {
            let mut x = w.side(0, 0);
            (x.w.split.two, x.w.split.all) = (1 | 3 << 23, 0);
            x
        }),
        ("two.all.range", |w| {
            let mut x = w.side(1, 1);
            (x.w.split.side, x.w.split.all) = (0, 3 ^ kinv(1 << 24));
            x
        }),
    ]
}
pub fn suites<S: Signer>() -> Vec<(Form, Vec<Attack<S>>)> {
    let all = || common().into_iter().chain(masks()).collect();
    vec![(Form::flat(4), all()), (Form::variant(8), all()), (Form::standard(3), common()), (Form { two: true, ..Form::flat(4) }, two())]
}
