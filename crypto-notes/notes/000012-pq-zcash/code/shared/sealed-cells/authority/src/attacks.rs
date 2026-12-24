//! Attacks on the wallet's circuits. Each is a witness for a false root. It must be refused, and accepted
//! once the checks that it names are deleted.
use crate::chain::*;
use crate::relation::*;
use crate::sample::*;
use crate::*;
use base::{failed, set_hints, without, Rng};
use prover::field::{kinv, kmul};
use step::{Cheat, Coins, Object, Registry};
use values::value::{Witness, OFFSET};
use values::*;

#[derive(Clone)]
pub enum Case {
    P(Witness),
    Au0(Start),
    /// the child is made by an honest chain
    Au(Plan, Step),
    J([Plan; 2], Join),
}

#[derive(Clone)]
pub struct Attack {
    pub what: &'static str,
    pub delete: Vec<&'static str>,
    pub case: Case,
    pub hints: Vec<(&'static str, Vec<u64>)>,
}

/// Checks that the others imply, given true children, so that deleting one alone admits no false root.
pub const IMPLIED: [(&str, &str); 8] = [
    ("fact.first", "another value binds both branches, which would need lk = g1 = KH_fg(g1, g2)"),
    ("fact.last", "another value binds both branches, which would need cv(u) = Z"),
    ("au.on_p", "another value forces cov = 0"),
    ("au.on_o", "another value forces the zero state"),
    ("au.cov.range", "cov is fixed by the child's PART, or is 0"),
    ("close.bit", "with close.one, another value forces mask = 0"),
    ("close.one", "two bits force mask = 0, and three act as the last"),
    ("join.cov.range", "each set is fixed by a child's PART"),
];

fn root_of(p: &Params, plan: &Plan) -> Dg {
    let start = plan.start.as_ref().map_or(Z, |w| model::au0(p, w).expect("honest start"));
    plan.steps.iter().fold(start, |r, w| model::au(p, &r, w).expect("honest step"))
}

impl Attack {
    /// The root by the integer model, if the witness meets the relation.
    pub fn model(&self, w: &Wallet) -> Option<Dg> {
        match &self.case {
            Case::P(x) => model::p(&w.value, x),
            Case::Au0(x) => model::au0(&w.auth, x),
            Case::Au(k, x) => model::au(&w.auth, &root_of(&w.auth, k), x),
            Case::J(k, x) => model::join(&[root_of(&w.auth, &k[0]), root_of(&w.auth, &k[1])], x),
        }
    }
    /// The root, if the circuit's application holds on the witness.
    pub fn apply(&self, w: &Wallet, r: &Registry) -> Option<Dg> {
        let kids: Vec<Dg> = without(&[], || match &self.case {
            Case::Au(k, _) => vec![root_of(&w.auth, k)],
            Case::J(k, _) => k.iter().map(|k| root_of(&w.auth, k)).collect(),
            _ => vec![],
        });
        set_hints(self.hints.clone());
        let o = match &self.case {
            Case::P(x) => r.apply(P, &kids, x),
            Case::Au0(x) => r.apply(AU0, &kids, x),
            Case::Au(_, x) => r.apply(AU, &kids, x),
            Case::J(_, x) => r.apply(J, &kids, x),
        };
        set_hints(vec![]);
        o
    }
    pub fn wins(&self, w: &Wallet, r: &Registry) -> bool {
        let o = self.apply(w, r);
        failed();
        o.is_some() && o != without(&[], || self.model(w))
    }
    /// The false root that the attack aims at.
    pub fn target(&self, w: &Wallet, r: &Registry) -> Dg {
        without(&self.delete, || self.apply(w, r)).expect("the attack wins after the deletion")
    }
    /// Proves the witness whether or not it holds.
    pub fn force(&self, pv: &Prover) -> Option<Object> {
        let co = Coins::default();
        let kid = |k: &Plan| pv.chain(k, PARTY, &co).expect("honest child");
        let kids: Vec<Object> = match &self.case {
            Case::Au(k, _) => vec![kid(k)],
            Case::J(k, _) => k.iter().map(kid).collect(),
            _ => vec![],
        };
        let (kids, ch) = (kids.iter().collect::<Vec<_>>(), Cheat { force: true, ..Default::default() });
        set_hints(self.hints.clone());
        let o = match &self.case {
            Case::P(x) => pv.r.step_with(P, 0, &kids, vec![], x, &co, &ch),
            Case::Au0(x) => pv.r.step_with(AU0, 0, &kids, vec![], x, &co, &ch),
            Case::Au(_, x) => pv.r.step_with(AU, RELEASE, &kids, vec![], x, &co, &ch),
            Case::J(_, x) => pv.r.step_with(J, PARTY + 1, &kids, vec![], x, &co, &ch),
        };
        set_hints(vec![]);
        failed();
        o
    }
}

/// Recomputes the tree and the fact as the circuit does once the tie named cut reads free[0] in action 0.
fn refit(p: &value::Params, g: &mut Rng, w: &mut Witness, cut: &str) {
    let su = p.suite;
    let mut leaves = vec![];
    for j in 0..2 {
        let (s, o, mut free) = (&w.input[j], &w.output[j], w.free[j]);
        let mut wire = |name: &str, x: Dg| {
            if name == cut && j == 1 {
                free = x;
            }
            if name == cut { free } else { x }
        };
        let ow = wire("spend.ow", owner_x(su, &s.nk, &s.pol));
        let pk = wire("spend.pk", address_key_x(su, &ow, &s.bl));
        let note = |ver: u64, v: u64, rho: &Dg, rcm: &Expanded, pk: &Dg| {
            su.com("cm", &kh("cm", &[&[ver, v][..], rho, &rcm.x, pk].concat()), &rcm.s)
        };
        let cm = note(wire("spend.version", Z)[0], s.v, &s.rho, &s.rcm, &pk);
        let lam = leaf(&wire("spend.cm", cm), &s.meta);
        let (nk, rcm, bl) = (wire("spend.nf.nk", s.nk.x), wire("spend.nf.rcm", s.rcm.x), wire("spend.nf.bl", s.bl.x));
        let nf = nullifier_x(su, &nk, &rcm, &bl, &wire("spend.nf.leaf", lam));
        let out = note(wire("out.version", Z)[0], o.v, &wire("out.rho", nf), &o.rcm, &o.pk);
        (w.fact.nf[j], w.fact.cm[j], w.free[j]) = (nf, out, free);
        leaves.push(lam);
    }
    let mut top = tree_node(&leaves[0], &leaves[1]);
    let (mut a, mut b) = (vec![(0, leaves[1])], vec![(1, leaves[0])]);
    for _ in 1..p.levels() {
        let s = g.dg();
        a.push((0, s));
        b.push((0, s));
        top = tree_node(&top, &s);
    }
    (w.input[0].path, w.input[1].path, w.fact.root) = (a, b, top);
    let (nf, cm) = (w.fact.nf, w.fact.cm);
    w.seal_fact(su);
    (w.fact.nf, w.fact.cm) = (nf, cm);
}

fn on_value(wl: &Wallet) -> Vec<Attack> {
    let (p, su, g) = (&wl.value, wl.value.suite, &mut Rng::new(11));
    let pols = [[g.dg(), g.dg()], [g.dg(), g.dg()], [g.dg(), g.dg()]];
    let lone = values::sample::cells(p, g, &pols[..1], 10).remove(0);
    let three = values::sample::cells(p, g, &pols, 10);
    let mut v = vec![];
    // edit, refit, edit again
    let mut add = |what, delete: &[&'static str], from: &Witness, pre: &dyn Fn(&mut Witness),
                   post: &dyn Fn(&mut Witness) -> Vec<(&'static str, Vec<u64>)>| {
        let mut w = from.clone();
        pre(&mut w);
        refit(p, &mut Rng::new(12), &mut w, delete[0]);
        let hints = post(&mut w);
        v.push(Attack { what, delete: delete.to_vec(), case: Case::P(w), hints });
    };
    let none = |_: &mut Witness| vec![];
    let (x, big, m) = (g.dg(), 1u64 << 51, values::sample::mask(g));
    let large = cv(su, 1 << 40, &m);
    add("a later cell with a free sum passes as a first cell", &["fact.kind"], &lone,
        &|w| { (w.fact.first, w.fact.out, w.e[0]) = (0, 0, OFFSET + 990); w.output[0].v += 1000 },
        &|_| vec![("fact.kind", vec![2 | 3 << 8])]);
    for (j, name) in ["gate.g1", "gate.g2"].into_iter().enumerate() {
        add("a gate above the change", &[name], &lone, &|_| (), &|w| {
            let mut q = [0, 1].map(|i| cv(su, w.e[i], &w.e_mask[i]));
            (q[j], w.free[j]) = (large, large);
            w.fact.lk = gates(&q[0], &q[1]);
            vec![]
        });
    }
    add("gates above the change", &["in.gates"], &lone, &|_| (), &|w| { w.fact.lk = gates(&large, &large); vec![] });
    add("first gate above the change", &["gate.le1"], &lone, &|w| w.e[0] = w.output[0].v + 1, &none);
    add("second gate above the change", &["gate.le2"], &lone, &|w| w.e[1] = w.output[0].v + 1, &none);
    for i in [1, 2] {
        let lk = three[i].fact.lk;
        let more = |w: &mut Witness| { w.e[0] += 50; w.output[1].v += 50 };
        add("a larger sum than the link holds", &["in.link"], &three[i], &more, &|w| { w.fact.lk = lk; vec![] });
        let sum = three[i].e[0];
        add("a link opened to another sum", &["com.tie"], &three[i], &more,
            &|w| { w.fact.lk = lk; vec![("com.g1", vec![sum, 0, 0, 0])] });
    }
    add("a second word in a later cell", &["in.out"], &three[1], &|w| w.fact.out = 5, &none);
    add("a negative entering sum", &["in.range"], &three[1], &|w| { w.e[0] = 5u64.wrapping_neg(); w.output[0].v = 10 }, &none);
    add("out above the offset", &["in.range"], &three[0],
        &|w| { w.fact.out = OFFSET + 5; w.output[0].v = 100 }, &none);
    add("a sum that passes below zero", &["balance.range"], &three[1],
        &|w| { w.e[0] = 3; w.output[0].v = 1010; w.output[1].v = 1 }, &none);
    add("a sum that passes 2^63", &["balance.range"], &three[1],
        &|w| { w.e[0] = !0 >> 1; w.output[0].v = 0 }, &none);
    for (name, what) in [("spend.ow", "another owner's note"), ("spend.pk", "another address's note"),
        ("spend.cm", "any commitment in the tree"), ("spend.version", "a note of another version"),
        ("spend.nf.leaf", "a second nullifier, from another leaf"), ("spend.nf.nk", "a second nullifier, from another nk"),
        ("spend.nf.rcm", "a second nullifier, from another rcm"), ("spend.nf.bl", "a second nullifier, from another bl"),
        ("out.version", "an output of another version"), ("out.rho", "an output with a chosen rho")] {
        add(what, &[name], &lone, &|w| w.free[0] = x, &none);
    }
    for j in 0..2 {
        add("a chosen nullifier", &["spend.nf"], &lone, &|_| (), &|w| {
            let o = &w.output[j];
            (w.fact.nf[j], w.fact.cm[j]) = (x, commitment_x(su, o.v, &x, &o.rcm, &o.pk));
            vec![]
        });
        add("an input of 2^51", &["spend.v"], &lone,
            &|w| { w.input[j].v = big; w.output[j].v += big - 1000 - 500 * (1 - j as u64); w.output[1 - j].v += 500 * (1 - j as u64) }, &none);
        add("a mint of 2^51", &["spend.amt"], &lone, &|w| {
            (w.input[j].v, w.input[j].meta) = (0, Meta::mint(big, 1, 0));
            w.output[j].v += big - 1000 - 500 * (1 - j as u64);
            w.output[1 - j].v += 500 * (1 - j as u64)
        }, &none);
        add("a leaf of mode 2", &["spend.mode"], &lone,
            &|w| { (w.input[j].v, w.input[j].meta.mode) = (0, 2); w.output[0].v -= 1000; w.input[j].meta.amt = 0 }, &none);
        add("a mint with a hidden value", &["spend.mint.v"], &lone, &|w| w.input[j].meta = Meta::mint(1000, 1, 0), &none);
        add("a deduction above the value", &["spend.amt.le"], &lone,
            &|w| { w.input[j].meta.amt = 1005; w.output[0].v -= 1005 }, &none);
        add("a note outside the tree", &["member"], &lone, &|_| (), &|w| { w.input[j].path[3].1 = x; vec![] });
        add("a path that drops the note", &["path.bit"], &lone, &|_| (), &|w| {
            let (top, lam) = (p.levels() - 1, w.input[j].leaf(su));
            let left = base::climb(lam, &w.input[j].path[..top].to_vec());
            w.input[j].path[3].1 = x;
            w.input[j].path[top].0 = 2;
            vec![("path.left", left.to_vec())]
        });
        let more = |w: &mut Witness| commitment_x(su, w.output[j].v + 9, &w.fact.nf[j], &w.output[j].rcm, &w.output[j].pk);
        add("an output worth more than is counted", &["out.cm"], &lone, &|_| (), &|w| { w.fact.cm[j] = more(w); vec![] });
        add("an output opened to another value", &["com.tie"], &lone, &|_| (), &|w| {
            w.fact.cm[j] = more(w);
            let o = &w.output[j];
            let inner = kh("cm", &[&[0, o.v + 9][..], &w.fact.nf[j], &o.rcm.x, &o.pk].concat());
            vec![(["com.out0", "com.out1"][j], inner.to_vec())]
        });
        add("a negative output", &["out.v"], &three[1],
            &|w| { w.output[1 - j].v += w.output[j].v + 7; w.output[j].v = 7u64.wrapping_neg() }, &none);
        add("rk names another policy", &[["rk.pol0", "rk.pol1"][j]], &lone, &|_| (), &|w| {
            let mut q = [w.input[0].pol, w.input[1].pol];
            (q[j], w.free[j]) = (x, x);
            w.fact.rk = policy_commitment(su, &q[0], &q[1], &w.rk_mask);
            vec![]
        });
    }
    let other = |w: &mut Witness| w.fact.rk = policy_commitment(su, &x, &x, &w.rk_mask);
    add("rk names other policies", &["rk.open"], &lone, &|_| (), &|w| { other(w); vec![] });
    add("rk opened to other policies", &["com.tie"], &lone, &|_| (),
        &|w| { other(w); vec![("com.rk", kh("rk", &[x, x].concat()).to_vec())] });
    add("value from nothing", &["end.sum"], &lone, &|w| w.output[1].v += 1, &none);
    add("value from nothing, in a last cell", &["end.sum"], &three[2], &|w| w.output[1].v += 1, &none);
    add("a link after the last cell", &["end.zero"], &lone, &|_| (), &|w| { w.fact.lk_next = x; vec![] });
    for i in [0, 1] {
        let more = |w: &mut Witness| w.fact.lk_next = cv(su, w.sum_out() + 50, &w.next_mask);
        add("a larger sum handed on", &["end.link"], &three[i], &|_| (), &|w| { more(w); vec![] });
        add("the next link opened to another sum", &["com.tie"], &three[i], &|_| (),
            &|w| { more(w); vec![("com.next", vec![w.sum_out() + 50, 0, 0, 0])] });
    }
    v
}

fn scaled(x: u64, d: &Dg) -> Dg {
    d.map(|w| kmul(x, w))
}

fn on_authority(wl: &Wallet) -> Vec<Attack> {
    let (p, su, g) = (&wl.auth, wl.auth.suite, &mut Rng::new(21));
    // the victim, a 2-of-3 and a 3-of-3 account with leaked keys, and the attacker
    let [v, q, q3, a] = [(1, 1), (2, 3), (3, 3), (1, 4)].map(|(t, n)| Account::new(p, g, t, n));
    let (m, m2, mask) = ([g.dg(), g.dg(), g.dg()], [g.dg(), g.dg(), g.dg()], values::sample::mask(g));
    let null = Plan { start: None, steps: vec![] };
    let subject = |m: &[Dg; 3], pols: &[Dg]| Subject {
        m: *m, rk: pols.iter().map(|x| policy_commitment(su, x, x, &mask)).collect(), ..Default::default() };
    let seat = |x: &Account, i: usize, new: bool, msg: &Dg| Seat::signed(&x.policy, i, new, msg, &x.sign(p, i, msg));
    let start = |msg: &Dg, s: Vec<Seat>| Start {
        msg: *msg, seats: std::array::from_fn(|i| s.get(i).cloned().unwrap_or_else(|| Seat::idle(p))), keep: 1 };
    let from = |s: Start| Plan { start: Some(s), steps: vec![] };
    let tally = |need, last, ak: &[Dg]| Tally { need, last, ak: std::array::from_fn(|i| *ak.get(i).unwrap_or(&Z)) };
    // a step that closes the cells under class 0, every policy picked at the place at
    let closing = |s: &Subject, cells: u64, at: u64, seat: Seat| Step {
        msg: message(&s.m[0], cells), seat, close: [1, 0, 0], mask: (0..32).map(|i| cells >> i & 1).collect(),
        replace: [0, 1, 2].map(|j| (j + 1 > at) as u64),
        open: vec![Opening { pick: [[at & 1, at >> 1]; 2], mask, ..Default::default() }; 32], ..idle(p, s, 0, &Z) };
    let reading = |w: Step, st: Tally| Step { on_o: 1, p: Z, o: ok(&st, &w.msg), state: st, ..w };
    let honest = |s: &Subject, x: &Account, who: &[usize], cells: &[usize]| {
        let open = cells.iter().map(|i| CellOpening { cell: *i, pol: [x.pol(); 2], mask, pad: [0; 15] }).collect();
        let mut k = Masked { class: 0, quorums: vec![], cells: open };
        k.quorums = vec![x.quorum(p, who, &k.message(s))];
        plan(p, s, &[k])
    };
    let mut out = vec![];
    let mut add = |what, delete: &[&'static str], case, hints: Vec<(&'static str, Vec<u64>)>| {
        out.push(Attack { what, delete: delete.to_vec(), case, hints })
    };
    let (sv, sq, s3) = (subject(&m, &[v.pol()]), subject(&m, &[q.pol()]), subject(&m, &[q3.pol()]));
    let msg = message(&m[0], 1);
    let other = message(&m2[0], 1);
    let victim = seat(&v, 0, true, &other);
    let thief = seat(&a, 0, true, &msg);
    let steal = |s: Seat| Case::Au(null.clone(), closing(&sv, 1, 0, s));
    let begin = |s: Seat| Case::Au0(start(&msg, vec![s]));

    // the Signer, in Au and in Au0
    for place in [&steal as &dyn Fn(Seat) -> Case, &begin] {
        add("no signature", &["sig.check"], place(Seat { msg, sig: thief.sig.clone(), ..victim.clone() }), vec![]);
        add("a signature on another message", &["signer.msg"], place(victim.clone()), vec![]);
        add("a signature under another key", &["signer.kd"],
            place(Seat { kd: thief.kd, msg, sig: thief.sig.clone(), free: victim.kd, ..victim.clone() }), vec![]);
        let stranger = Seat { t: 1, kr: victim.kr, mask: victim.mask, ..thief.clone() };
        add("a key outside the policy", &["signer.path"], place(stranger.clone()), vec![]);
        let top = &v.policy.tree.0[3];
        add("a path that drops the key", &["signer.idx"],
            place(Seat { raw: Some((kinv(5), [top[0], top[1]])), ..stranger }), vec![]);
    }
    let inner = kh("pol", &[&[p.alg, 1][..], &victim.kr].concat());
    add("a policy opened to another tree", &["com.tie"], steal(Seat { mask: victim.mask, ..thief.clone() }),
        vec![("com.pol", inner.to_vec())]);
    let foreign = policy(su, 2, 1, &thief.kr, &thief.mask);
    add("a policy of another algorithm", &["signer.alg"],
        Case::Au(null.clone(), closing(&subject(&m, &[foreign]), 1, 0, Seat { free: [2; 4], ..thief.clone() })), vec![]);
    add("a threshold that spills into the next field", &["signer.t"], begin(Seat { t: 257, ..thief.clone() }), vec![]);
    add("a threshold of zero", &["signer.need.some"], begin(Seat { t: 0, ..thief.clone() }), vec![]);
    add("one signature too many", &["signer.need.some"],
        Case::Au0(start(&msg, vec![thief.clone(), seat(&a, 1, false, &msg)])), vec![]);
    add("a multiple of a policy counts as satisfied", &["signer.new"],
        Case::Au0(start(&msg, vec![thief.clone(), Seat { new: 2, ..seat(&a, 3, true, &msg) }])), vec![]);
    let one = start(&msg, vec![seat(&q, 0, true, &msg)]);
    let half = tally(1, 1, &[q.pol()]);
    let after_one = |w: Step| Case::Au(from(one.clone()), reading(w, half));
    add("one member counted twice", &["signer.order"], after_one(closing(&sq, 1, 0, seat(&q, 0, false, &msg))), vec![]);
    add("one member counted twice in Au0", &["signer.order"],
        Case::Au0(start(&msg, vec![seat(&q, 1, true, &msg), seat(&q, 1, false, &msg)])), vec![]);
    add("an unfinished quorum is put aside", &["signer.need.zero"], after_one(closing(&sq, 1, 1, thief.clone())), vec![]);
    add("a stranger finishes the quorum", &["signer.same"],
        after_one(closing(&sq, 1, 0, seat(&a, 2, false, &msg))), vec![]);
    add("one signature counts for two", &["signer.act"],
        Case::Au(from(start(&msg, vec![seat(&q3, 0, true, &msg)])),
            reading(closing(&s3, 1, 0, Seat { act: 2, ..seat(&q3, 1, false, &msg) }), tally(2, 1, &[q3.pol()]))), vec![]);

    // Au0's root
    let mut w = start(&msg, vec![thief.clone()]);
    w.seats[0].free = sv.part(1);
    add("a finished part from nowhere", &["au0.left"], Case::Au0(w), vec![]);
    add("a multiple of the root", &["au0.keep"], Case::Au0(Start { keep: 2, ..start(&msg, vec![thief.clone()]) }), vec![]);

    // reading the child
    let idle_close = |s: &Subject| closing(s, 1, 0, Seat::idle(p));
    let done = tally(0, 1, &[v.pol()]);
    let mine = start(&msg, vec![thief.clone()]);
    let mine_ok = ok(&tally(0, 1, &[a.pol()]), &msg);
    add("a count that no child made", &["au.child"], Case::Au(null.clone(), reading(idle_close(&sv), done)), vec![]);
    add("a part that no child made", &["au.child"], Case::Au(null.clone(), idle(p, &sv, 1, &Z)), vec![]);
    add("another count than the child's", &["au.ok"],
        Case::Au(from(mine.clone()), Step { o: mine_ok, ..reading(idle_close(&sv), done) }), vec![]);
    add("a count without a child", &["au.state.zero"],
        Case::Au(null.clone(), Step { state: done, ..idle_close(&sv) }), vec![]);
    add("another part than the child's", &["au.part"],
        Case::Au(from(mine.clone()), Step { p: Z, ..idle(p, &sv, 1, &mine_ok) }), vec![]);
    add("a part without a child", &["au.cov.zero"], Case::Au(null.clone(), Step { on_p: 0, ..idle(p, &sv, 1, &Z) }), vec![]);
    let (old, sa) = (subject(&m2, &[v.pol()]), subject(&m, &[a.pol()]));
    add("a part of another transaction", &["au.part.m"], Case::Au(honest(&old, &v, &[0], &[0]),
        Step { p: old.part(1), free: classes(&m2), ..idle(p, &sv, 1, &Z) }), vec![]);
    add("a part for other cells", &["au.part.r"], Case::Au(honest(&sa, &a, &[0], &[0]),
        Step { p: sa.part(1), free: sa.r(), ..idle(p, &sv, 1, &Z) }), vec![]);
    let half_ok = ok(&half, &msg);
    add("need is read as part of last", &["au.last.range"], Case::Au(from(one.clone()),
        Step { o: half_ok, ..reading(idle_close(&sq), tally(0, 1 ^ kinv(256), &[q.pol()])) }), vec![]);
    let again = Step { msg, seat: seat(&q, 0, false, &msg), keep: 1, ..idle(p, &sq, 0, &Z) };
    add("last is read as part of need", &["au.need.range"], Case::Au(from(one.clone()),
        Step { o: half_ok, ..reading(again, tally(257, 0, &[q.pol()])) }), vec![]);

    // closing
    add("an unfinished quorum closes", &["close.need"], after_one(idle_close(&sq)), vec![]);
    add("cells are added without closing", &["close.mask.zero"],
        after_one(Step { close: [0; 3], ..idle_close(&sq) }), vec![]);
    let two = subject(&m, &[a.pol(), v.pol()]);
    let mut w = closing(&two, 3, 0, seat(&a, 0, true, &message(&m[0], 3)));
    (w.mask[0], w.mask[1]) = (3, 0);
    add("one selector stands for two cells", &["close.mask.bit"], Case::Au(null.clone(), w), vec![]);
    for k in 0..3 {
        let mut w = Step { msg: other, ..closing(&sv, 1, 0, victim.clone()) };
        w.close = [0, 1, 2].map(|i| (i == k) as u64);
        add("an approval of another message", &["close.msg"], Case::Au(null.clone(), w.clone()), vec![]);
        add("an approval of another transaction", &["close.msg.m"], Case::Au(null.clone(), Step { free: m2[0], ..w }), vec![]);
    }
    let v2 = Account::new(p, g, 1, 1);
    let both = subject(&m, &[v2.pol(), v2.pol()]);
    add("an approval of fewer cells", &["close.msg.mask"], Case::Au(null.clone(),
        Step { msg, free: [1, 0, 0, 0], ..closing(&both, 3, 0, seat(&v2, 0, true, &msg)) }), vec![]);
    add("the zero policy needs no signature", &["close.nonzero"],
        Case::Au(null.clone(), idle_close(&subject(&m, &[Z]))), vec![]);
    let twice = scaled(2, &a.pol());
    let mut w = closing(&subject(&m, &[twice]), 1, 1, thief.clone());
    w.replace[0] = 2;
    add("a multiple of a policy is put in the list", &["close.replace.bit"], Case::Au(null.clone(), w), vec![]);
    let mix: Dg = std::array::from_fn(|i| a.pol()[i] ^ kmul(2, a.pol()[i] ^ q.pol()[i]));
    let full = start(&msg, vec![seat(&q, 0, true, &msg), seat(&q, 1, false, &msg)]);
    let mut w = reading(closing(&subject(&m, &[mix]), 1, 1, thief.clone()), tally(0, 2, &[q.pol()]));
    w.open.iter_mut().for_each(|o| o.pick = [[0, 0]; 2]);
    (w.open[0].pick, w.open[0].raw) = ([[2, 0]; 2], Some([mix; 2]));
    (w.replace[1], w.replace[2]) = (1, 1);
    // with both places above replaced by the first, the pick is a + 2 (a + q)
    add("a mixture of two policies is picked", &["close.pick.bit"], Case::Au(from(full), w), vec![]);
    let mut w = closing(&sv, 1, 0, thief.clone());
    add("the cell's rk is not opened", &["close.rk"], Case::Au(null.clone(), w.clone()), vec![]);
    add("rk opened to another policy", &["com.tie"], Case::Au(null.clone(), w.clone()),
        vec![("com.rk", kh("rk", &[v.pol(); 2].concat()).to_vec())]);
    w.open[0].raw = Some([v.pol(); 2]);
    add("a policy that did not sign", &["close.pick"], Case::Au(null.clone(), w), vec![]);

    // output
    let three = subject(&m, &[a.pol(); 3]);
    let w = closing(&three, 6, 0, seat(&a, 0, true, &message(&m[0], 6)));
    add("masks that overlap", &["out.disjoint"],
        Case::Au(honest(&three, &a, &[0], &[0, 1]), Step { on_p: 1, p: three.part(3), cov: 3, ..w }), vec![]);
    let w = closing(&old, 1, 0, victim.clone());
    add("the part is given to another transaction", &["out.m"],
        Case::Au(null.clone(), Step { free: classes(&m), ..w }), vec![]);
    let w = closing(&sa, 1, 0, thief.clone());
    add("the part is given to other cells", &["out.r"], Case::Au(null.clone(), Step { free: sv.r(), ..w.clone() }), vec![]);
    add("a multiple of the count", &["out.keep"], Case::Au(null.clone(), Step { keep: 2, ..w }), vec![]);

    // J
    let pair = |s: &Subject, t: &Subject, x: &Account| [honest(s, &a, &[0], &[0]), honest(t, x, &[0], &[1])];
    let j = |s: &Subject, cov: [u64; 2], free: Dg| Join { m: classes(&s.m), r: s.r(), cov, o: [Z; 2], free };
    let (aa, two_old) = (subject(&m, &[a.pol(); 2]), subject(&m2, &[a.pol(), v.pol()]));
    add("a part of another transaction is joined", &["join.m"],
        Case::J(pair(&two, &two_old, &v), j(&two, [1, 2], classes(&m2))), vec![]);
    add("a part for other cells is joined", &["join.r"], Case::J(pair(&two, &aa, &a), j(&two, [1, 2], aa.r())), vec![]);
    add("a part grows in the join", &["join.child"], Case::J(pair(&aa, &aa, &a), j(&aa, [1, 6], Z)), vec![]);
    add("parts that overlap", &["join.disjoint"],
        Case::J([honest(&three, &a, &[0], &[0, 1]), honest(&three, &a, &[0], &[1, 2])], j(&three, [3, 6], Z)), vec![]);
    add("the join is given to another transaction", &["join.out.m"],
        Case::J(pair(&aa, &aa, &a), j(&aa, [1, 2], classes(&m2))), vec![]);
    add("the join is given to other cells", &["join.out.r"], Case::J(pair(&aa, &aa, &a), j(&aa, [1, 2], two.r())), vec![]);
    add("a count from nowhere", &["join.right"], Case::J(pair(&aa, &aa, &a), j(&aa, [1, 2], ok(&done, &msg))), vec![]);
    out
}

pub fn all(w: &Wallet) -> Vec<Attack> {
    [on_value(w), on_authority(w)].concat()
}
