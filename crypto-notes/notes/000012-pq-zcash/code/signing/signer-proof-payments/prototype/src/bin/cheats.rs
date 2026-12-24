//! cheats DIR [ideal]: a prover that is forced to cheat. Each attempt breaks one rule, is refused, and is then repeated on
//! circuits laid out without that rule. With ideal, steps are only evaluated (see ideal.rs), which names the rules that fail.
use key_proof::field::E;
use key_proof::forge::*;
use key_proof::prove::{prove_tampered, Table};
use key_proof::text::Check as C;
use key_proof::{joint, signer, verify};
use ledger::chain::{Anchor, Chain};
use ledger::keys::{Account, Label, Policy};
use ledger::stamp::{NoLifts, Node, Prover};
use ledger::witness::{Book, Kid, Vars, Witness};
use ledger::{Rng, W, Z};
use signer_proof::{device, host::*, ideal::Ideal, registry::*, statement::*, validator::*, witness::*, world::*, Setting};

type Edit<'a> = Box<dyn FnOnce(&mut Witness) + 'a>;

/// Forces every step once an edit has been applied to a witness.
struct Forcing<'a, P> {
    p: P,
    edit: Option<Edit<'a>>,
    on: bool,
}
impl<P: Check> Prover for Forcing<'_, P> {
    type Object = P::Object;
    fn step(&mut self, children: &[&P::Object], wit: &Witness) -> P::Object {
        let mut w = wit.clone();
        if let Some(e) = self.edit.take() {
            e(&mut w);
            self.on = true;
        }
        if self.on {
            self.p.forced(children, &w)
        } else {
            self.p.step(children, &w)
        }
    }
    fn bytes(&self, o: &P::Object) -> Vec<u8> {
        self.p.bytes(o)
    }
}
type H<'a, P> = Host<'a, Forcing<'a, P>>;

fn app(w: &mut Witness) -> &mut Vars {
    &mut w.parts.iter_mut().find(|p| p.0 == "app").unwrap().1
}

/// The attacker holds plans with all their openings, the key of seat 0 of the shared account, and a key of its own.
struct World {
    chain: Chain,
    /// plans of a single device: one whose seat is linked and one whose approval must be inlined
    linked: File,
    wary: File,
    /// the device's approval of the linked plan, and of no other
    approved: KeyProof,
    /// a plan of a 2-of-3 account with the approval of seat 0, and a plan of an account with threshold 0
    shared: File,
    first: KeyProof,
    open: File,
}

fn world(s: &Setting) -> World {
    let rng = &mut Rng::seeded(4);
    let (mut a, mut b) = (Wallet::single(s, 1, Kind::Single { wary: false }), Wallet::shared(s, 2, 2, 3));
    let mut c = Wallet::single(s, 3, Kind::Single { wary: true });
    c.account = Account::new(&s.net, 0, c.account.policy.seats.clone(), c.account.vr);
    c.addr = c.account.address(&s.net, &Z);
    let chain = genesis(s, rng, &mut [&mut a, &mut b, &mut c], 2);
    let mut linked = a.plan(s, rng, Z, 2, 60);
    let approved = a.approve(s, rng, &mut linked, 0).1;
    a.kind = Kind::Single { wary: true };
    let mut shared = b.plan(s, rng, Z, 2, 60);
    let first = b.approve(s, rng, &mut shared, 0).1;
    World { linked, approved, wary: a.plan(s, rng, Z, 2, 60), shared, first, open: c.plan(s, rng, Z, 2, 60), chain }
}

/// a key proof on f under the attacker's own key, with that key and its blinder
fn own(s: &Setting, f: W) -> (KeyProof, W, W) {
    let id = device::name(Label::Single(0));
    let (u, bytes) =
        signer::sign(&s.fmt, &[7; 4], &id, &signer::Input { alpha: [8; 4], omega: Z, f, code: Z, noise: Z }).unwrap();
    (KeyProof { f, u, bytes }, signer::public(&s.fmt.chain, &[7; 4], &id), [8; 4])
}

struct Attempt<'a, P: Check> {
    s: &'a Setting,
    w: &'a World,
    h: H<'a, P>,
    a: Anchor,
    /// the value step of each plan
    value: Vec<Node<P::Object>>,
}

impl<'a, P: Check> Attempt<'a, P> {
    fn new(s: &'a Setting, w: &'a World, p: P) -> Self {
        let mut h = Host::new(s, Forcing { p, edit: None, on: false });
        let value = [&w.linked, &w.wary, &w.shared, &w.open].map(|f| h.value(&w.chain, f, 2, 3).unwrap().2.remove(0).node).into();
        Attempt { s, w, h, a: w.chain.anchors[2], value }
    }
    fn file(&self, i: usize) -> &'a File {
        [&self.w.linked, &self.w.wary, &self.w.shared, &self.w.open][i]
    }
    /// a link on plan i with no approval, which outputs the link word
    fn bare(&self, i: usize) -> Link<'a> {
        let (s, file) = (self.s, self.file(i));
        let leaves = vec![(self.value[i].y, Some(Opening::new(s, &file.plan, 0)))];
        Link {
            policy: &file.account.policy,
            f: file.f(s),
            u: file.u(s),
            c: 1,
            start: Start::Fresh,
            inlined: vec![],
            linked: None,
            leaves,
            replace: false,
            keep: false,
        }
    }
    fn edit(&mut self, e: impl FnOnce(&mut Witness) + 'a) {
        self.h.steps.prover.edit = Some(Box::new(e));
    }
    fn done(&mut self, ok: bool) -> bool {
        self.h.steps.prover.on = false;
        ok
    }
    /// Forces the link, and asks a validator to admit plan i at this fee and anchor with the rider.
    fn ride(
        &mut self,
        i: usize,
        on: &Node<P::Object>,
        l: &Link,
        rider: &KeyProof,
        fee: u64,
        e: impl FnOnce(&mut Witness) + 'a,
    ) -> bool {
        let (kid, a) = (Kid { y: on.y, anchor: on.anchor, lift: None }, self.a);
        self.edit(e);
        let node = self.h.link(&a, &kid, on, l).unwrap();
        let v = Version {
            payment: Payment { body: self.file(i).plan.body(&self.s.net, 0, fee), u: l.u },
            node,
            rider: rider.clone(),
        };
        let ok = admit(self.s, &self.h.steps.prover.p, &v.payment.body, &a.word, &riding_evidence(&self.h.steps.prover, &v));
        self.done(ok)
    }
    /// The same on the plan's value step, with the dummy riding.
    fn steal(&mut self, i: usize, l: &Link, e: impl FnOnce(&mut Witness) + 'a) -> bool {
        let dummy = self.file(i).dummy(self.s, Z, &[]).unwrap();
        self.ride(i, &self.value[i].clone(), l, &dummy, 3, e)
    }
    fn passes(&mut self, n: &Node<P::Object>) -> bool {
        let p = &self.h.steps.prover.p;
        let ok = p.check(n.id, &self.s.net.item(&n.y, &n.anchor), &p.bytes(&n.object));
        self.done(ok)
    }
    /// the tally of the shared plan after seat 0
    fn tally(&mut self) -> Node<P::Object> {
        let st = Stage { node: self.value[2].clone(), first: 0, values: vec![self.value[2].y], start: Start::Fresh };
        self.h.count(&self.w.shared, &self.a.clone(), st, &[(0, &self.w.first)]).unwrap().node
    }

    /// Attempts on a rule of the link, by name and verdict.
    fn link_rule(&mut self, rule: u64) -> Vec<(&'static str, bool)> {
        let (s, w, h) = (self.s, self.w, At::HEAD);
        let (bare, seat) = (self.bare(1), At::seat(0));
        let fin = s.fin(&bare.policy.avk(&s.net), &s.v(&bare.u, &bare.f, 1));
        let (mine, y, alpha) = own(s, bare.f);
        let one = (0, w.shared.blinder(s, 0), &w.first);
        let honest = Link { linked: Some((0, w.linked.blinder(s, 0))), ..self.bare(0) };
        let value = self.value[0].clone();
        match rule {
            0 | 1 => {
                // a value step under an older anchor, with a false lift or with none
                self.a = w.chain.anchors[4];
                let ok = self.ride(0, &value, &honest, &w.approved, 3, move |x| app(x).b(5, rule == 0));
                self.a = w.chain.anchors[2];
                vec![(["a false lift", "another anchor without a lift"][rule as usize], ok)]
            }
            2 | 3 => {
                let e = move |x: &mut Witness| {
                    app(x).b(h + 2, true);
                    app(x).w(At::PICK, fin);
                    app(x).b(At::PICK + 6, rule == 3);
                };
                vec![(["fin picked by no path", "fin picked by a false path"][rule as usize - 2], self.steal(1, &bare, e))]
            }
            14 => {
                let body = w.linked.plan.body(&s.net, 0, 1);
                let d = body.vpub(&s.net, 0).digest(&s.net);
                let out = s.net.item(&s.word(&mut Book::default(), &Payment { body, u: honest.u }), &self.a.word);
                let e = move |x: &mut Witness| {
                    app(x).w(At::leaf(0), d);
                    x.out = out;
                };
                vec![("a value word that was not proved", self.ride(0, &value, &honest, &w.approved, 1, e))]
            }
            23 | 31 => {
                // one approval more than the tally needs
                let policy = Policy { t: 1, seats: vec![(Z, y), ([1; 4], y)], hv: Z };
                let more = (1, alpha, &mine);
                let (inlined, linked) =
                    if rule == 23 { (vec![(0, alpha, &mine), more], None) } else { (vec![more], Some((0, alpha))) };
                let l = Link { policy: &policy, u: mine.u, inlined, linked, leaves: vec![(value.y, None)], keep: true, ..bare };
                self.edit(|_| ());
                let n = self.h.link(&self.a.clone(), &Kid { y: value.y, anchor: value.anchor, lift: None }, &value, &l).unwrap();
                vec![("a count below zero (no theft)", self.passes(&n))]
            }
            22 => vec![(
                "an outsider's key inlined",
                self.steal(1, &Link { inlined: vec![(0, alpha, &mine)], ..bare }, move |x| app(x).w(seat, y)),
            )],
            30 => {
                let l = Link { u: mine.u, linked: Some((0, alpha)), ..bare };
                vec![(
                    "an outsider's key linked",
                    self.ride(1, &self.value[1].clone(), &l, &mine, 3, move |x| app(x).w(At::seat(LINK_SLOTS), y)),
                )]
            }
            21 | 24 => {
                let (tally, again) = (self.tally(), Link { start: Start::Resume(1, 1), inlined: vec![one], ..self.bare(2) });
                let dummy = w.shared.dummy(s, Z, &[]).unwrap();
                if rule == 21 {
                    return vec![(
                        "a seat dropped from the tally",
                        self.ride(2, &tally, &again, &dummy, 3, move |x| app(x).b(h + 5, false)),
                    )];
                }
                let twice = self.steal(2, &Link { inlined: vec![one, one], ..self.bare(2) }, |_| ());
                vec![
                    ("a seat twice in one step", twice),
                    ("a seat again in the next step", self.ride(2, &tally, &again, &dummy, 3, |_| ())),
                ]
            }
            32 => {
                let l = Link { u: w.first.u, inlined: vec![one], linked: Some((0, one.1)), ..self.bare(2) };
                vec![("a seat inlined and linked", self.ride(2, &self.value[2].clone(), &l, &w.first, 3, |_| ()))]
            }
            20 => {
                let none = self.steal(1, &bare, move |x| [h, h + 3].into_iter().for_each(|i| app(x).b(i, true)));
                let (tally, dummy) = (self.tally(), w.shared.dummy(s, Z, &[]).unwrap());
                let e = move |x: &mut Witness| {
                    app(x).n(h, 0);
                    app(x).b(h + 3, true);
                };
                vec![
                    ("a tally that no step made", none),
                    (
                        "a tally read as lower",
                        self.ride(2, &tally, &Link { start: Start::Resume(1, 1), ..self.bare(2) }, &dummy, 3, e),
                    ),
                ]
            }
            27 => {
                let close = move |x: &mut Witness| app(x).b(h + 3, true);
                let (none, open) = (self.steal(1, &bare, close), self.steal(3, &self.bare(3), close));
                let short = self.steal(2, &Link { inlined: vec![one], ..self.bare(2) }, close);
                vec![
                    ("closing with no approval", none),
                    ("closing with none at threshold 0", open),
                    ("closing with one of two", short),
                ]
            }
            28 => vec![("done without fin", self.steal(1, &bare, move |x| app(x).b(h + 2, true)))],
            25 => {
                let other = self.steal(1, &Link { inlined: vec![(0, alpha, &mine)], ..bare.clone() }, |_| ());
                let l = Link { inlined: vec![(0, w.linked.blinder(s, 0), &w.approved)], ..bare };
                vec![
                    ("an outsider's key proof counted for a seat", other),
                    ("an approval of another payment", self.steal(1, &l, |_| ())),
                ]
            }
            26 => vec![("a dummy key passed off as linked", self.steal(1, &Link { linked: Some((0, alpha)), ..bare }, |_| ()))],
            _ => vec![("a link word before closing", self.steal(1, &bare, |_| ()))],
        }
    }

    fn slots(&self, n: usize) -> Vec<verify::Parsed> {
        let k = &self.h.filler;
        (0..n).map(|_| verify::parse(&self.s.fmt, &k.f, &k.u, &k.bytes).unwrap()).collect()
    }
    /// Attempts on a class of tests of Chk.
    fn chk_rule(&mut self, class: fn(usize) -> C) -> Vec<(&'static str, bool)> {
        let (s, w, a, mut out) = (self.s, self.w, self.a, vec![]);
        let fmt = &s.fmt;
        for how in Forgery::ALL.into_iter().filter(|x| x.stopped_by(0) == class(0)) {
            // a forged approval in the link, and a forged rider for an early link in each slot of the merger
            let alpha = w.wary.blinder(s, 0);
            let fake = KeyProof {
                f: w.wary.f(s),
                u: signer::blind(&fmt.chain, &alpha, &w.wary.account.policy.seats[0].1),
                bytes: self.h.filler.bytes.clone(),
            };
            let v = forge(fmt, how, &fake.f, &fake.u, 1, self.slots(LINK_SLOTS), 0);
            out.push((
                "a forged approval in the link",
                self.steal(1, &Link { inlined: vec![(0, alpha, &fake)], ..self.bare(1) }, |x| x.sigs[0] = v),
            ));
            let st = Stage { node: self.value[0].clone(), first: 0, values: vec![self.value[0].y], start: Start::Fresh };
            let payment = Payment { body: w.linked.plan.body(&s.net, 0, 3), u: w.linked.u(s) };
            let node = self.h.finish(&w.linked, &payment.body, &a, vec![st], &[]).unwrap();
            let early = Version { node, rider: KeyProof { bytes: fake.bytes.clone(), ..w.approved.clone() }, payment };
            for slot in 0..MERGER_SLOTS {
                let (f, u) = (early.rider.f, early.rider.u);
                let v = forge(fmt, how, &f, &u, slot as u64, self.slots(MERGER_SLOTS), slot);
                let filler = (self.h.filler.f, self.h.filler.u);
                self.edit(move |x| {
                    let list = &mut x.parts[0].1;
                    for (i, k) in [(0, filler), (slot, (f, u))] {
                        list.w(1 + 2 * i, k.0);
                        list.w(2 + 2 * i, k.1);
                        list.b(1 + 2 * i, k.1 == u);
                    }
                    x.sigs[0] = v;
                });
                let m = self.h.gather(&NoLifts, &a, &[&early]).unwrap();
                let p = &self.h.steps.prover;
                let ok = accept(s, &p.p, std::slice::from_ref(&early.payment.body), &a.word, false, &merged_evidence(p, &m));
                out.push(("a forged rider in the merger", self.done(ok)));
            }
        }
        // a prover that knows its key changes a message or skips the ground bits; a merger skips those of the joint run
        let x = fmt.program.trace(&fmt.chain, &[[1; 4], [2; 4]], &[3; 4]);
        let (table, u, n): (_, W, _) =
            (Table::new(fmt, &x, &[[4; 4], [5; 4]], &Z), x[348..352].try_into().unwrap(), fmt.shape.messages().len());
        for j in 0..n {
            let lazy = class(0) == C::Grinding(0);
            if lazy || class(0) == if j == 0 || j == n - 1 { C::Cap(0) } else { C::Sum(0) } {
                let mut tamper = |k: usize, m: &mut Vec<E>| {
                    m[0] += if k == j && !lazy { E::ONE } else { E::ZERO };
                    k == j && lazy
                };
                let k = KeyProof { f: Z, u, bytes: prove_tampered(fmt, &x, &Z, &table, &mut tamper).unwrap() };
                let filler = self.h.filler.clone();
                let listed: Vec<&KeyProof> =
                    (0..MERGER_SLOTS).map(|i| if i == j % MERGER_SLOTS { &k } else { &filler }).collect();
                self.edit(|_| ());
                let node = self.h.merger(&listed).unwrap();
                out.push((if lazy { "a message without its ground bits" } else { "a changed message" }, self.passes(&node)));
            }
        }
        for j in 0..if class(0) == C::JointGrinding { fmt.shape.joint_messages().len() } else { 0 } {
            let (slots, four) = (self.slots(MERGER_SLOTS), self.slots(LINK_SLOTS));
            let lazy =
                |p: &[verify::Parsed]| joint::assignment(p, &joint::advice_tampered(fmt, p, &mut |c, _| c.len() == j).unwrap());
            let (ten, four) = (lazy(&slots), lazy(&four));
            self.edit(|x| x.sigs[0] = ten);
            let node = self.h.merger(&[]).unwrap();
            out.push(("a joint message without its ground bits, merger", self.passes(&node)));
            self.edit(|x| x.sigs[0] = four);
            let node = self.h.pass(&NoLifts, &a, &self.value[0].clone(), self.value[0].y).unwrap();
            out.push(("a joint message without its ground bits, link", self.passes(&node)));
        }
        out
    }
    fn run(&mut self, rule: Rule) -> Vec<(&'static str, bool)> {
        match rule {
            Rule::Link(r) => self.link_rule(r),
            _ => self.chk_rule(CLASSES.into_iter().find(|c| Rule::Chk(c(0)) == rule).unwrap()),
        }
    }
}

const CLASSES: [fn(usize) -> C; 7] = [C::Sum, C::Columns, C::Cap, C::Weights, C::Roots, C::Grinding, |_| C::JointGrinding];

fn main() {
    let (a, s): (Vec<String>, _) = (std::env::args().collect(), &Setting::test());
    if a.len() < 2 {
        eprintln!("usage: cheats DIR [ideal]");
        std::process::exit(2);
    }
    let (dir, w) = (&a[1], &world(s));
    let rules = [0, 1, 2, 3, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
        .map(Rule::Link)
        .into_iter()
        .chain(CLASSES.map(|c| Rule::Chk(c(0))));
    let off = |r: Rule| match CLASSES.into_iter().find(|c| Rule::Chk(c(0)) == r) {
        Some(c) => (0..MERGER_SLOTS).map(|i| Rule::Chk(c(i))).collect(),
        None => vec![r],
    };
    let mut intact = (a.len() == 2).then(|| system(s, dir));
    let mut total = [0; 3];
    for rule in rules {
        let (with, without) = match &mut intact {
            None => {
                let mut weak = Ideal::new(s, dir);
                weak.off = off(rule);
                (Attempt::new(s, w, Ideal::new(s, dir)).run(rule), Attempt::new(s, w, weak).run(rule))
            }
            Some(intact) => {
                // the other circuits' files serve as they are
                let weak = format!("{dir}/weak");
                std::fs::create_dir_all(&weak).unwrap();
                for (x, id) in
                    fifteen().iter().filter(|x| x.id != 11 && x.id != 12).flat_map(|x| ["p", "w", "c"].map(|f| (f, x.id)))
                {
                    _ = std::os::unix::fs::symlink(format!("../{x}.{id}"), format!("{weak}/{x}.{id}"));
                }
                [LINK_ID, MERGER].iter().for_each(|&id| _ = lay(s, &format!("{dir}/parts"), &weak, id, &off(rule)));
                (Attempt::new(s, w, Real(intact)).run(rule), Attempt::new(s, w, Real(&mut system(s, &weak))).run(rule))
            }
        };
        let mut names: Vec<_> = with.iter().map(|x| x.0).collect();
        names.sort();
        names.dedup();
        for n in names {
            let count = |l: &[(&str, bool)], ok| l.iter().filter(|x| **x == (n, ok)).count();
            let c = [count(&with, false) + count(&with, true), count(&with, false), count(&without, true)];
            println!("{rule:?}, {n}: attempts {}, refused {}, accepted without the rule {}", c[0], c[1], c[2]);
            (0..3).for_each(|i| total[i] += c[i]);
        }
    }
    println!("in all: attempts {}, refused {}, accepted without the rule {}", total[0], total[1], total[2]);
}
