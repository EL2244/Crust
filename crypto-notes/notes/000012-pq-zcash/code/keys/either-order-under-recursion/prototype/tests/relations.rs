//! The new relations, on values and as circuits: honest witnesses give the validator's words; each planted fault fails the
//! check named, and passes once that check is removed.
use ledger::chain::Anchor;
use ledger::keys::Account;
use ledger::net::{tag, Net};
use ledger::witness::{self as wt, Book};
use ledger::{bundle, num2, Rng, W, Z};
use prover::{cx::*, shape::Shape};
use twice::relations::{tag as tags, Batch, Facts, Kid, Link, Pick, Seat, Step};
use twice::{alg::*, body::Body, wallet::mint, witness::*};

fn r(i: u64) -> W {
    Rng::seeded(i).word()
}
/// A plan of c groups on an account of three, with all groups in the range (lo, hi).
fn plan(net: &Net, t: u64, c: usize, lo: u64, hi: u64) -> (Account, bundle::Plan) {
    let a = Account::new(net, t, (0..3).map(|i| (r(400 + i), r(500 + i))).collect(), r(600));
    let (addr, mut notes) = (a.address(net, &Z), vec![]);
    mint(net, &mut Rng::seeded(1), addr.pk, &mut notes);
    let rq = bundle::Request { spends: vec![(notes[0], addr)], outputs: vec![(r(1), 1, r(2)); 4 * c - 1], ..Default::default() };
    let mut p = bundle::Plan::new(net, &a, &rq, r(3)).unwrap();
    for (j, g) in p.groups.iter_mut().enumerate() {
        g.gamma = net.h2(tag::RANGE, &g.zeta, &num2(lo, hi));
        g.link.rk = net.h(tag::RK, &[g.gamma].into_iter().chain(g.pos.iter().map(|p| p.ak)).collect::<Vec<_>>());
        p.head.cells[j] = g.link.cell(net);
    }
    (a, p)
}
fn anchor(net: &Net, span: W) -> Anchor {
    Anchor::new(net, 5, r(7), r(8), span)
}
/// The linking step for such a plan, and the output that a validator computes.
fn linking(net: &Net, t: u64, c: usize, lo: u64, hi: u64) -> (Link, W) {
    let (a, mut p) = plan(net, t, c, lo, hi);
    let seats = vec![seat(net, &a.policy, Some(0), r(500), r(1)), seat(net, &a.policy, (t > 1).then_some(2), r(502), r(2))];
    p.head.memo = vec![Z; c];
    p.head.memo[0] = net.h2(tags::KEYS, &r(1), &r(2));
    let body = Body { base: p.body(net, 5, 0) };
    let (mut book, at, d) = (Book::default(), anchor(net, r(9)), body.words(net).into_iter().step_by(2).collect::<Vec<_>>());
    let u = book.join(net, &d);
    let y = book.ls(net, r(10), u);
    let kid = kid(&at, &wt::Kid { y, anchor: at.word, lift: None });
    let w = Link { lo, hi, ..link(net, &a.policy, seats, &p, 0, &d, kid, pick(&book, y, u).unwrap()) };
    (w, net.item(&body.core(net, &mut book), &at.word))
}
/// The checks that fail on values. The circuit, whose matrices come from another witness, must agree.
fn failed(net: &Net, w: &Step, other: &Step, typed: bool, off: &[&str]) -> (Vec<&'static str>, W) {
    let mut v = Values::new(net, off);
    let out = w.run(&mut v, typed).out;
    let sh = Shape::pool();
    let run = |mode, w: &Step| {
        let mut c = Cx::new(mode, &sh);
        w.run(&mut OnCx { c: &mut c, net, off }, typed);
        c.finish(12)
    };
    let circuit = run(Mode::Setup, other).1.unwrap();
    assert_eq!(v.failed.is_empty(), circuit.failures(&run(Mode::Witness, w).0).is_empty());
    v.failed.dedup();
    (v.failed, out)
}
fn planted(net: &Net, name: &'static str, w: Step, other: &Step) {
    assert_eq!(failed(net, &w, other, true, &[]).0, [name]);
    assert!(failed(net, &w, other, true, &[name]).0.is_empty());
}
#[test]
fn links() {
    let net = &Net::test();
    let blank = Step::Link(idle(&[(Z, Z); 2], Kid::default(), Pick::default()));
    for (t, c) in [1, 2].into_iter().flat_map(|t| (1..=16).map(move |c| (t, c))) {
        let (w, out) = linking(net, t, c, 0, c as u64);
        assert_eq!(failed(net, &Step::Link(w), &blank, true, &[]), (vec![], out));
    }
    type Fault = (&'static str, (u64, u64, u64), fn(&mut Link));
    let faults: [Fault; 16] = [
        ("threshold>0", (0, 0, 3), |_| ()),
        ("threshold<=rows", (3, 0, 3), |w| w.groups[0].select = false),
        ("seat", (2, 0, 3), |w| w.seats[1].lk = r(77)),
        ("seatsRise", (2, 0, 3), |w| w.seats[1] = Seat { kd: r(2), ..w.seats[0].clone() }),
        ("quorum", (2, 0, 3), |w| w.seats[1].on = false),
        ("j<hi", (2, 0, 2), |_| ()),
        ("headIsGroup0", (2, 1, 3), |w| (w.groups[0].select, w.groups[1].head) = (false, true)),
        ("headIsFirst", (2, 1, 3), |w| w.groups[1].select = false),
        ("followerIsLater", (2, 0, 3), |w| w.groups[0].head = false),
        ("inherits", (2, 0, 3), |w| w.groups[1].prev = r(78)),
        ("opens", (2, 0, 3), |w| w.groups[2].word = r(79)),
        ("pick", (2, 0, 3), |w| w.kid.word = r(80)),
        ("pickStops", (2, 0, 3), |w| (w.kid.word, w.pick.stop) = (r(80), 9)),
        ("anchor", (2, 0, 3), |w| w.kid.low = r(81)),
        ("liftIn", (2, 0, 3), |w| (w.kid.low, w.kid.lift) = (r(81), true)),
        ("liftAn", (2, 0, 3), |w| {
            (w.kid.low, w.kid.lift) = (r(81), true);
            w.kid.roots[2] = Net::test().climb(tag::SPAN, r(81), &w.kid.path)
        }),
    ];
    for (name, (t, lo, hi), plant) in faults {
        let mut w = linking(net, t, 3, lo, hi).0;
        plant(&mut w);
        planted(net, name, Step::Link(w), &blank);
    }
}
#[test]
fn rows_open_their_public_word() {
    let (net, mut book) = (&Net::test(), Book::default());
    let open: Vec<_> = (0..64).map(|i| (r(i), r(70 + i))).collect();
    let facts: Vec<_> = open.iter().map(|f| net.h2(tags::ROW_FACT, &f.0, &f.1)).collect();
    let proofs: Vec<_> =
        (0..4).map(|i| Facts { public: book.join(net, &facts[16 * i..][..16]), open: open[16 * i..][..16].to_vec() }).collect();
    let batch = |chain| Batch { proofs: proofs.clone(), chain, keep: (0..64).map(|i| i < 40).collect() };
    let at = anchor(net, r(9));
    let rows = |public| Step::Rows(kid(&at, &wt::Kid { y: r(5), anchor: Z, lift: None }), Facts { public, ..proofs[0].clone() });
    let honest = [
        (Step::Batch(batch(true)), net.item(&book.chain(net, Z, &facts[..40]), &Z)),
        (Step::Batch(batch(false)), net.item(&book.join(net, &facts), &Z)),
        (rows(proofs[0].public), net.item(&book.sn(net, r(5), proofs[0].public), &at.word)),
    ];
    let mut bad = batch(false);
    bad.proofs[3].public = r(99);
    for ((w, out), bad) in honest.into_iter().zip([Step::Batch(bad.clone()), Step::Batch(bad), rows(r(99))]) {
        assert_eq!(failed(net, &w, &bad, true, &[]), (vec![], out));
        assert!(failed(net, &bad, &w, false, &[]).0.is_empty());
        planted(net, "typed", bad, &w);
    }
}
