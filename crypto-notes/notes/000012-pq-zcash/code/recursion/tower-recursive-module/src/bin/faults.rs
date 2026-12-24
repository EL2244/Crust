//! faults DIR: false steps of the eight circuits. The honest prover must refuse each, and the verifier must refuse the
//! proof that a cheating prover makes from the failing table. Then true proofs, for statements that the validator refuses.
use module::host::{root, Bundle, Host, Node};
use module::registry::*;
use module::scenario::{self, Kind};
use module::system::{check, forced, load, Timed};
use module::witness::{self as wt, Base, Picked, Pop};
use prover::node::Object;
use tower::statement::SWit;
use tower::word::{W, ZERO};
use trees::chain::Anchor;
use trees::net::Net;
use trees::witness::{self as shared, Book, Kid, Vars, Witness};

/// The witness with one part changed.
fn edit(wit: &Witness, part: &str, f: impl FnOnce(&mut Vars)) -> Witness {
    let mut w = wit.clone();
    f(&mut w.parts.iter_mut().find(|p| p.0 == part).unwrap().1);
    w
}

fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    let (ledger, net, tip) = (scenario::ledger(16), Net::test(), 4700);
    let system = load(&net, dir, "eight");
    let kind = |t, members| Kind { groups: 1, t, members, born: 5, anchor: tip - 3 };
    let (chain, paid) = scenario::run(&ledger, tip, 300, &[kind(2, 3), kind(4, 5), kind(1, 1), kind(4, 4)], |_, _| ());
    let mut h = Host::new(&ledger, &net, &chain, Timed { system: &system, times: vec![] });
    let mut tally = [0, 0];
    let mut test = |name: &str, children: &[&Object], wit: &Witness, trapdoor: Option<(W, W)>, good: bool| {
        let honest = trapdoor.is_none() && system.step(children, wit).is_ok();
        let accepted = system.proofs.check(&forced(&system, dir, children, wit, trapdoor));
        println!("{name}: {}, {}", if honest { "proved" } else { "not proved" }, if accepted { "accepted" } else { "refused" });
        assert!(honest == good && accepted == good);
        tally = [tally[0] + good as usize, tally[1] + !good as usize];
    };
    let statements = |i: usize| {
        let v = &paid[i].version;
        (v.body.v_pub(&ledger, v.anchor.word, 0), v.body.head.s_pub(v.body.head.txid(&ledger), 0), &v.witnesses[0])
    };

    let (x, z, w) = statements(0);
    let pay = wt::pay(&ledger, &x, &w.0);
    test("pay, true", &[], &pay, None, true);
    let mut richer = w.0.clone();
    richer.pos[0].v += 1;
    test("pay, a value raised by one", &[], &wt::pay(&ledger, &x, &richer), None, false);
    let mut uncovered = w.0.clone();
    uncovered.history.picks.iter_mut().for_each(|r| r.bs.fill(false));
    test("pay, a spend that names no port of the history proof", &[], &wt::pay(&ledger, &x, &uncovered), None, false);
    let mut unread = pay.clone();
    unread.inner.as_mut().unwrap().reads.iter_mut().for_each(Vec::clear);
    test("pay, a history proof without reads", &[], &unread, None, false);
    let other = wt::pay(&ledger, &statements(2).0, &statements(2).2 .0);
    test("pay, the history proof of another payment", &[], &Witness { inner: other.inner, ..pay.clone() }, None, false);
    test("pay, another output", &[], &Witness { out: [1; 4], ..pay.clone() }, None, false);
    test("pay, a wrong preimage for the trapdoor", &[], &pay, Some(([1; 4], [2; 4])), false);

    let s = &paid[0].signatures;
    let sig = wt::sig(&ledger, &z, &w.1, s);
    test("sig, true", &[], &sig, None, true);
    let mut twice = w.1.clone();
    twice.auth[1] = twice.auth[2].clone();
    test("sig, one seat twice for a threshold of two", &[], &wt::sig(&ledger, &z, &twice, &s[1..]), None, false);
    for at in [9, 100, 2000, 8000] {
        let mut y = sig.clone();
        y.sigs[1][at] ^= 1;
        test(&format!("sig, variable {at} of a signature check changed"), &[], &y, None, false);
    }
    let mut other = sig.clone();
    other.sigs = wt::sig(&ledger, &statements(2).1, &statements(2).2 .1, &paid[2].signatures).sigs;
    test("sig, signatures of another payment", &[], &other, None, false);
    let (_, z4, w4) = statements(1);
    let (w4, s4) = (&w4.1, &paid[1].signatures);
    test("sig, two signatures for a threshold of four", &[], &wt::sig(&ledger, &z4, w4, s4), None, false);

    let (null, two) = wt::null(&ledger, &net, &z4, w4, s4);
    test("null, true", &[], &null, None, true);
    test("null, a lower threshold", &[], &edit(&null, "glue", |v| v.n(2, 3)), None, false);
    let mut same = w4.clone();
    same.auth[2] = same.auth[1].clone();
    test("null, one seat twice", &[], &wt::null(&ledger, &net, &z4, &same, &[s4[0].clone(), s4[0].clone()]).0, None, false);
    let null = system.step(&[], &null).unwrap();
    let (sgx, three) = wt::sgx(&ledger, &net, two, w4, 2, &s4[2]);
    test("sgx, true", &[&null], &sgx, None, true);
    test("sgx, a seat that has signed", &[&null], &wt::sgx(&ledger, &net, two, w4, 1, &s4[1]).0, None, false);
    let sgx = system.step(&[&null], &sgx).unwrap();
    let sgt = wt::sgt(&ledger, &net, three, &z4, w4, 3, &s4[3]);
    test("sgt, true", &[&sgx], &sgt, None, true);
    test("sgt, three signatures of four", &[&null], &wt::sgt(&ledger, &net, two, &z4, w4, 3, &s4[3]), None, false);
    test("sgt, a count that the child did not output", &[&null], &sgt, None, false);
    let moved = paid[1].version.body.head.s_pub([1; 4], 0);
    test("sgt, S of another transaction", &[&sgx], &wt::sgt(&ledger, &net, three, &moved, w4, 3, &s4[3]), None, false);
    test("sgt, pay as a child", &[&system.step(&[], &pay).unwrap()], &sgt, None, false);
    let (_, z5, w5) = statements(3);
    let foreign = SWit { auth: w4.auth.clone(), ..w5.1.clone() };
    test("sgt, S of another account", &[&sgx], &wt::sgt(&ledger, &net, three, &z5, &foreign, 3, &s4[3]), None, false);

    let stamps: Vec<_> = [0, 2, 3]
        .map(|i| (h.prove_value(&paid[i].version), i))
        .into_iter()
        .map(|(v, i)| h.release(&paid[i].version, v, &paid[i].signatures).unwrap())
        .collect();
    let (a, b, c) = (&stamps[0].node, &stamps[1].node, &stamps[2].node);
    let (low, high, mut book) = (h.anchor(tip - 3).unwrap(), h.anchor(tip).unwrap(), Book::default());
    let kid = |n: &Node<Object>| Kid { y: n.y, anchor: low.word, lift: None };
    let lifted = |n: &Node<Object>, from| Kid { lift: Some(chain.lift(&ledger, from, tip).unwrap().path), ..kid(n) };
    let pair = [&*a.object, &*b.object];
    let (mg, joined) = shared::mg(&net, &mut book, &low, [&kid(a), &kid(b)], true);
    test("mg, true", &pair, &mg, None, true);
    test(
        "mg, true lifts",
        &pair,
        &shared::mg(&net, &mut book, &high, [&lifted(a, tip - 3), &lifted(b, tip - 3)], true).0,
        None,
        true,
    );
    test("mg, a new anchor without a lift", &pair, &shared::mg(&net, &mut book, &high, [&kid(a), &kid(b)], true).0, None, false);
    let wrong = shared::mg(&net, &mut book, &high, [&lifted(a, tip - 3), &lifted(b, tip - 2)], true).0;
    test("mg, the lift of another anchor", &pair, &wrong, None, false);
    test(
        "mg, an anchor passed off as 0",
        &pair,
        &edit(&wrong, "app", |v| {
            v.b(net.lg_e + 9, false);
            v.b(net.lg_e + 10, true)
        }),
        None,
        false,
    );
    test("mg, a word that no child has", &pair, &shared::mg(&net, &mut book, &low, [&kid(a), &kid(c)], true).0, None, false);
    let mut broken = (*b.object).clone();
    broken.proof[3000] ^= 1;
    test("mg, a child with an altered proof", &[&a.object, &broken], &mg, None, false);
    broken = Object { id: MV, ..(*b.object).clone() };
    test("mg, a child under another id", &[&a.object, &broken], &mg, None, false);
    broken = Object { rank: 1, ..(*b.object).clone() };
    test("mg, a child under another rank", &[&a.object, &broken], &mg, None, false);
    let count = Kid { y: ZERO, anchor: ZERO, lift: None };
    test(
        "mg, a count as a child",
        &[&a.object, &null],
        &shared::mg(&net, &mut book, &low, [&kid(a), &count], false).0,
        None,
        false,
    );

    let both = system.step(&pair, &mg).unwrap();
    let k = Kid { y: joined, anchor: low.word, lift: None };
    let whole = Picked { top: joined, words: &[] };
    let pops = [Pop { first: false, keep: true }, Pop { first: false, keep: false }];
    let (mv, y) = wt::mv(&net, &mut book, &low, &k, whole, None, &[a.y, b.y], &pops, Base::Empty).unwrap();
    test("mv, true", &[&both], &mv, None, true);
    let (slots, registers) = (net.lg_e + 9, net.lg_e + 315);
    test("mv, a pick of a word that is not in the tree", &[&both], &edit(&mv, "app", |v| v.w(slots + 17 * 3, c.y)), None, false);
    test("mv, a pick with no stop", &[&both], &edit(&mv, "app", |v| v.b(slots + 17 * 3 + 7, false)), None, false);
    test("mv, a word kept that was not popped", &[&both], &edit(&mv, "app", |v| v.b(registers + 1, false)), None, false);
    let swapped = book.ls(&net, ZERO, c.y);
    let planted = edit(&mv, "app", |v| {
        v.w(registers + 2, swapped);
        v.w(registers + 4, c.y)
    });
    test("mv, another word kept", &[&both], &Witness { out: net.item(&swapped, &low.word), ..planted }, None, false);
    let (plain_mv, mv) = (mv.clone(), system.step(&[&both], &mv).unwrap());
    let unlifted = wt::mv(&net, &mut book, &high, &k, whole, None, &[a.y, b.y], &pops, Base::Empty).unwrap().0;
    test("mv, a new anchor without a lift", &[&both], &unlifted, None, false);
    broken = both.clone();
    broken.proof[3000] ^= 1;
    test("mv, a child with an altered proof", &[&broken], &plain_mv, None, false);

    // True proofs, offered for statements that the validator must not take.
    let offer = |name: &str, list: &[Bundle], anchor: &W, proof: &Object, more: &[u8], good: bool| {
        let taken = check(&system, &net, list, anchor, false, &[&proof.bytes()[..], more].concat());
        println!("validator, {name}: {}", if taken { "taken" } else { "refused" });
        assert!(system.proofs.check(proof) && taken == good);
    };
    let bundle = |i: usize| stamps[i].bundles[0].clone();
    let made = |words: &[W]| [Bundle { txid: ZERO, words: words.to_vec() }];
    let mut list = |picks: [W; 2], keep| {
        let pops = [Pop { first: false, keep }; 2];
        let (step, y) = wt::mv(&net, &mut book, &low, &k, whole, None, &picks, &pops, Base::Empty).unwrap();
        (system.step(&[&both], &step).unwrap(), Kid { y, anchor: low.word, lift: None })
    };
    let (two, twice, none) = (list([a.y, b.y], true), list([a.y, a.y], true), list([a.y, b.y], false));
    let mut join = |anchor: &Anchor, l: (&Object, &Kid), r: (&Object, &Kid), both| {
        system.step(&[l.0, r.0], &shared::mg(&net, &mut book, anchor, [l.1, r.1], both).0).unwrap()
    };
    offer("two bundles", &[bundle(0), bundle(1)], &low.word, &two.0, &[], true);
    offer("a byte after the proof", &[bundle(0), bundle(1)], &low.word, &two.0, &[0], false);
    offer("a word after the proof", &[bundle(0), bundle(1)], &low.word, &two.0, &[0; 8], false);
    let passed = join(&low, (&two.0, &two.1), (&two.0, &two.1), false);
    offer("two bundles under mg", &[bundle(0), bundle(1)], &low.word, &passed, &[], false);
    offer("one bundle twice", &[bundle(0), bundle(0)], &low.word, &twice.0, &[], false);
    offer("no bundle", &[], &low.word, &none.0, &[], false);
    offer("a bundle of one word", &made(&[a.y]), &low.word, &a.object, &[], false);
    offer("a bundle of no words", &made(&[]), &low.word, &a.object, &[], false);
    let padded = join(&low, (&none.0, &none.1), (&a.object, &kid(a)), true);
    offer("a bundle with the word 0", &made(&[ZERO, a.y]), &low.word, &padded, &[], false);
    let signed = [0, 2].map(|i| {
        let (_, z, w) = statements(i);
        let proof = system.step(&[], &wt::sig(&ledger, &z, &w.1, &paid[i].signatures)).unwrap();
        (proof, Kid { y: z.item(&ledger), anchor: ZERO, lift: None })
    });
    let zero = Anchor { word: ZERO, e: 0, rt: ZERO, hist: ZERO, span: ZERO };
    let unanchored = join(&zero, (&signed[0].0, &signed[0].1), (&signed[1].0, &signed[1].1), true);
    offer("the anchor 0", &made(&[signed[0].1.y, signed[1].1.y]), &ZERO, &unanchored, &[], false);
    let many: Vec<Bundle> = (1..=4096).map(|i| Bundle { txid: ZERO, words: vec![[i, 0, 0, 0], [i, 1, 0, 0]] }).collect();
    let has_root = |n: usize| root(&net, &many[..n], &low.word).is_some();
    println!("validator, a root for 4095 bundles: {}, for 4096: {}", has_root(4095), has_root(4096));
    assert!(has_root(4095) && !has_root(4096));

    let seal = |out| Witness::new(SEAL as usize, out, vec![]);
    test("seal, true", &[&mv], &seal(net.item(&y, &low.word)), None, true);
    test("seal, another root", &[&mv], &seal(net.item(&swapped, &low.word)), None, false);
    let leaf = system.step(&[], &pay).unwrap();
    test("seal, pay as a child", &[&leaf], &seal(pay.out), None, false);
    broken = mv.clone();
    *broken.acc.last_mut().unwrap() ^= 1;
    test("seal, a child with an altered accumulator", &[&broken], &seal(mv.out), None, false);
    println!("true steps accepted: {}; false steps refused: {}", tally[0], tally[1]);
}
