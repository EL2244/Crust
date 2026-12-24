//! thefts DIR ideal|real|forced [K..]: a thief holds one seat of a 2-of-3 account and all exports, and aims one theft at each
//! numbered check of Lean's `StepsAndDeletableChecks`, as `FreeTermThefts` does. Prints whether Check accepts the
//! victim's payment.
//! ideal: on the exported relations, with each check in place and then removed (DIR/without-K).
//! real: with real proofs on the circuits in DIR. forced: the same, by a prover that goes on when a relation fails.
use debts::{device::*, host::*, provers::*, registry::*, steps::*, world::*};
use ledger::witness::Book;
use ledger::{net::tag, net::Net, Rng, W, Z};

/// Checks that are rows of a relation, and checks that the frame or a region makes.
const ROWS: [usize; 26] = [1, 2, 8, 9, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36];
const OTHERS: [usize; 4] = [37, 38, 39, 43];

fn steal<P: Proofs>(h: &mut Host<P>, k: usize) -> bool {
    let (net, ring, mut rng) = (h.net, h.ring, Rng::seeded(7));
    let mut w = Wallet::new(net, ring, 3, 2, &[true, true, false]);
    let c = chain(net, &mut rng, &mut [&mut w], 1);
    let (a, plan) = (c.tip(), w.plan(net, &mut rng, 1, Z));
    let (body, id, msg, policy) = (plan.body(net, a.e, 3), plan.head.txid(net), message(net, &plan), &w.account.policy);
    let m = [0, 1].map(|i| w.devices[i].export(&ring.p).unwrap());
    let d = [0, 1].map(|i| m[i].draw(net, &ring.p, &mut rng, &msg, &id));
    // the thief's own signature and row, the value proof, and seat 0 linked under the debt k0, which nobody pays
    let (own, row, value) = (w.approve(net, ring, 1, &plan), w.row(net, ring, 1, &plan, &d[1]), h.value(&c, &a, &plan, &body));
    let nothing = h.null(policy, msg, &[]);
    let linked = h.link(&nothing, None, 0, &m[0], &d[0], id);
    let (b, ok, k0, k1, mv) = (&linked.node, linked.run.count.word(net), d[0].k, row.k, Move::new);
    let (leaf, rj_id) = h.rows(&[&row]);
    let ch = |x: W| Book::default().chain(net, Z, &[x]);
    let listed = h.base.book.chain(net, Z, &[ok]);
    // rj on x under a debt, all paid; and rj that only walks
    let pay = |x, debt, machine| Pay {
        id: rj_id,
        x,
        debt: Some(debt),
        rows: leaf.y,
        machine,
        walk: vec![],
        out: x,
        left: Z,
        ends: [true, true, false, true, false, false, false],
    };
    let walk = |out, walk, e: &[usize]| Pay {
        debt: None,
        walk,
        ends: std::array::from_fn(|i| i == 0 || e.contains(&i)),
        ..pay(out, Z, vec![])
    };
    let on_b = |h: &mut Host<P>, p: Pay| h.rj(b, (p.id != JN).then_some(&leaf), [b.y; 2], &p);
    let forgiven = |h: &mut Host<P>, n: N<P>| h.rj(&n, Some(&leaf), [n.y; 2], &pay(ok, Z, vec![]));
    let own_list = |h: &mut Host<P>, list: W| {
        let p = ra_on(net, &mut h.base.book, ring, &[&row], 2);
        let big = h.leaf(&p);
        h.base.step(&[&big.object], &wq(net, list), list, Z)
    };
    // seat 0 linked to the thief's one-time key, on the given link leaf
    let relinked = |h: &mut Host<P>, p: Plain| {
        let (l, s) = (h.leaf(&p), Seat { seat: 0, ak: m[0].ak, beside: m[0].beside, kd: d[1].kd, xi: d[1].xi, txid: id });
        let child = h.child(&nothing.node, [Z; 2]);
        let (wit, _, _, y) = lj(net, &mut h.base.book, &child, l.y, nothing.run, None, &s, false);
        let n = h.base.step(&[&nothing.node.object, &l.object], &wit, y, Z);
        h.pay(&n, ok, &row, None, None)
    };
    let mut bare_core = None;
    let counted = match k {
        1 => on_b(h, pay(ok, Z, vec![])),
        2 => relinked(h, lk(net, ring, &d[1].link, m[1].ak, d[1].kd)),
        8 | 9 => {
            let child = Child { root: Z, has: k == 8, y: ok, anchor: Z, picks: [ok; 2] };
            let (wit, y) = rj(net, &mut h.base.book, &child, &walk(ok, vec![], &[3]));
            h.base.step(&[&nothing.node.object, &leaf.object], &wit, y, Z)
        }
        13 => {
            let free = h.rl(&c, &a, &value, |x| (x.wrap, x.d1) = (true, Z));
            let both = h.base.mg(&c, &a, &free, b).unwrap();
            let n = h.rl(&c, &a, &both, |x| {
                (x.first, x.d0, x.leaves[0].u, x.d1) = (value.y, Some(Z), ok, k0);
                (x.open1, x.wrap, x.owed, x.equal) = (true, true, true, true);
            });
            forgiven(h, n)
        }
        14 | 26 => {
            let (p, zz) = (h.beside(&c, &a, &value, &linked), net.h2(tag::SN, &Z, &Z));
            let n = h.close_with(&c, &a, &p, &plan, &body, Some(&own), (k == 26).then_some(zz), |x| x.wrap &= k == 26);
            let (x, debt) = (core(net, &mut h.base.book, &body), net.h2(tag::SN, &k0, &zz));
            let lost = vec![mv(&[0, 3], [k0, zz, Z, Z, Z, Z]), mv(&[2], [Z; 6]), mv(&[0, 3], [Z; 6])];
            bare_core = Some(if k == 14 { n } else { h.rj(&n, Some(&leaf), [n.y; 2], &pay(x, debt, lost)) });
            value.clone()
        }
        15 | 16 => h.rl(&c, &a, b, |x| (x.open1, x.d1, x.owed, x.leaves[0].u) = (true, k0, k == 15, ok)),
        17 => h.rl(&c, &a, b, |x| (x.d1, x.leaves[0].opened) = (k0, Some(ok))),
        18 => {
            let n = h.rl(&c, &a, b, |x| (x.owed, x.wrap, x.leaves[0].opened) = (true, true, Some(ok)));
            forgiven(h, n)
        }
        21 => on_b(h, pay(ok, k0, vec![mv(&[0, 1, 4], [Z, k1, Z, k1, Z, Z])])),
        22 => on_b(h, pay(ok, k0, vec![mv(&[1, 4], [Z, Z, Z, k0, Z, Z])])),
        23 => on_b(h, pay(ok, k0, vec![mv(&[5], [Z, Z, ch(k0), Z, Z, Z]), mv(&[1, 4], [Z, Z, Z, k0, Z, Z])])),
        24 => on_b(h, pay(ok, k0, vec![mv(&[1], [Z, Z, Z, k0, Z, Z])])),
        25 => on_b(h, pay(ok, k0, vec![mv(&[1, 4], [Z, Z, Z, k1, Z, Z])])),
        27 => {
            let child = h.child(b, [b.y; 2]);
            let (mut wit, y) = rj(net, &mut h.base.book, &child, &pay(ok, k0, vec![mv(&[2], [Z; 6])]));
            (0..MACHINE).for_each(|i| wit.parts[0].1.w(67 + 9 * i + 7, Z));
            h.base.step(&[&b.object, &leaf.object], &wit, y, Z)
        }
        28 => on_b(h, pay(ok, k0, vec![mv(&[2], [Z; 6])])),
        29 => on_b(h, pay(ok, k0, vec![])),
        30 => on_b(h, walk(ok, vec![], &[2])),
        31 => on_b(h, walk(listed, vec![mv(&[0, 2], [Z, ok, Z, Z, Z, Z])], &[])),
        32 | 35 => {
            let n = own_list(h, leaf.y);
            let p = if k == 32 {
                walk(listed, vec![mv(&[0, 1, 2, 4], [Z, k1, Z, k1, ok, Z])], &[])
            } else {
                walk(ok, vec![mv(&[0, 2], [Z, k1, Z, Z, Z, Z])], &[])
            };
            h.rj(&n, Some(&leaf), [n.y; 2], &p)
        }
        33 => on_b(h, Pay { id: JN, rows: b.y, ..walk(listed, vec![mv(&[2, 3], [Z, Z, Z, ok, Z, Z])], &[]) }),
        34 => on_b(h, walk(listed, vec![mv(&[2], [Z, ok, Z, Z, Z, Z])], &[])),
        36 => on_b(h, walk(ok, vec![], &[])),
        37 => on_b(h, Pay { rows: ch(k0), ..pay(ok, k0, vec![mv(&[1, 4, 5], [Z, Z, Z, k0, Z, Z])]) }),
        38 => {
            let (mut forged, f) = (row.clone(), net.h2(TX, &net.h2(COV, &d[0].xi, &msg), &id));
            (forged.bytes, forged.f, forged.kd, forged.k, forged.witness.t1) = (d[0].link.key(), f, d[0].kd, k0, d[0].link.t1);
            h.pay(b, ok, &forged, None, None)
        }
        39 => {
            let mut l = d[1].link.clone();
            (l.salt, l.h) = (d[0].link.salt, d[0].link.h);
            relinked(h, lk(net, ring, &l, m[0].ak, d[1].kd))
        }
        43 => own_list(h, listed),
        _ => panic!("no theft"),
    };
    let node = bare_core.unwrap_or_else(|| {
        let p = h.beside(&c, &a, &value, &Partial { node: counted, run: linked.run, debt: None });
        h.close(&c, &a, &p, &plan, &body, Some(&own), None)
    });
    let node = h.rl(&c, &a, &node, |_| ());
    h.check(&Form { bodies: vec![body], node, row: None }, false)
}
/// Thefts aimed at Check itself. The control verifies the proof on the root that a careless validator would compute.
fn validators<P: Proofs>(h: &mut Host<P>) {
    let (net, ring, mut rng) = (h.net, h.ring, Rng::seeded(8));
    let mut w = Wallet::new(net, ring, 2, 1, &[true]);
    let c = chain(net, &mut rng, &mut [&mut w], 2);
    let (a, m, plans) = (c.tip(), w.devices[0].export(&ring.p).unwrap(), [0, 1].map(|_| w.plan(net, &mut rng, 1, Z)));
    let (body, id) = (plans[0].body(net, a.e, 3), [0, 1].map(|i| plans[i].head.txid(net)));
    let d = [0, 1].map(|i| m.draw(net, &ring.p, &mut rng, &message(net, &plans[i]), &id[i]));
    // payment 0 is proved and not approved; payment 1 is approved
    let (value, old, x) =
        (h.value(&c, &a, &plans[0], &body), w.row(net, ring, 0, &plans[1], &d[1]), core(net, &mut Book::default(), &body));
    let start = h.start(&value, &w.account, &plans[0]);
    let early = |h: &mut Host<P>, d: &Draw, txid| {
        let p = h.link(&start, Some(value.y), 0, &m, d, txid);
        h.close(&c, &a, &p, &plans[0], &body, None, None)
    };
    let (n, other) = (early(h, &d[0], id[0]), early(h, &d[1], id[1]));
    let (dummy, sealed, p) = (Row::dummy(net, &ring.p, &mut rng, &id[0]), h.base.wrap(65, &n), &h.base.prover);
    let tau = ledger::bytes(&[net.h2(COV, &d[0].xi, &message(net, &plans[0]))]);
    let unsigned = [&d[0].link.key()[..], &tau, &old.bytes[2592..]].concat();
    let run = |what: &str, n: &N<P>, row: Option<&[u8]>, block: bool, careless: Option<W>| {
        let bytes = p.bytes(&n.object);
        let control =
            careless.map(|k| format!("; {}", p.accepts(n.id, &net.item(&owe(net, &x, &k), &a.word), &bytes))).unwrap_or_default();
        println!("{what}: accepted {}{control}", check(net, ring, p, &[body.clone()], &a.word, row, block, &bytes));
    };
    run("a row with a false signature; without Ver", &n, Some(&unsigned), false, Some(d[0].k));
    run("a dummy in place of the row; with the debt taken from the sender", &n, Some(&dummy.bytes), false, Some(d[0].k));
    run("no row; the same", &n, None, false, Some(d[0].k));
    run("a block proof that still owes; the same", &sealed, None, true, Some(d[0].k));
    run("the row of another payment", &n, Some(&old.bytes), false, None);
    run("the same, linked under that payment's key, salt and identifier", &other, Some(&old.bytes), false, None);
    let honest = w.row(net, ring, 0, &plans[0], &d[0]);
    run("the row of the approved payment", &n, Some(&honest.bytes), false, None);
    let mut memo = body.clone();
    memo.head.memo[0][0] ^= 1;
    println!(
        "the same with another memo: accepted {}",
        check(net, ring, p, &[memo], &a.word, Some(&honest.bytes), false, &p.bytes(&n.object))
    );
}
fn main() {
    let (a, net): (Vec<String>, _) = (std::env::args().skip(1).collect(), Net::test());
    if a.len() < 2 || !["ideal", "real", "forced"].contains(&&*a[1]) {
        eprintln!("usage: thefts DIR ideal|real|forced [K..]");
        std::process::exit(2);
    }
    let ring = Ring::new(&net);
    let all: Vec<usize> =
        if a.len() > 2 { a[2..].iter().map(|x| x.parse().unwrap()).collect() } else { ROWS.into_iter().chain(OTHERS).collect() };
    if a[1] == "ideal" {
        for k in all {
            let (whole, mut cut) = (Ideal::new(&a[0], &ring), Ideal::new(&a[0], &ring));
            cut.remove(&a[0], k);
            let [x, y] = [whole, cut].map(|p| steal(&mut Host::new(&net, &ring, true, p, 1), k));
            println!("check {k}: accepted {x}; with the check removed, accepted {y}");
        }
        return validators(&mut Host::new(&net, &ring, true, Ideal::new(&a[0], &ring), 1));
    }
    let mut loaded = Loaded::new(&net, &a[0], Some(&ring));
    loaded.force(a[1] == "forced");
    for k in all {
        let mut h = Host::new(&net, &ring, true, Real::new(&loaded, &ring), 1);
        let x = steal(&mut h, k);
        println!("check {k}: accepted {x}; first failure {:?}", h.base.prover.failures.first());
    }
    if a.len() == 2 {
        validators(&mut Host::new(&net, &ring, true, Real::new(&loaded, &ring), 1));
    }
}
