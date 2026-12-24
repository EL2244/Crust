//! steps DIR: counts the steps of each operation. No proofs are made, but the statements of mg and mv (DIR/p.6 and
//! DIR/p.7) are evaluated at every step.
use module::host::{root, Bundle, Host, Stamp};
use module::registry::*;
use module::scenario::{self, Kind};
use module::system::Dry;
use tower::synthetic::Coins;
use tower::word::{cmp, W};
use trees::net::Net;
use trees::witness::Witness;

type S = Stamp<(u64, W)>;

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let (ledger, net, tip) = (scenario::ledger(16), Net::test(), 700);
    let kind = |groups, t, members| Kind { groups, t, members, born: 5, anchor: tip - 9 };
    let kinds = [
        kind(1, 1, 1),
        kind(2, 1, 1),
        kind(3, 1, 1),
        kind(8, 1, 1),
        kind(1, 2, 3),
        kind(1, 3, 3),
        kind(1, 4, 5),
        kind(2, 4, 5),
        kind(1, 16, 16),
    ];
    let (chain, paid) = scenario::run(&ledger, tip, 10, &kinds, |_, _| ());
    let mut h = Host::new(&ledger, &net, &chain, Dry::load(&dir, eight()));
    println!("groups, signers: steps before approval, after");
    for (k, p) in kinds.iter().zip(&paid) {
        let value = h.prove_value(&p.version);
        let before = std::mem::take(&mut h.steps).len();
        h.release(&p.version, value, &p.signatures).unwrap();
        println!("{}, {}: {before}, {}", k.groups, k.t, std::mem::take(&mut h.steps).len());
    }

    // bundles of random words, in the order of their txids
    let mut coins = Coins::new(2, 0);
    let mut bundles: Vec<Bundle> =
        (0..4095).map(|_| Bundle { txid: coins.word(), words: vec![coins.word(), coins.word()] }).collect();
    bundles.sort_by(|x, y| cmp(&x.txid, &y.txid));
    let anchor = |len| chain.anchor(len).unwrap().word;
    let single = |b: &Bundle| {
        let (y, out) = (
            net.h2(trees::net::tag::SN, &b.words[0], &b.words[1]),
            root(&net, std::slice::from_ref(b), &anchor(tip - 9)).unwrap(),
        );
        h.steps.clear();
        let leaf = h.step(&[], &Witness::new(PAY as usize, out, vec![]), y, Some(tip - 9));
        Stamp { bundles: vec![b.clone()], node: leaf }
    };
    let singles: Vec<S> = bundles.iter().map(single).collect();
    let place = |b: &Bundle| bundles.binary_search_by(|x| cmp(&x.txid, &b.txid)).unwrap();
    let mut count = |name: &str, f: &dyn Fn(&mut Host<Dry>) -> Option<S>| {
        h.steps.clear();
        let s = f(&mut h).unwrap();
        assert_eq!(Some(s.node.object.1), root(&net, &s.bundles, &anchor(s.node.anchor.unwrap())));
        assert_eq!(s.node.id, if s.bundles.len() == 1 { MG } else { MV });
        if !name.is_empty() {
            println!("{name}: {}", h.steps.len());
        }
        s
    };
    let part = |keep: &dyn Fn(usize) -> bool| -> Vec<S> {
        singles.iter().enumerate().filter(|y| keep(y.0)).map(|y| y.1.clone()).collect()
    };
    let all = |_: &Bundle| true;
    println!("operation: steps");
    count("lift one bundle", &|h| h.merge(tip, &singles[0], None, all));
    count("merge two single bundles", &|h| h.merge(tip, &singles[0], Some(&singles[1]), all));
    for n in [16, 64, 910] {
        count(&format!("merge {n} single bundles"), &|h| h.gather(tip, &part(&|i| i < n)));
    }
    let full = count("merge 4095 single bundles", &|h| h.gather(tip - 1, &singles));
    count("lift a chain of 4095", &|h| h.merge(tip, &full, None, all));
    for depth in [1, 912, 913, 1824, 1825, 2737, 3649, 4095] {
        count(&format!("drop the bundle at depth {depth} of 4095"), &|h| h.merge(tip, &full, None, |b| place(b) != 4095 - depth));
    }
    for depth in [1, 5, 6, 917, 918, 4095] {
        count(&format!("keep only the bundle at depth {depth} of 4095"), &|h| {
            h.merge(tip, &full, None, |b| place(b) == 4095 - depth)
        });
    }
    for depth in [1, 912, 913, 4095] {
        let rest = count("", &|h| h.merge(tip, &full, None, |b| place(b) != 4095 - depth));
        count(&format!("insert a bundle at depth {depth} of 4095"), &|h| h.merge(tip, &rest, Some(&singles[4095 - depth]), all));
    }
    for n in [100, 912, 914, 1824, 1826, 2738, 3650, 4095] {
        let even = count("", &|h| h.gather(tip, &part(&|i| i < n && i % 2 == 0)));
        let odd = count("", &|h| h.gather(tip, &part(&|i| i < n && i % 2 == 1)));
        count(&format!("merge two interleaved chains, {n} bundles in all"), &|h| h.merge(tip, &even, Some(&odd), all));
    }
    let (a, b) =
        (count("", &|h| h.gather(tip, &part(&|i| i < 400))), count("", &|h| h.gather(tip, &part(&|i| (200..600).contains(&i)))));
    count("merge chains of 400 that share 200, dropping every third", &|h| h.merge(tip, &a, Some(&b), |x| place(x) % 3 > 0));
    count("merge a chain of 4095 with itself", &|h| h.merge(tip, &full, Some(&full), all));
    let most = count("", &|h| h.merge(tip, &full, None, |x| place(x) != 0));
    count("merge chains of 4095 and 4094, dropping the first bundles of both", &|h| {
        h.merge(tip, &full, Some(&most), |x| place(x) > 1)
    });
}
