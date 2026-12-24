//! orders DIR [ideal]: Proposition 1 on the circuits. Every order of value steps (V), links (L) and approvals (A), for each
//! kind of account; new versions without a new approval; then merges, cuts and blocks.
use ledger::chain::{Block, Pack};
use ledger::{Rng, Z};
use signer_proof::{host::*, ideal::Ideal, registry::system, validator::*, world::*, Setting};

fn run<P: Check>(s: &Setting, h: &mut Host<P>) {
    let rng = &mut Rng::seeded(1);
    let single = |seed, kind| Wallet::single(s, seed, kind);
    let (mut alice, mut wary, mut hot) =
        (single(1, Kind::Single { wary: false }), single(2, Kind::Single { wary: true }), single(3, Kind::HostKey));
    let (mut two, mut six, mut all) = (Wallet::shared(s, 4, 2, 3), Wallet::shared(s, 5, 6, 9), Wallet::shared(s, 6, 16, 16));
    let mut chain = genesis(s, rng, &mut [&mut alice, &mut wary, &mut hot, &mut two, &mut six, &mut all], 12);
    let (payee, mut pool) = (alice.addr.pk, vec![]);
    let mut report = |h: &mut Host<P>, what: String, after: usize, v: Version<P::Object>| {
        let ok = admit(s, &h.steps.prover, &v.payment.body, &v.node.anchor, &riding_evidence(&h.steps.prover, &v));
        println!("{what}: steps after the last approval {}, admitted {ok}", h.steps.steps.len() - after);
        pool.push(v);
    };

    // a linked seat: the approval can come first, between, or last
    for (order, groups) in [("AVL", 1), ("VAL", 1), ("VLA", 1), ("VLA", 3), ("VLA", 34)] {
        let mut file = alice.plan(s, rng, payee, 4 * groups - 2, 60);
        let (mut reply, mut value, mut link, mut after) = (vec![], None, None, 0);
        for e in order.chars() {
            match e {
                'A' => (reply, after) = (vec![alice.approve(s, rng, &mut file, 0)], h.steps.steps.len()),
                'V' => value = h.value(&chain, &file, 2, 3),
                _ => link = value.take().map(|(body, a, st)| (h.finish(&file, &body, &a, st, &[]).unwrap(), body)),
            }
        }
        let (link, body) = link.unwrap();
        let v = h.release(&mut file, &body, &link, &borrowed(&reply)).unwrap();
        report(h, format!("single device, {groups} groups, order {order}"), after, v);
    }

    // inlined approvals: any seats, in any order, with the value steps before, among or after them
    let rev = |n: usize| (0..n).rev().collect::<Vec<_>>();
    let cases =
        [(&mut wary, vec![vec![0]]), (&mut hot, vec![vec![0]]), (&mut two, vec![vec![0, 1], vec![1, 0], vec![2, 0], vec![1, 2]])];
    let cases = cases.into_iter().chain([(&mut six, vec![vec![8, 0, 3, 5, 1, 6], rev(6)]), (&mut all, vec![rev(16)])]);
    for (w, lists) in cases {
        for seats in lists {
            for order in ["value, approvals", "all approvals but one, value", "approvals, value"] {
                let mut file = w.plan(s, rng, payee, 2, 60);
                let replies: Vec<_> = seats.iter().map(|&i| w.approve(s, rng, &mut file, i)).collect();
                let (r, a) = (borrowed(&replies), chain.anchors[3]);
                let (early, start) = (&r[..r.len() - 1], h.steps.steps.len());
                // approvals but the last are counted as soon as they are there, if need be on the empty input
                let counted = (order.starts_with("all") && !early.is_empty()).then(|| h.count_alone(&file, &a, early).unwrap());
                let (body, _, mut st) = h.value(&chain, &file, 3, 3).unwrap();
                let (st, rest) = match (order, counted) {
                    ("approvals, value", _) => (st.remove(0), &r[..]),
                    (_, Some(c)) => (h.attach(&a, c, st.remove(0)).unwrap(), &r[early.len()..]),
                    _ => (h.count(&file, &a, st.remove(0), early).unwrap(), &r[early.len()..]),
                };
                let after = if order == "approvals, value" { start } else { h.steps.steps.len() };
                let link = h.finish(&file, &body, &a, vec![st], rest).unwrap();
                let v = h.release(&mut file, &body, &link, &r).unwrap();
                report(h, format!("{:?}, t = {}, seats {seats:?}, order {order}", w.kind, w.account.policy.t), after, v);
            }
        }
    }
    let mut file = shielding(s, rng, payee, (Z, [5; 4], 500), 60);
    let reply = [(0, file.sign_one_plan(s, h.code, rng.word(), rng.word()).unwrap())];
    let after = h.steps.steps.len();
    let v = h.pay(&chain, &mut file, 4, 3, &reply).unwrap();
    report(h, "one-plan account".into(), after, v);

    // a new anchor or fee needs a new link and no new approval; the blinded key and the key proof stay
    let mut kept = vec![];
    for w in [&mut alice, &mut six] {
        let mut file = w.plan(s, rng, payee, 2, 60);
        let replies: Vec<_> = (0..w.account.policy.t as usize).map(|i| w.approve(s, rng, &mut file, i)).collect();
        let versions = [(2, 3), (4, 3), (4, 5)].map(|(l, fee)| h.pay(&chain, &mut file, l, fee, &replies).unwrap());
        let before = h.cache.len();
        let again = h.finish(&file, &versions[2].payment.body, &chain.anchors[4], vec![], &[]).unwrap();
        let p = &h.steps.prover;
        let ok = versions.iter().all(|v| admit(s, p, &v.payment.body, &v.node.anchor, &riding_evidence(p, v)));
        let same = versions.iter().all(|v| v.extra() == versions[0].extra());
        let cached = before == h.cache.len() && p.bytes(&again.object) == p.bytes(&versions[2].node.object);
        println!(
            "{:?}, three versions: admitted {ok}, one blinded key and key proof {same}, the link is reused {cached}",
            w.kind
        );
        kept.push(versions[2].clone());
    }
    pool.extend(kept);

    // merging
    let (tip, v) = (chain.tip(), pool.iter().collect::<Vec<_>>());
    let check = |h: &Host<P>, what: &str, from: usize, block: bool, m: &signer_proof::merge::Merged<P::Object>| {
        let (p, bodies) = (&h.steps.prover, m.payments.iter().map(|x| x.body.clone()).collect::<Vec<_>>());
        let e = merged_evidence(p, m);
        println!(
            "{what}: {} payments, steps {:?}, accepted {}",
            bodies.len(),
            &h.steps.steps[from..],
            accept(s, p, &bodies, &tip.word, block, &e)
        );
        Pack { bodies, anchor: chain.len(), evidence: e }
    };
    let at = |h: &Host<P>| h.steps.steps.len();
    let n = at(h);
    let x = h.gather(&chain, &tip, &v[..2]).unwrap();
    check(h, "two riding", n, false, &x);
    let n = at(h);
    let y = h.gather(&chain, &tip, &v[2..12]).unwrap();
    check(h, "ten riding", n, false, &y);
    let n = at(h);
    let xy = h.merge(&chain, &tip, &x, &y).unwrap();
    check(h, "two lists", n, false, &xy);
    let n = at(h);
    let more = h.add(&chain, &tip, &xy, v[12]).unwrap();
    check(h, "a list and a riding payment", n, false, &more);
    let n = at(h);
    let fewer = h.cut(&chain, &tip, &more, |p| p.u != v[5].payment.u).unwrap();
    check(h, "a cut", n, false, &fewer);
    let n = at(h);
    let lone = h.ride(&chain, &tip, &more, &v[5].rider).unwrap();
    let p = &h.steps.prover;
    println!(
        "riding again: steps {:?}, admitted {}",
        &h.steps.steps[n..],
        admit(s, p, &lone.payment.body, &tip.word, &riding_evidence(p, &lone))
    );
    let n = at(h);
    let sealed = h.seal(&fewer);
    let first = check(h, "block proof", n, true, &sealed);
    let n = at(h);
    let wide = h.merge_wide(&chain, &tip, &v[13..]).unwrap();
    let wide = h.seal(&wide);
    let mut packs = vec![first, check(h, "wide merge and block proof", n, true, &wide)];
    packs.sort_by(|a, b| ledger::cmp(&a.bodies[0].head.txid(&s.net), &b.bodies[0].head.txid(&s.net)));
    let block = Block { packs, mints: vec![] };
    println!("the block meets the ledger's other rules: {:?}", chain.check(&s.net, &block));
    chain.push(&s.net, &block);
}

fn main() {
    let (a, s): (Vec<String>, _) = (std::env::args().collect(), Setting::test());
    if a.len() < 2 {
        eprintln!("usage: orders DIR [ideal]");
        std::process::exit(2);
    }
    if a.len() > 2 {
        run(&s, &mut Host::new(&s, Ideal::new(&s, &a[1])));
    } else {
        run(&s, &mut Host::new(&s, Real(&mut system(&s, &a[1]))));
    }
}
