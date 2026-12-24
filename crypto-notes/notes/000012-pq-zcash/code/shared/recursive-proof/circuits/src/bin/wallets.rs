//! wallets DIR: steps and proving times of larger payments, a reorganization, and a note that is older than one history proof can cover.
use circuits::host::{setting, System, Timed};
use ledger::bundle::Act;
use ledger::cache::{hs, up, Entry};
use ledger::chain::Chain;
use ledger::fixture::Fixture;
use ledger::scenario::{Run, ToyLane, Wallet};
use ledger::stamp::{Host, NoLifts};
use ledger::{Rng, W};

fn report(h: &mut Host<Timed>, what: &str) {
    println!("{what}: {} steps, {:.2} s", h.prover.times.len(), h.prover.times.iter().map(|x| x.1).sum::<f64>());
    h.prover.times.clear();
}

fn main() {
    prover::keep_memory();
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let system = System::stored(&net, &a[1], frames, &[1, 2, 5, 6, 7, 8, 9, 10, 11, 65]);
    let h = &mut Host::new(&net, Timed { system: &system, times: vec![] });
    let (mut rng, mut lane) = (Rng::seeded(1), ToyLane(Rng::seeded(2)));
    let mut r = Run { chain: Chain::genesis(&net), blocks: vec![], objects: vec![], lane: &mut lane };

    // signers, members, groups
    for (t, n, c) in [(1, 1, 1), (1, 1, 2), (1, 1, 16), (1, 1, 18), (2, 3, 1), (4, 5, 1), (16, 16, 1), (2, 3, 18)] {
        let mut w = if n == 1 { Wallet::single(&net, 1) } else { Wallet::shared(&net, 10, t, n) };
        r.fund(&net, &mut rng, &mut w, 2);
        let (l, a) = (r.chain.len(), r.chain.tip());
        let plan = w.plan(&net, &mut rng, 2, &vec![[1; 4]; 4 * c - 3], 1, l + 56);
        let body = plan.body(&net, a.e, 3);
        let value = h.prove_value(&plan, &body, &a, &|cm| r.chain.path(&net, cm, l), &[], None).unwrap();
        report(h, &format!("{t} of {n}, {c} groups, V"));
        let approvals: Vec<_> =
            w.devices[..t as usize].iter().map(|d| d.approve(&net, w.label, &w.account, &plan).unwrap()).collect();
        let s = h.release(&r.chain, &a, &w.account, &plan, &body, &value, &approvals).unwrap();
        report(h, &format!("{t} of {n}, {c} groups, S"));
        assert!(system.check(&net, &s.bodies, &a.word, false, &s.node.object.bytes()));
    }

    // A payment is lifted and mined on one branch. The other branch wins, and the kept proof is lifted again.
    let mut w = Wallet::single(&net, 2);
    r.fund(&net, &mut rng, &mut w, 2);
    let (fork, mut other) = (r.chain.len(), Chain::genesis(&net));
    r.blocks.iter().for_each(|b| other.push(&net, b));
    let plan = w.plan(&net, &mut rng, 2, &[[1; 4]], 1, fork + 56);
    let kept = w.pay(h, &r.chain, &plan, fork, None);
    r.idle(&net, 3);
    let lifted = h.cut(&r.chain, &r.chain.tip(), &kept, |_| true).unwrap();
    r.mine_stamp(h, &lifted);
    other.push_empty(&net, 6);
    r.chain = other;
    h.prover.times.clear();
    let orphan = h.cut(&r.chain, &r.chain.tip(), &lifted, |_| true).is_none();
    r.mine_stamp(h, &kept);
    let p = &r.blocks.last().unwrap().packs[0];
    let mined = system.check(&net, &p.bodies, &r.chain.anchors[p.anchor as usize].word, true, &p.evidence);
    assert!(orphan && mined);
    report(h, &format!("after a reorganization, the orphaned lift has no route {orphan}, the kept proof is mined {mined}"));

    // Two notes of 16,430 epochs, more than a history proof has reads. A cache is started at epoch 16,380 and extended.
    let mut f = Fixture::new(&net, 1, 16430, 300);
    let (first, steps) = f.history(&net, 16380);
    let (p, a) = (f.payments(&net).remove(0), f.anchor);
    let key = |x: &ledger::bundle::Pos| if let Act::Spend { note, addr, .. } = &x.act { Some(note.ka(&net, addr)) } else { None };
    let keys: Vec<W> = p.plan.groups[0].pos.iter().filter_map(key).collect();
    let mut start = |k: W| {
        let (wit, c) = hs(&net, first.word, &[], &first, &[(k, 0)], &f.epochs).unwrap();
        (h.step(&[], &wit, c.word(&net), first.word).object, c)
    };
    let (x, y, mut entries) = (start(keys[0]), start(keys[1]), [Entry::Keep; 8]);
    entries[1] = Entry::Replace(y.1.facts[0].unwrap());
    let (wit, old) = up(&net, &y.1, &x.1, false, 0, &entries).unwrap();
    let old_proof = h.step(&[&y.0, &x.0], &wit, old.word(&net), first.word).object;
    report(h, "a cache for two notes of 16,380 epochs");
    let (wit, new) = hs(&net, first.word, &steps, &a, &[(keys[0], first.e), (keys[1], first.e)], &f.epochs).unwrap();
    let new_proof = h.step(&[], &wit, new.word(&net), a.word).object;
    let entries = std::array::from_fn(|i| new.facts[i].map_or(Entry::Keep, Entry::Extend));
    let (wit, cache) = up(&net, &new, &old, false, 0, &entries).unwrap();
    let proof = h.step(&[&new_proof, &old_proof], &wit, cache.word(&net), a.word).object;
    report(h, "extended by 50 epochs");
    let path = |cm: &W| p.paths.iter().find(|x| x.0 == *cm).map(|x| x.1.clone());
    let value = h.prove_value(&p.plan, &p.body, &a, &path, &[], Some((&cache, &proof, None))).unwrap();
    let s = h.release(&NoLifts, &a, &f.wallet.account, &p.plan, &p.body, &value, &[p.approval]).unwrap();
    let accepted = system.check(&net, &s.bodies, &a.word, false, &s.node.object.bytes());
    assert!(accepted);
    report(h, &format!("the payment from the cache is accepted {accepted}"));
}
