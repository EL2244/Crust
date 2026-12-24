//! chain DIR NODE: a chain from genesis that Lean's validator judges (tools/Node.lean), with payments of each kind. It also
//! judges the pool's forms, and is shown blocks and evidence that it must refuse.
use circuits::lean::Node;
use ledger::bundle::{Mint, Note};
use ledger::chain::{Block, Chain, Pack};
use ledger::scenario::Run;
use ledger::{num, wire, Rng, Z};
use signer_proof::{host::*, registry::system, validator::*, world::*, Setting};

fn main() {
    let (a, s, rng) = (std::env::args().collect::<Vec<_>>(), &Setting::test(), &mut Rng::seeded(6));
    let (net, mut sys, mut node) = (&s.net, system(s, &a[1]), Node::start(&a[2], &a[1]));
    let h = &mut Host::new(s, Real(&mut sys));
    let single = |seed, kind| Wallet::single(s, seed, kind);
    let mut w = [
        single(1, Kind::Single { wary: false }),
        single(2, Kind::Single { wary: true }),
        single(3, Kind::HostKey),
        Wallet::shared(s, 4, 6, 7),
    ];
    let mut r = Run { chain: Chain::genesis(net), blocks: vec![], objects: vec![], lane: &mut node };
    r.mine(net, vec![], None);
    for w in &mut w {
        let note = Note { pk: w.addr.pk, v: 0, psi: Z, rcm: rng.word() };
        let m = r.mine(net, vec![], Some(note.kappa(net)))[0];
        w.notes.push(Note { v: m.v, psi: Mint::psi(net, &m.id), ..note });
    }
    r.idle(net, 104 - r.chain.len());
    let l = r.chain.len();
    let mut pool = vec![];
    for (i, w) in w.iter_mut().enumerate() {
        let mut file = w.plan(s, rng, num(9), 2 + 4 * i, l + 56);
        let replies: Vec<_> = (0..w.account.policy.t as usize).map(|i| w.approve(s, rng, &mut file, i)).collect();
        pool.push(h.pay(&r.chain, &mut file, l - i as u64, 3, &replies).unwrap());
    }
    let mut file = shielding(s, rng, num(9), r.lane.deposit(), l + 56);
    let reply = [(0, file.sign_one_plan(s, h.code, rng.word(), rng.word()).unwrap())];
    pool.push(h.pay(&r.chain, &mut file, l, 3, &reply).unwrap());
    let Run { chain, mut blocks, .. } = r;

    let wire =
        |bodies, anchor| wire::block(&Block { packs: vec![Pack { bodies, anchor, evidence: vec![0; 32] }], mints: vec![] });
    for v in &pool {
        let (x, e) =
            (wire(vec![v.payment.body.clone()], chain.height_of(&v.node.anchor).unwrap()), riding_evidence(&h.steps.prover, v));
        let (mut key, mut proof) = (e.clone(), e.clone());
        key[80864] ^= 1;
        proof[81000] ^= 1;
        let [a, b, c] = [e, key, proof].map(|e| node.check(false, &x, &e));
        println!(
            "riding, {} groups: admitted {a}, with another blinded key {b}, with an altered key proof {c}",
            v.payment.body.head.cells.len()
        );
    }
    let mut r = Run { chain, blocks: vec![], objects: vec![], lane: &mut node };
    let mut lists = vec![];
    for v in [&pool[..1], &pool[1..]] {
        let list = h.gather(&r.chain, &r.chain.tip(), &v.iter().collect::<Vec<_>>()).unwrap();
        let (bodies, anchor) = (list.payments.iter().map(|p| p.body.clone()).collect::<Vec<_>>(), r.chain.len());
        lists.push((wire(bodies.clone(), anchor), merged_evidence(&h.steps.prover, &list)));
        let sealed = h.seal(&list);
        let mut e = merged_evidence(&h.steps.prover, &sealed);
        let evidence = r.lane.evidence(e.clone());
        *e.last_mut().unwrap() ^= 1;
        let other = Pack { bodies: bodies.clone(), anchor, evidence: r.lane.evidence(e) };
        println!("block of {}: with another blinded key refused {}", bodies.len(), r.lane.mine(&[other], Some(num(1))).is_none());
        r.mine(net, vec![Pack { bodies, anchor, evidence }], Some(num(1)));
    }
    blocks.append(&mut r.blocks);
    for (x, e) in lists {
        println!("list in the pool: accepted {}", node.check(true, &x, &e));
    }
    println!(
        "{} blocks taken; {} of {} blocks with another fee or anchor refused",
        blocks.len(),
        node.altered[0],
        node.altered[1]
    );
}
