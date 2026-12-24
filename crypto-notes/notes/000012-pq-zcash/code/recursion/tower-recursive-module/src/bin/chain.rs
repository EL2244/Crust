//! chain five|eight DIR OUT: pays, lifts, merges, unmerges and seals with real proofs on a synthetic chain, and checks
//! every proof. Writes the chain, the proofs and altered proofs into OUT for lean/Node.lean, and the seal's files for
//! the terminal block proof.
use module::host::{Bundle, Host, Stamp};
use module::registry::*;
use module::scenario::{self, Kind};
use module::system::{check, load, write_seal, Timed};
use prover::hash::{bytes_of, plain};
use prover::node::Object;
use tower::bundle::{self, Block, Body};
use tower::wire;
use trees::net::Net;

fn record(out: &mut Vec<u8>, x: &[u8]) {
    out.extend((x.len() as u64).to_le_bytes());
    out.extend(x);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (eight, dir) = (a[1] == "eight", &a[2]);
    let write = |name: &str, x: &[u8]| std::fs::write(format!("{}/{name}", a[3]), x).unwrap();
    let (ledger, net) = (scenario::ledger(if eight { 16 } else { 2 }), Net::test());
    let system = load(&net, dir, &a[1]);

    // The tip lies in epoch 2. Notes are born in epochs 0 to 2, and anchors lie in epochs 1 and 2.
    let tip = 8800;
    let kind = |groups, t, members, born, anchor| Kind { groups, t, members, born, anchor };
    let mut kinds = vec![kind(1, 2, 3, 5, tip), kind(2, 1, 1, 4200, tip - 1), kind(3, 2, 2, 8300, tip - 50)];
    if eight {
        kinds.extend([kind(1, 3, 3, 5, tip - 200), kind(2, 4, 5, 5, tip), kind(1, 16, 16, 5, tip)]);
    }
    kinds.extend((0..18).map(|i| kind(1, 1, 1, 400 * i, tip - 40 * i)));
    let mut blocks = vec![];
    let mut see = |b: &Block, c: &tower::archive::Archive| {
        blocks.extend(bytes_of(&[c.state.tip().word, b.digest(&ledger)].concat()));
        record(&mut blocks, &wire::block(&ledger, b));
    };
    let (chain, paid) = scenario::run(&ledger, tip, 300, &kinds, &mut see);
    let body =
        |b: &Bundle| -> Body { paid.iter().map(|p| &p.version.body).find(|y| y.head.txid(&ledger) == b.txid).unwrap().clone() };
    let anchor = |len: u64| chain.anchor(len).unwrap().word;

    // Each test: block form, expected verdict, anchor, the stamp's bytes without evidence, and the evidence.
    let (mut tests, mut refused) = (vec![], [0, 0]);
    let mut test = |bundles: &[Bundle], len: u64, block: bool, evidence: &[u8], good: bool| {
        let verdict = check(&system, &net, bundles, &anchor(len), block, evidence);
        assert_eq!(verdict, good);
        refused = [refused[0] + !verdict as usize, refused[1] + !good as usize];
        let stamp =
            bundle::Stamp { bodies: bundles.iter().map(body).collect(), anchors: vec![len; bundles.len()], evidence: vec![] };
        tests.extend([block as u8, good as u8]);
        record(&mut tests, &wire::block(&ledger, &Block { stamps: vec![stamp], mints: vec![] }));
        record(&mut tests, evidence);
    };
    let mut h = Host::new(&ledger, &net, &chain, Timed { system: &system, times: vec![] });
    let mut show = |h: &mut Host<Timed>, name: &str, s: Option<Stamp<Object>>| {
        let s = s.unwrap();
        let (len, block, e) = (s.node.anchor.unwrap(), s.node.id == SEAL, s.node.object.bytes());
        test(&s.bundles, len, block, &e, true);
        test(&s.bundles, len - 1, block, &e, false);
        test(&s.bundles, len, !block, &e, false);
        if s.bundles.len() > 1 {
            test(&s.bundles[1..], len, block, &e, false);
        }
        for at in [5, 1030, 1040, 4000, e.len() / 2, e.len() - 1] {
            let mut x = e.clone();
            x[at] ^= 4;
            test(&s.bundles, len, block, &x, false);
        }
        let names: Vec<&str> = h.steps.drain(..).map(|i| system.proofs.frames.spec(i).name).collect();
        let steps = if names.len() > 12 { format!("{} steps", names.len()) } else { names.join(" ") };
        println!("{name}: {steps}; {} bundles, {} bytes, accepted", s.bundles.len(), e.len());
        s
    };

    let mut stamps = vec![];
    for (k, p) in kinds.iter().zip(&paid) {
        let value = h.prove_value(&p.version);
        let reads: usize = p.version.witnesses.iter().map(|w| w.0.history.reads.len()).sum();
        let s = h.release(&p.version, value, &p.signatures);
        stamps.push(show(&mut h, &format!("pay ({} groups, {} of {}, {reads} reads)", k.groups, k.t, k.members), s));
    }
    let all = |_: &Bundle| true;
    let (first, rest) = stamps.split_at(kinds.len() - 18);
    let s = h.merge(tip, &rest[17], None, all);
    show(&mut h, "lift across an epoch", s);
    let s = h.merge(tip, &first[0], Some(&first[1]), all);
    let mut few = show(&mut h, "merge two bundles", s);
    for x in &first[2..] {
        let s = h.merge(tip, &few, Some(x), all);
        few = show(&mut h, "add a bundle", s);
    }
    let s = h.gather(tip - 1, &rest[1..]);
    let many = show(&mut h, "gather", s);
    let s = h.merge(tip, &many, Some(&few), all);
    let both = show(&mut h, "merge two chains", s);
    let s = h.merge(tip, &both, Some(&few), |b| *b != many.bundles[3]);
    let most = show(&mut h, "merge with duplicates, dropping a bundle", s);
    let s = h.merge(tip, &both, None, |b| *b == many.bundles[3]);
    let one = show(&mut h, "unmerge to one bundle", s);
    let mut sealed = vec![];
    for s in [&most, &one] {
        let fresh = h.merge(tip, s, None, all);
        let fresh = show(&mut h, "rerandomize", fresh);
        let seal = h.seal(&fresh);
        sealed.push((show(&mut h, "seal", seal), fresh));
    }
    println!("altered statements and proofs refused: {} of {}", refused[0], refused[1]);

    // The block holds the digest of the byte 1 and the seal.
    let (mut block, mut store) = (Block::default(), vec![]);
    for (s, _) in &sealed {
        let blob = [vec![1], s.node.object.bytes()].concat();
        let (bodies, evidence) = (s.bundles.iter().map(body).collect(), bytes_of(&plain(&blob)).to_vec());
        block.stamps.push(bundle::Stamp { bodies, anchors: vec![tip; s.bundles.len()], evidence });
        record(&mut store, &blob);
    }
    block.sort(&ledger);
    let mut next = chain.clone();
    println!("the block under the rules on the state: {:?}", next.push(&ledger, &block).map(|_| "taken"));
    see(&block, &next);
    write("chain", &blocks);
    write("store", &store);
    write("tests", &tests);

    // For the terminal: the statement, the seal's assignment, and what the registry key hashes.
    for (i, (s, child)) in sealed.iter().enumerate() {
        write_seal(&system, &format!("{}/{i}", a[3]), &anchor(tip), &s.bundles, &child.node.object, &s.node.object);
    }
    let line = |s: &prover::node::Spec| {
        let numbers = [&[s.id, s.rank, s.rank, s.slots.len() as u64, s.iota as u64][..], &s.shape.words_hashed()].concat();
        format!("{} {}\n", s.name, numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(" "))
    };
    write("spec", system.proofs.frames.specs.iter().map(line).collect::<String>().as_bytes());
    let k = prover::registry::block_file();
    write("tail", bytes_of(&k[k.len() - 8..]));
    write("tag", bytes_of(&[[u64::from_le_bytes(*b"pq-hash\0"), 0, 0, net.net], net.chid].concat()));
}
