//! chain [epochs=1017] [old=4] [full=0] [payments=75] [script=tower.sh scratch=DIR]
//! Runs seed-only wallets, devices, a miner and a validator on one chain from genesis. Without a script the proofs are ideal.
mod world;

use ledger::backend::*;
use ledger::history::*;
use ledger::net::Net;
use ledger::node::{Node, Refusal};
use ledger::pool::Section;
use ledger::synthetic::*;
use ledger::wallet::*;
use ledger::wire;
use ledger::word::*;
use std::cell::Cell;
use world::*;

/// Advice from a server that lies in one way.
struct Liar<'a>(FromArchive<'a>, u8);

impl Advice for Liar<'_> {
    fn path(&self, leaf: &W) -> Option<Path> {
        let mut p = self.0.path(leaf)?;
        p[30].1[0] ^= (self.1 == 0) as u64;
        Some(p)
    }
    fn history(&self, ps: &[Keyed]) -> Option<History> {
        let mut h = self.0.history(ps)?;
        match self.1 {
            1 => h.reads[0].ws[6][0] ^= 1,
            2 => drop(h.reads.remove(1)),
            _ => (),
        }
        Some(h)
    }
    fn unspent(&self, _: W) -> bool {
        true
    }
}

/// Advice for notes that were spent in epoch 0: the read of that epoch opens the gap below the nullifier.
struct Forger<'a>(FromArchive<'a>);

impl Advice for Forger<'_> {
    fn path(&self, leaf: &W) -> Option<Path> {
        self.0.path(leaf)
    }
    fn history(&self, ps: &[Keyed]) -> Option<History> {
        let (net, trees) = (self.0 .0, &self.0 .1.trees);
        let later: Vec<Keyed> = ps.iter().map(|p| (p.0, p.1, 1)).collect();
        let mut h = self.0.history(&later)?;
        let out = 3 * net.p.depth + 6;
        for (j, p) in ps.iter().enumerate().filter(|y| y.1 .0) {
            let (i, ka) = (h.reads.iter().position(|r| r.bs[out + j])?, h_ka(net, &p.1));
            h.reads[i].bs[out + j] = false;
            h.reads.insert(i + 1, trees[0].read_at(net, ka, trees[0].rank(&h_fin(&ka, 0)), true, Some(j)));
            h.ports[j].ns[0] = 0;
        }
        Some(h)
    }
    fn unspent(&self, _: W) -> bool {
        true
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let text = |k: &str| args.iter().find_map(|a| a.strip_prefix(k)?.strip_prefix('='));
    let arg = |k: &str, default: u64| text(k).map_or(default, |x| x.parse().unwrap());
    let net = &Net::standard();
    let (ideal, programs) = (Ideal::new(net), text("script").map(|s| Programs { net, script: s.into(), dir: text("scratch").unwrap().into() }));
    let backend: &dyn Backend = programs.as_ref().map_or(&ideal, |p| p);
    let w = &mut World { net, node: Node::new(net, ISSUANCE), backend, mailbox: vec![], coins: Coins::new(3, 0), recent: vec![], issued: 0, last_proof: 0, forgetful: false };
    let failures = Cell::new(0);
    let expect = |what: &str, got: String, want: &str| {
        failures.set(failures.get() + (got != want) as usize);
        println!("{what}: {got}{}", if got == want { "" } else { "  UNEXPECTED" });
    };
    let taken = |r: Result<(), Refusal>| r.map_or_else(|e| format!("refused, {e:?}"), |_| "mined".to_string());
    let made = |b: bool| if b { "released" } else { "not released" }.to_string();
    let admitted = |w: &World, p: &Option<Pending>| match p {
        None => "no proof".to_string(),
        Some(p) => if w.admits(p) { "admitted" } else { "refused" }.to_string(),
    };
    let (epochs, old, e_len) = (arg("epochs", 1017), arg("old", 4) as usize, net.epoch_len());
    let [alice, bob, carol, dave] = [1, 2, 3, 4].map(|s| Owner::single(net, num(s)));
    let shared = Owner::shared(net, &[num(5), num(6), num(7)], 2, num(1));

    println!("-- epoch 0: coinbases, a deposit, a first spend");
    w.wait(5);
    let key = ledger::device::Device::new(net, &alice.seeds[0]).transparent_key(0).vk;
    let coin = w.coinbase(key, 500_000, &bob, &[60_000; 8]);
    w.coinbase(key, 0, &carol, &[70_000; 4]);
    w.coinbase(key, 0, &shared, &[80_000; 2]);
    let section = Section { inputs: vec![coin], coins: vec![(key, 99_000)], ..Section::default() };
    let own = alice.account.address(net, 0).pk(net);
    let outputs = (0..4).map(|_| (own, 100_000, w.coins.word())).collect();
    let q = Payment { outputs, vbal: -401_000, feemax: FEEMAX, change_pk: own, id: coin.0, transparent: section.digest(net), ..Payment::default() };
    let a = w.approve(&alice, &q, Some(section), &[0]).unwrap();
    let deposit = w.release(&a, 2, 500).unwrap();
    let mut unsigned = deposit.clone();
    let signature = &mut unsigned.section.as_mut().unwrap().signatures[0];
    let mut altered = signature.to_bytes();
    altered[32] ^= 1;
    *signature = ledger::signer::Signature::from_bytes(&altered).unwrap();
    expect("deposit with an altered transparent signature", taken(w.mine(&[&unsigned])), "refused, Rule((6))");
    expect("deposit under a one-time key", taken(w.mine(&[&deposit])), "mined");
    expect("the deposit again", taken(w.mine(&[&deposit])), "refused, Rule(p0)");
    let early = w.notes(&bob)[..2].to_vec();
    let q = w.payment(&bob, &early, &dave, 30_000);
    let first = w.approve(&bob, &q, None, &[0]).unwrap();
    let p = w.release(&first, 2, 500).unwrap();
    expect("spend of two mints", taken(w.mine(&[&p])), "mined");

    for e in 1..epochs {
        w.wait(e * e_len + e_len / 2);
        w.filler(300);
        if e == 1 && arg("full", 0) == 1 {
            w.next_epoch(0);
            let start = std::time::Instant::now();
            (0..e_len).for_each(|_| w.filler(24_000));
            w.wait(w.height() + 300);
            let tree = w.node.chain.trees.last().unwrap();
            println!("epoch {} is full: {} words, {} levels above the leaves", tree.epoch, tree.words.len(), tree.lambda() + 1);
            eprintln!("the full epoch took {:.0} s", start.elapsed().as_secs_f64());
        }
    }
    w.wait(epochs * e_len + 1000);
    println!("-- height {}, {:.1} years at 75 s a block, {} epoch trees", w.height(), w.height() as f64 * 75.0 / 31_557_600.0, w.node.chain.trees.len());

    // Old and new notes.
    let notes: Vec<_> = w.notes(&alice).into_iter().filter(|n| n.1.v == 100_000).collect();
    let q = w.payment(&alice, &notes[..2], &dave, 150_000);
    let (a, twin) = (w.approve(&alice, &q, None, &[0]).unwrap(), w.approve(&alice, &q, None, &[0]).unwrap());
    for (lie, what) in ["a false path", "a false node in a read", "a read withheld"].iter().enumerate() {
        let liar = Liar(FromArchive(net, &w.node.chain, w.height()), lie as u8);
        let v = a.plan.version(net, &a.account, w.node.chain.state.tip(), &liar, &a.rows, 500);
        expect(&format!("server gives {what}"), made(v.is_some()), "not released");
    }
    let (p, rival) = (w.release(&a, 10, 500), w.release(&twin, 10, 500).unwrap());
    expect("wallet proofs for two old notes", admitted(w, &p), "admitted");
    let p = p.unwrap();
    println!("   {} reads, body {} bytes, wallet proofs {} bytes", p.reads, wire::body(&p.body).len(), p.proofs[0].len());
    let raised = w.release(&a, 10, 900).unwrap();
    expect("two old notes, fee raised under the same signature", taken(w.mine(&[&raised])), "mined");
    println!("   evidence {} bytes", w.last_proof);
    expect("the version at the lower fee", taken(w.mine(&[&p])), "refused, Rule(p0)");
    expect("a clone's spend in the same epoch", taken(w.mine(&[&rival])), "refused, Rule(p0)");
    w.wait(w.height() + 3);
    let young: Vec<_> = w.notes(&dave).into_iter().filter(|n| n.1.v == 150_000).collect();
    let q = w.payment(&dave, &young, &alice, 1_000);
    let a = w.approve(&dave, &q, None, &[0]).unwrap();
    expect("a note younger than the anchor", made(w.release(&a, 10, 500).is_some()), "not released");
    let p = w.release(&a, 1, 500).unwrap();
    println!("   {} reads, body {} bytes", p.reads, wire::body(&p.body).len());
    expect("a new note", taken(w.mine(&[&p])), "mined");

    // Reorganizations.
    let before = format!("{:?}", w.node.chain.state.fingerprint());
    let q = w.payment(&alice, &notes[2..3], &dave, 5_000);
    let a = w.approve(&alice, &q, None, &[0]).unwrap();
    let deep = w.release(&a, 3, 500).unwrap();
    w.wait(w.height() + 2);
    let shallow = w.release(&a, 0, 500).unwrap();
    expect("a payment at the tip's anchor", taken(w.mine(&[&shallow])), "mined");
    w.undo(3);
    expect("state after undoing three blocks", (before == format!("{:?}", w.node.chain.state.fingerprint())).to_string(), "true");
    w.coinbase(key, 1, &dave, &[5]);
    w.wait(w.height() + 3);
    expect("the version whose anchor was lost", taken(w.mine(&[&shallow])), "refused, Proof");
    expect("the version on a deeper anchor", taken(w.mine(&[&deep])), "mined");

    // A withdrawal that fills the history proof, a shared account, and a bundle of three groups.
    let full = w.notes(&carol);
    let out = |n: usize| Section { coins: vec![(key, 70_000 * n as u64 - FEEMAX)], ..Section::default() };
    let withdraw = |n: usize| Payment {
        inputs: full[..n].to_vec(), vbal: (70_000 * n as u64 - FEEMAX) as i64, feemax: FEEMAX, change_pk: full[0].1.pk,
        transparent: out(n).digest(net), ..Payment::default()
    };
    if old < 4 {
        let a = w.approve(&carol, &withdraw(old + 1), Some(out(old + 1)), &[0]).unwrap();
        expect(&format!("{} old notes in one group", old + 1), made(w.release(&a, 5, 500).is_some()), "not released");
    }
    let a = w.approve(&carol, &withdraw(old), Some(out(old)), &[0]).unwrap();
    let p1 = w.release(&a, 5, 500).unwrap();
    println!("   withdrawal of {old} old notes: {} reads of {}", p1.reads, net.p.k);
    let q = w.payment(&shared, &w.notes(&shared), &dave, 100_000);
    let alone = w.approve(&shared, &q, None, &[1]).unwrap();
    expect("shared account, one member of the two needed", admitted(w, &w.release(&alone, 5, 500)), "refused");
    let a = w.approve(&shared, &q, None, &[0, 2]).unwrap();
    let p2 = w.release(&a, 700, 500).unwrap();
    let mut q = w.payment(&bob, &w.notes(&bob)[..3], &dave, 10_000);
    q.outputs.extend((0..4).map(|_| (own, 0, w.coins.word())));
    let a = w.approve(&bob, &q, None, &[0]).unwrap();
    let p3 = w.release(&a, 5, 500).unwrap();
    println!("   anchors of epochs {}, {} and {}; the last bundle has {} groups", p1.body.e, p2.body.e, p3.body.e, p3.proofs.len());
    let x = w.block(&[&p1, &p2, &p3]);
    let mut y = x.clone();
    y.0.anchor[0] ^= 1;
    expect("header with another anchor", taken(w.offer(&y)), "refused, Header");
    y = x.clone();
    y.1[20] ^= 1;
    expect("bytes that are not the header's", taken(w.offer(&y)), "refused, OtherBytes");
    let edited = |f: &dyn Fn(&mut ledger::bundle::Block)| {
        let mut b = wire::parse_block(net, &x.1).unwrap();
        f(&mut b);
        (ledger::node::Header { shielded: b.digest(net), ..x.0 }, wire::block(net, &b), x.2.clone())
    };
    expect("bodies out of order", taken(w.offer(&edited(&|b| b.stamps[0].bodies.swap(0, 1)))), "refused, Sorted");
    expect("anchor not held", taken(w.offer(&edited(&|b| b.stamps[0].anchors.fill(7)))), "refused, Anchor");
    expect("evidence above the limit", taken(w.offer(&edited(&|b| b.stamps[0].evidence.resize(1 + (1 << 21), 0)))), "refused, Size");
    expect("a bit of the block proof flipped", taken(w.offer(&edited(&|b| b.stamps[0].evidence[40] ^= 1))), "refused, Proof");
    expect("a byte left over", taken(w.offer(&edited(&|b| b.stamps[0].evidence.push(0)))), "refused, Proof");
    expect("bare wallet proofs as evidence", taken(w.offer(&edited(&|b| b.stamps[0].evidence = [vec![1], p1.proofs.concat()].concat()))), "refused, Proof");
    expect("fee changed under the block proof", taken(w.offer(&edited(&|b| b.stamps[0].bodies[0].fee -= 1))), "refused, Proof");
    expect("withdrawal, shared account and three groups", taken(w.mine(&[&p1, &p2, &p3])), "mined");

    // Drops, expiry and e_max.
    let q = w.payment(&alice, &notes[3..], &dave, 5_000);
    let a = w.approve(&alice, &q, None, &[0]).unwrap();
    let q = w.payment(&bob, &w.notes(&bob)[..1], &dave, 5_000);
    let lapsing = w.approve(&bob, &q, None, &[0]).unwrap();
    let dropped = w.release(&a, 5, 500).unwrap();
    w.next_epoch(700);
    expect("a clone's spend in the next epoch", taken(w.mine(&[&rival])), "refused, Rule(p0)");
    let again = w.release(&a, 5, 500).unwrap();
    w.next_epoch(0);
    expect("a dropped version after its expiry", taken(w.mine(&[&dropped])), "refused, Rule(age)");
    expect("the same plan proved again an epoch later", taken(w.mine(&[&again])), "mined");
    w.next_epoch(600);
    expect("an approval past e_max", made(w.release(&lapsing, 5, 500).is_some()), "not released");

    // Clones of spent notes, and false witnesses.
    let q = w.payment(&bob, &early, &dave, 30_000);
    expect("plan on notes spent in epoch 0", made(w.approve(&bob, &q, None, &[0]).is_some()), "not released");
    w.forgetful = true;
    let clone = w.approve(&bob, &q, None, &[0]).unwrap();
    w.forgetful = false;
    let forger = Forger(FromArchive(net, &w.node.chain, w.height()));
    expect("a clone that is told they are unspent", made(clone.plan.version(net, &clone.account, w.node.chain.state.tip(), &forger, &clone.rows, 500).is_some()), "not released");
    let v = clone.plan.untested(net, &clone.account, w.node.chain.state.tip(), &forger, &clone.rows, 500).unwrap();
    let p = w.prove(&clone, &v, &v.witnessed(net, &clone.signatures));
    expect("its proofs from a forged read", admitted(w, &p), "refused");
    if let Some(p) = p {
        expect("   a block with it, which the miner cannot prove", taken(w.mine(&[&p])), "refused, Proof");
    }
    let q = w.payment(&dave, &w.notes(&dave)[..1], &alice, 1_000);
    let a = w.approve(&dave, &q, None, &[0]).unwrap();
    let v = w.version(&a, w.height() - 5, 500).unwrap();
    let spend = v.witnesses[0].0.pos.iter().position(|p| p.spend).unwrap();
    let faults: [(&str, &dyn Fn(&mut ledger::vars::Witnessed)); 6] = [
        ("value of the input", &|y| y.v.1.pos[spend].v += 1),
        ("path", &|y| y.v.1.pos[spend].path[3].1[0] ^= 1),
        ("no port picked", &|y| y.v.1.history.picks[spend].bs.fill(false)),
        ("gap beside the nullifier", &|y| {
            let r = &mut y.v.1.history.reads[0];
            (r.bs[1], r.bs[2]) = (!r.bs[1] && !r.bs[2], r.bs[1]);
        }),
        ("a read dropped", &|y| drop(y.v.1.history.reads.remove(1))),
        ("signature on another message", &|y| y.signatures = lapsing.signatures.clone()),
    ];
    for (what, f) in faults {
        let mut groups = v.witnessed(net, &a.signatures);
        f(&mut groups[0]);
        let p = w.prove(&a, &v, &groups);
        expect(&format!("false witness, {what}"), admitted(w, &p), "refused");
        if let Some(p) = p {
            expect("   a block with it, which the miner cannot prove", taken(w.mine(&[&p])), "refused, Proof");
        }
    }

    // Restore from the seed; a light host.
    let restored = Owner::single(net, num(4));
    let found = w.notes(&restored);
    println!("   restored from the seed: {} notes, value {}", found.len(), found.iter().map(|n| n.1.v).sum::<u64>());
    let light = |w: &World, o: &Owner, n: &(u64, Note)| {
        let (k, chain) = (o.account.address(net, n.0), &w.node.chain);
        let path = chain.path(net, w.height(), &n.1.cm(net)).unwrap();
        let mut ps = vec![(false, ZERO, 0); net.p.c];
        ps[0] = (true, k.mk(net, &n.1), chain.block_of(&n.1.cm(net)).unwrap() / e_len);
        chain.history(net, w.height(), &ps).is_some_and(|h| accept_light(net, &chain.state, &k, &n.1, &path, &h)).to_string()
    };
    expect("light host credits an unspent note", light(w, &restored, &found[0]), "true");
    let q = w.payment(&restored, &found[..2], &alice, 1_000);
    let a = w.approve(&restored, &q, None, &[0]).unwrap();
    let p = w.release(&a, 5, 500).unwrap();
    expect("spend after the restore", taken(w.mine(&[&p])), "mined");
    expect("light host credits the note just spent", light(w, &restored, &found[0]), "false");
    expect("light host credits a note spent in epoch 0", light(w, &bob, &early[0]), "false");

    // A block of many payments, on anchors of two epochs.
    let count = arg("payments", 75);
    let payers: Vec<Owner> = (0..count).map(|i| Owner::single(net, num(100 + i))).collect();
    for o in &payers {
        w.coinbase(key, 0, o, &[40_000; 2]);
    }
    w.next_epoch(3000);
    let mut pending = vec![];
    for o in &payers {
        let q = w.payment(o, &w.notes(o), &alice, 50_000);
        let a = w.approve(o, &q, None, &[0]).unwrap();
        let depth = w.coins.below(5000);
        pending.push(w.release(&a, depth, 500).unwrap());
    }
    let all: Vec<&Pending> = pending.iter().collect();
    let (bytes, evidence) = (w.block(&all).1.len(), w.last_proof);
    expect(&format!("block of {count} payments"), taken(w.mine(&all)), "mined");
    println!("   {bytes} bytes, evidence {evidence} bytes, {} bytes a payment", bytes as u64 / count);

    let pool = &w.node.pool;
    let unspent: u64 = [&alice, &bob, &carol, &dave, &shared].into_iter().chain(&payers).flat_map(|o| w.notes(o)).map(|n| n.1.v).sum();
    expect("unspent notes add up to the pool's counter", (unspent as i128 == pool.counter).to_string(), "true");
    let coins: u64 = pool.coins.values().map(|c| c.1).sum();
    println!("   issued {}, notes {unspent}, coins {coins}, fees not claimed {}", w.issued, w.issued - unspent - coins);
    println!("height {}, {} unexpected", w.height(), failures.get());
    if failures.get() > 0 {
        std::process::exit(1);
    }
}
