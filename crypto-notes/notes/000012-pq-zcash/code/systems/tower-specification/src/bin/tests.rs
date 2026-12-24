//! Known answers, sizes on the wire, the signer, the table of branches, and sweeps over schedules on small parameters.
use ledger::archive::Archive;
use ledger::bundle::*;
use ledger::device::*;
use ledger::net::{table_ok, Net, Params};
use ledger::node::{Header, Node};
use ledger::pool::{self, PoolBlock, Section};
use ledger::signer::*;
use ledger::statement::unlift;
use ledger::synthetic::*;
use ledger::tower::{self, Claim};
use ledger::wallet::*;
use ledger::word::*;
use ledger::{blake3, keccak, wire};

fn known_answers() {
    let input: Vec<u8> = (0..5121).map(|i| (i % 251) as u8).collect();
    let b3 = [
        (0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
        (1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
        (5121, "628bd2cb2004694adaab7bbd778a25df25c47b9d4155a55f8fbd79f2fe154cff"),
    ];
    println!("BLAKE3 vectors: {}", b3.iter().all(|v| hex(&blake3::hash(&input[..v.0])) == v.1));
    let turbo = "1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c";
    println!("TurboSHAKE128 vector: {}", hex(&keccak::turboshake128(&[], 0x1f)) == turbo);
    let cshake = "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd1";
    println!("cSHAKE256 vector: {}", hex(&keccak::cshake256(b"Email Signature", &[0, 1, 2, 3])) == cshake);
    let (k, q) = ([1, 2, 3, 4], [[5; 4], [6; 4], [7; 4], [8; 4]]);
    let message = [limbs_to_bytes(&[&k[..], q.as_flattened()].concat()), (4u64 << 48).to_le_bytes()[..7].to_vec()].concat();
    println!("G is TurboSHAKE128 of 167 bytes: {}", keccak::turbo_block(&k, &q, 0xab04 << 48) == keccak::turboshake128(&message, 0x2b));
}

fn signer() {
    let scheme = Scheme::new(&Net::standard().chain_id);
    let (key, m) = (scheme.keygen(&num(1)), num(2));
    let bytes = key.sign(&m).unwrap().to_bytes();
    let verifies = |b: &[u8]| Signature::from_bytes(b).is_some_and(|s| scheme.verify(&key.vk, &m, &s));
    let flips = (0..bytes.len()).filter(|i| {
        let mut b = bytes.clone();
        b[*i] ^= 1 << (i % 8);
        verifies(&b)
    });
    println!("signature: {} bytes, accepted {}, with one bit flipped in each byte accepted {}", bytes.len(), verifies(&bytes), flips.count());
    let keys: Vec<Key> = (0..1000).map(|i| scheme.keygen(&num(i))).collect();
    let start = std::time::Instant::now();
    let signed: Vec<Signature> = keys.iter().map(|k| k.sign(&m).unwrap()).collect();
    eprintln!("signing takes {:.2} ms", start.elapsed().as_secs_f64());
    let good = signed.iter().zip(&keys).filter(|(s, k)| scheme.verify(&k.vk, &m, s) && scheme.fits_circuit(&k.vk, &m, s));
    println!("1,000 keys: {} signatures verify and fit the circuit", good.count());
    #[cfg(not(feature = "graded"))]
    println!("tries a layer: {}", signed.iter().flat_map(|s| &s.layers).map(|y| y.counter + 1).sum::<u64>() / 12_000);
}

/// A chain with notes of one owner, minted in block 1.
fn funded(net: &Net, notes: u64) -> (Archive, Owner, Vec<(u64, Note)>) {
    let (mut chain, owner) = (Archive::new(net), Owner::single(net, num(1)));
    chain.keep = 1 << 20;
    chain.extend_to(net, 1);
    let made: Vec<(Mint, Note)> = (0..notes).map(|i| owner.mint(net, 0, num(1 + i), num(100 + i), 1000)).collect();
    chain.push(net, &Block { stamps: vec![], mints: made.iter().map(|y| y.0).collect() }).unwrap();
    (chain, owner, made.iter().map(|y| (0, y.1)).collect())
}

/// A version that spends `inputs` at this anchor, by a wallet that takes them as unspent.
fn spend(net: &Net, chain: &Archive, o: &Owner, inputs: &[(u64, Note)], anchor: u64, fresh: u64) -> Option<Version> {
    struct Blind<'a>(FromArchive<'a>);
    impl Advice for Blind<'_> {
        fn path(&self, leaf: &W) -> Option<Path> {
            self.0.path(leaf)
        }
        fn history(&self, ps: &[ledger::history::Keyed]) -> Option<ledger::history::History> {
            self.0.history(ps)
        }
        fn unspent(&self, _: W) -> bool {
            true
        }
    }
    let own = o.account.address(net, 1).pk(net);
    let rest = 1000 * inputs.len() as u64 - 510;
    let q = Payment { inputs: inputs.to_vec(), outputs: vec![(num(7), 500, num(8)), (own, rest, num(9))], feemax: 10, change_pk: own, ..Payment::default() };
    let plan = plan(net, &o.account, &|_| true, net.ep(anchor), &q, num(fresh), &one_time_avk(net))?;
    plan.version(net, &o.account, chain.anchor(anchor)?, &Blind(FromArchive(net, chain, anchor)), &o.quorum.rows(net, &[0]), 5)
}

fn block_of(v: &Version) -> Block {
    Block { stamps: vec![Stamp { bodies: vec![v.body.clone()], anchors: vec![v.anchor.len], evidence: vec![] }], mints: vec![] }
}

fn sizes() {
    for fold in [false, true] {
        let net = &Net::new(Params { fold, ..Params::standard() });
        let (chain, owner, notes) = funded(net, 2);
        let size = |k: usize| wire::body(&spend(net, &chain, &owner, &notes[..k], 2, 0).unwrap().body).len();
        println!("body with a payee and change, folded {fold}: one input {} bytes, two inputs {} bytes", size(1), size(2));
    }
    let limit = Params::standard().body_limit;
    println!("payments of 348 bytes within the size limit: {}, or {} a second at 75 s", (limit - 19) / 348, (limit - 19) / 348 / 75);
}

fn branches() {
    let p = Params::standard;
    let next = |f: fn(&mut Params)| {
        let mut q = Params { branch: 2, ..p() };
        f(&mut q);
        table_ok(&[(0, p()), (9, q)])
    };
    let refused: [fn(&mut Params); 9] = [
        |q| q.branch = 1, |q| q.lag = 511, |q| q.k = 1024, |q| q.r = 1, |q| q.max_n = 8784, |q| q.c = 9, |q| q.room = 8190,
        |q| q.room = 1 << 18, |q| q.cap = 1023,
    ];
    println!("table of branches: K raised {}, nine faulty rows taken {}, first height 1 {}",
             next(|q| q.k = 16384), refused.iter().filter(|f| next(**f)).count(), table_ok(&[(1, p())]));
}

fn small(two_word: bool, shift: u64) -> Net {
    let (lag, margin) = if two_word { (0, shift) } else { (shift, 1) };
    Net::new(Params { lg_e: 2, lag, margin, two_word, d_i: 5, d_h: 6, room: 16, max_n: 5, k: 32, depth: 2, window: 0, ..Params::standard() })
}

/// A note born in any block is spent on any anchor, and again on any later pair of height and anchor.
fn respends(net: &Net) {
    let (mut schedules, mut wins, mut refused_live, mut taken_dead, mut lifts, mut bad_lifts) = (0, 0, 0, 0, 0, 0);
    for born in 1..10 {
        let (mut base, owner) = (Archive::new(net), Owner::single(net, num(1)));
        base.keep = 1 << 20;
        base.extend_to(net, born);
        let (mint, note) = owner.mint(net, 0, num(1), num(2), 1000);
        base.push(net, &Block { stamps: vec![], mints: vec![mint] }).unwrap();
        for t1 in born + 1..born + 12 {
            base.extend_to(net, t1);
            for h1 in born + 1..=t1 {
                let mut chain = base.clone();
                let taken = chain.push(net, &block_of(&spend(net, &base, &owner, &[(0, note)], h1, 0).unwrap())).is_ok();
                let live = t1 <= net.exp(net.ep(h1));
                refused_live += (live && !taken) as u32;
                taken_dead += (!live && taken) as u32;
                if live && h1 < t1 && net.ep(t1) <= net.ep(h1) + 1 {
                    let l = base.lift(net, h1, t1).unwrap();
                    lifts += 1;
                    bad_lifts += (unlift(net, base.state.tip().word, &[l]) != Ok(base.anchor(h1).unwrap().word)) as u32;
                }
                for t2 in (t1 + 1..t1 + 16).filter(|_| taken) {
                    chain.extend_to(net, t2);
                    for h2 in (born + 1).max(t2.saturating_sub(9))..=t2 {
                        schedules += 1;
                        wins += spend(net, &chain, &owner, &[(0, note)], h2, 1).is_some_and(|v| chain.clone().push(net, &block_of(&v)).is_ok()) as u32;
                    }
                }
            }
        }
    }
    println!("two-word {}, lag {}, margin {}: {schedules} schedules, second spends {wins}, live versions refused {refused_live}, expired taken {taken_dead}, lifts {lifts}, failed {bad_lifts}",
             net.p.two_word, net.p.lag, net.p.margin);
}

/// A busy chain is undone block by block, and each state is compared with the one recorded on the way up.
fn undo(net: &Net, blocks: u64) {
    let (mut chain, mut coins, mut log) = (Archive::new(net), Coins::new(4, 0), vec![]);
    for h in 0..blocks {
        let mut b = Block { stamps: filler(net, &mut coins, &chain, (h % 3) * 2), mints: vec![] };
        if let Some(y) = b.stamps.first_mut().filter(|_| h % 2 == 0 && net.ep(h) > 0 && h <= net.exp(net.ep(h) - 1)) {
            y.bodies[0].e -= 1;
        }
        let before = blake3::hash(format!("{:?}", chain.state.fingerprint()).as_bytes());
        let trees = chain.trees.len();
        log.push((chain.push(net, &b).unwrap(), b, before, trees));
    }
    let mut mismatches = 0;
    for (u, b, before, trees) in log.into_iter().rev() {
        chain.pop(net, &b, u);
        mismatches += (before != blake3::hash(format!("{:?}", chain.state.fingerprint()).as_bytes()) || trees != chain.trees.len()) as u32;
    }
    println!("two-word {}: {blocks} blocks undone, mismatches {mismatches}", net.p.two_word);
}

/// How long a version lives, over all anchors of an epoch, and what the policy does with it.
fn policy() {
    use ledger::policy::*;
    let net = &Net::standard();
    let e = net.epoch_len();
    let life = || (5 * e..6 * e).map(|a| net.exp(net.ep(a)) + 1 - a);
    println!("a version can be mined in {} to {} blocks from its anchor; E - lag = {}, 2E - lag - 1 = {}",
             life().min().unwrap(), life().max().unwrap(), e - net.p.lag, 2 * e - net.p.lag - 1);
    let same_epoch = (5 * e..6 * e).step_by(7).all(|a| {
        (a..=net.exp(net.ep(a))).step_by(11).all(|n| match next(net, n + 10, 10, Some((a, false)), false) {
            Next::ProveAt(b) => n + 10 > net.exp(net.ep(a)) || net.ep(b) == net.ep(a),
            Next::Resend => false,
        })
    });
    println!("a live version whose anchor is lost is proved again in its epoch: {same_epoch}");
    let tip = 5 * e + 1000;
    let locked = (tip..).find(|n| may_replan(net, *n, net.ep(tip) + 2, &[1], &[2])).unwrap() - tip;
    println!("inputs stay locked for {locked} blocks, or {:.1} days, after a plan at offset 1,000", locked as f64 * 75.0 / 86400.0);
}

/// Short strings that announce long lists.
fn hostile_lengths() {
    let net = &Net::standard();
    let body = [&[1u8, 0, 1, 0, 0, 0, 255, 255, 0][..], &[0; 12]].concat();
    let cases = [vec![255, 255], vec![1, 0, 255, 255, 255, 255], vec![0, 0, 255, 255, 255, 255], body];
    let pool = [limbs_to_bytes(&[u64::MAX, 1]), [limbs_to_bytes(&[0, 1]), vec![1], limbs_to_bytes(&[u64::MAX >> 3, 0, 0, 0])].concat()];
    let parsed = cases.iter().filter(|x| wire::parse_block(net, x).is_some()).count() + pool.iter().filter(|x| ledger::pool::PoolBlock::parse(x).is_some()).count();
    println!("six short strings with the largest counts: {parsed} parsed");
}

/// What the design allows, though a user may not want it.
fn by_design() {
    let net = &Net::standard();
    let (mut chain, owner, notes) = funded(net, 2);
    let (a, b) = (spend(net, &chain, &owner, &notes[..1], 2, 0).unwrap(), spend(net, &chain, &owner, &notes[1..], 2, 1).unwrap());
    let both = chain.push(net, &block_of(&a)).is_ok() && chain.push(net, &block_of(&b)).is_ok();
    println!("a retry on another input, both mined: {both}");
    let (mut fed, owner, notes) = funded(net, 1);
    let mut bogus = block_of(&spend(net, &fed, &owner, &notes, 2, 0).unwrap());
    bogus.stamps[0].bodies[0].head.descriptors[0] = num(1);
    let taken = fed.push(net, &bogus).is_ok();
    println!("a host that checks no proofs takes a false bundle with its pending nullifiers: {taken}; Accept then gives {:?}",
             accept(net, &fed, &owner.account.address(net, 0), &notes[0].1));
    let seeds = [num(1), num(2), num(3)];
    let (old, new) = (Owner::shared(net, &seeds, 2, num(7)), Owner::shared(net, &[num(1), num(2), num(4)], 2, num(7)));
    let reused = old.quorum.members.iter().filter(|k| new.quorum.members.contains(k)).count();
    let (card, tag) = old.cards[0];
    println!("a label used twice: {reused} member keys recur; the first account's tag still works: {}",
             Device::new(net, &old.seeds[0]).show_address(&card, tag, 0).is_ok());
    let rebuilt = Owner::shared(net, &[num(3), num(1), num(2)], 2, num(7));
    println!("a shared account rebuilt from all seeds: {}", rebuilt.account.avk == old.account.avk && rebuilt.account.vr == old.account.vr);
}

/// The tower's rule for a stamp, around a verifier that takes everything, and the bytes of the pool.
fn containers() {
    let net = &Net::standard();
    let claim = |n: u64| Claim { groups: (0..n).map(|i| [num(3 * i + 1), num(3 * i + 2), num(3 * i + 3)]).collect(), table: vec![num(9)] };
    let evidence = |first: u8, proof: usize| [vec![first], vec![0; 32 + proof]].concat();
    let takes = |c: &Claim, e: &[u8]| tower::check(net, c, e, |_, _, _| true);
    let edited = |f: fn(&mut Claim)| {
        let mut c = claim(2);
        f(&mut c);
        takes(&c, &evidence(1, 9))
    };
    let (cap, most) = (net.p.cap as u64, tower::MAX_PROOF - 1);
    let faults = [
        takes(&claim(0), &evidence(1, 9)), takes(&claim(cap + 1), &evidence(1, 9)), edited(|c| c.groups[1][0] = c.groups[0][0]),
        edited(|c| c.groups[1][2] = c.groups[0][0]), edited(|c| c.groups[1][2] = ZERO), edited(|c| c.table.clear()),
        takes(&claim(2), &evidence(0, 9)), takes(&claim(2), &evidence(1, most + 1)), takes(&claim(2), &evidence(1, 0)[..32]), takes(&claim(2), &[]),
        tower::check(net, &claim(2), &evidence(1, 9), |_, _, _| false),
    ];
    let fine = takes(&claim(1), &evidence(1, 9)) && takes(&claim(cap), &evidence(1, most));
    println!("stamps within the limits taken {fine}, of {} faulty ones {}", faults.len(), faults.iter().filter(|x| **x).count());

    let section = Section { inputs: vec![(num(1), 2)], coins: vec![(num(3), 4)], mints: vec![(num(5), 6)], height: 0 };
    let signed = pool::Signed { section, signatures: vec![Signature::from_bytes(&[0; SIG_BYTES]).unwrap()] };
    let x = PoolBlock { tied: vec![None, Some(signed)], free: vec![pool::Signed::default()], state_digest: num(7) }.to_bytes();
    let flipped = |i: usize| {
        let mut y = x.clone();
        y[i / 8] ^= 1 << (i % 8);
        y
    };
    let near = (0..8 * 250).chain(8 * (x.len() - 70)..8 * x.len()).map(flipped).chain((0..x.len()).map(|n| x[..n].to_vec()));
    let other = near.filter(|y| PoolBlock::parse(y).is_some_and(|b| b.to_bytes() != *y)).count();
    println!("the pool's bytes, altered or cut: {other} parsed that print otherwise");
}

/// Limits and digests that the validator tests before the rules.
fn limits() {
    let net = &Net::standard();
    let mut node = Node::new(net, 0);
    let bodies = |actions| filler(net, &mut Coins::new(5, 0), &node.chain, actions);
    let (fits, above) = (bodies(29_000), bodies(29_200));
    let mut offer = |stamps: Vec<Stamp>, free: Vec<pool::Signed>, f: fn(&Net, &mut (Header, Vec<u8>, Vec<u8>))| {
        let tied = vec![None; stamps.iter().map(|s| s.bodies.len()).sum()];
        let mut x = node.assemble(net, stamps, PoolBlock { tied, free, ..PoolBlock::default() });
        f(net, &mut x);
        node.clone().accept(net, &x.0, &x.1, &x.2, &|_, _| true).map(|_| ())
    };
    let coinbase = |coins| vec![pool::Signed { section: Section { coins: vec![(ZERO, 0); coins], ..Section::default() }, signatures: vec![] }];
    println!("bodies of 29,000 actions {:?}, of 29,200 {:?}; coinbase of 32,000 coins {:?}, of 33,000 {:?}",
             offer(fits, vec![], |_, _| ()), offer(above, vec![], |_, _| ()), offer(vec![], coinbase(32_000), |_, _| ()), offer(vec![], coinbase(33_000), |_, _| ()));
    println!("the pool's bytes under another digest {:?}; a byte left over, under its own digest {:?}", offer(vec![], vec![], |_, x| x.2[20] ^= 1),
             offer(vec![], vec![], |net, x| {
                 x.2.push(0);
                 x.0.transparent = PoolBlock::digest(net, &x.2);
             }));
}

/// A light host is offered false evidence for a note that was spent two epochs ago, and for notes that are not its own.
fn light_host() {
    use ledger::history::{h_fin, h_ka};
    let net = &small(false, 0);
    let (mut chain, owner, notes) = funded(net, 2);
    chain.push(net, &block_of(&spend(net, &chain, &owner, &notes[..1], 2, 0).unwrap())).unwrap();
    chain.extend_to(net, 10);
    let (k, [spent, kept]) = (owner.account.address(net, 0), [notes[0].1, notes[1].1]);
    let history = |n: &Note, birth: u64| {
        let mut ps = vec![(false, ZERO, 0); net.p.c];
        ps[0] = (true, k.mk(net, n), birth);
        chain.history(net, 10, &ps).unwrap()
    };
    let path = |n: &Note| chain.path(net, 10, &n.cm(net)).unwrap();
    let takes = |n: &Note, path: &Path, h: &ledger::history::History| accept_light(net, &chain.state, &k, n, path, h);
    let (ka, out) = (h_ka(net, &k.mk(net, &spent)), 3 * net.p.depth + 6);
    let mut beside = history(&spent, 1);
    beside.reads[0].bs[out] = false;
    beside.reads.push(chain.trees[0].read_at(net, ka, chain.trees[0].rank(&h_fin(&ka, 0)), true, Some(0)));
    beside.ports[0].ns[0] = 0;
    let mut short = history(&kept, 0);
    short.picks.clear();
    let faults = [
        takes(&spent, &path(&spent), &history(&spent, 2)), takes(&spent, &path(&spent), &history(&spent, 1)), takes(&spent, &path(&spent), &beside),
        takes(&spent, &path(&spent), &history(&kept, 0)), takes(&kept, &path(&spent), &history(&kept, 0)), takes(&kept, &path(&kept), &short),
        accept_light(net, &chain.state, &owner.account.address(net, 1), &kept, &path(&kept), &history(&kept, 0)),
    ];
    println!("a light host credits an unspent note: {}; of {} false offers {}", takes(&kept, &path(&kept), &history(&kept, 0)), faults.len(),
             faults.iter().filter(|x| **x).count());
}

fn main() {
    known_answers();
    signer();
    sizes();
    branches();
    for (two, shift) in [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 3)] {
        respends(&small(two, shift));
    }
    undo(&small(false, 2), 60);
    undo(&small(true, 1), 60);
    undo(&Net::new(Params { lg_e: 8, lag: 32, margin: 32, ..Params::standard() }), 2000);
    policy();
    hostile_lengths();
    containers();
    limits();
    light_host();
    by_design();
}
