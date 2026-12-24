//! Premises of the ties to Lean (lean/LAWS.md), played against the crate. They speak of private modules, so this file
//! builds them from their sources.
#![allow(dead_code, unused_imports)]
#[path = "../src/ahead.rs"]
mod ahead;
#[path = "../src/audit.rs"]
mod audit;
#[path = "../src/batch.rs"]
mod batch;
#[path = "../src/case.rs"]
mod case;
#[path = "../src/certificate.rs"]
mod certificate;
#[path = "../src/commit.rs"]
mod commit;
#[path = "../src/dead.rs"]
mod dead;
#[path = "../src/draw.rs"]
mod draw;
#[path = "../src/holder.rs"]
mod holder;
#[cfg(feature = "lab")]
#[path = "../src/ideal.rs"]
mod ideal;
#[path = "../src/items.rs"]
mod items;
#[path = "../src/keygen.rs"]
mod keygen;
#[path = "../src/letter.rs"]
mod letter;
#[path = "../src/list.rs"]
mod list;
#[path = "../src/rebuild.rs"]
mod rebuild;
#[path = "../src/rule.rs"]
mod rule;
#[path = "../src/stock.rs"]
mod stock;
#[path = "../src/story.rs"]
mod story;

use ahead::{Ahead, Stage};
use frazil::key::{Group, Share};
use frazil::profile::{BOTH, GAMMA, Profile};
use harness::Meter;
use harness::seed::fixed;
use holder::{Holder, Holders, key_for_claims};
use items::{Order, Source};
use seed_engine::firm::dispute::{Held, Outer, Read};
use seed_engine::firm::tally::Birth;
use seed_engine::keys::{Keys, Long, Terms, deal};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, Public, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, hash, wire};

/// The stored share of the key 0 on these keys. A batch does not read the key.
fn zero_share(p: &Profile, keys: &Keys) -> Share {
    let group = [&p.encode()[..], &keys.terms.holders, &keys.name, &[3; 96], &[0; 6 * 736]].concat();
    let ring = p.slots * wire::bytes(p.small().m * BOTH, p.held()) + wire::bytes(GAMMA, 49);
    let (head, vectors) = ([keys.me as u8; 33], vec![0; p.stored_lanes() * 3680 + ring]);
    let end = hash::digest("frazil/keys", &[&group, &head, &vectors, &keys.encode()]);
    Share::decode(&[&group[..], &head, &end, &vectors].concat()).unwrap()
}

fn holders(f: usize) -> Vec<Holder> {
    let (p, seed) = (Profile::robust(f).unwrap(), |j: usize| fixed("claims", j as u64));
    let claims: Vec<_> = (0..p.n).map(|j| key_for_claims(&seed(j)).unwrap()).collect();
    let all = Holders::new(&[7; 64], &claims).unwrap();
    let terms = Terms { n: p.n, f, holders: all.digest(), long: Long::Aes, slots: f + 1 };
    let one = |k: Keys| Holder::new(zero_share(&p, &k), k, (&[0; 32], &all), &[1; 64]).err();
    let keys = || deal(&terms, &[5; 64], &[6; 64]).unwrap();
    assert!(keys().into_iter().all(|k| one(k).is_some()));
    let one = |(j, k)| Holder::new(zero_share(&p, &k), k, (&seed(j), &all), &[1; 64]).unwrap();
    keys().into_iter().enumerate().map(one).collect()
}

/// The ring and the operation of each wire, as the plan prints them.
fn nodes(plan: &Plan) -> Vec<(String, String)> {
    let text = format!("{plan:?}");
    let field =
        |x: &str, name: &str, end| x.split(name).nth(1).unwrap().split(end).next().unwrap().to_string();
    text.split("Node { ").skip(1).map(|x| (field(x, "ring: ", ","), field(x, "op: ", " }"))).collect()
}

fn number(w: Wire) -> usize {
    format!("{w:?}").trim_matches(|c: char| !c.is_ascii_digit()).parse().unwrap()
}

/// What a test sees of a dead batch at an honest preparer: its run, its reads, those of the coordinator, and the wires
/// that the layout gives.
type Look<'a> = &'a (dyn Fn(&Run, &dead::Own, &dead::Aid, &[Wire]) + Sync);

/// Batch number case among some 2f + 1 or more holders. The first preparer writes other bytes into its messages, so
/// that replies are false and squares may be odd. True if the last tally failed and the batch was opened.
fn dead_batch(holders: &mut [Holder], case: u64, look: Look) -> bool {
    let mut x = hash::oracle("frazil-robust/laws", &[&case.to_le_bytes()]);
    let mut next = |under: usize| {
        let mut b = [0; 4];
        x.squeeze(&mut b);
        u32::from_le_bytes(b) as usize % under
    };
    let (group, terms): (Group, Terms) = (holders[0].group().clone(), holders[0].keys.terms);
    let mut preparers = group.profile.all();
    for _ in 0..next(terms.f + 1) {
        preparers &= !(1 << members(preparers)[next(preparers.count_ones() as usize)]);
    }
    let kits =
        [1, 2, 64 * terms.slots + 1, 512, 1 + next(512)][next(5)].min(if terms.f > 5 { 20 } else { 512 });
    let order = Order { attempts: next(2), kits, coins: next(3), short: next(2) == 1, late: [0; 32] };
    let all = members(preparers);
    let salt = |j: usize| Salt::draw(&holders[j].keys, &group.kid, &fixed("salt", 32 * case + j as u64));
    let salts: Vec<Salt> = all.iter().map(|&j| salt(j)).collect();
    let (kid, setup, body) = (group.kid, group.setup, order.encode());
    let bytes = salts.iter().map(|s| s.bytes()[..].try_into().unwrap()).collect();
    let request = Request { kid, setup, preparers, outsiders: 0, body, salts: bytes };
    let source = Source::new(&group, Birth::of(&request, &[])).unwrap();
    let (layout, plan) = batch::Layout::new(&group.profile, &terms, &source).unwrap();
    let (lie, mut relay) = (2 + next(plan.rounds() - 2), Relay::new(plan, &source.rid));
    let join = |(&j, s)| Ahead::join(&mut holders[j], s, &request.encode()).unwrap();
    let (mut aheads, mut sent): (Vec<_>, Vec<_>) = all.iter().zip(salts).map(join).unzip();
    while relay.passed() != Some(false) {
        if relay.views().len() == lie {
            let at = next(sent[0].len());
            sent[0][at..].iter_mut().take(1 + next(400)).for_each(|b| *b ^= 1 << next(8));
        }
        if relay.passed() == Some(true) && relay.views().len() > 1 {
            return false;
        }
        let Ok(replies) = relay.round_firm(&sent) else { return false };
        let step =
            |(i, a): (usize, &mut Ahead)| a.step(&mut holders[all[i]], &mut Default::default(), &replies[i]);
        let Ok(out) = aheads.iter_mut().enumerate().map(step).collect() else { return false };
        sent = out;
    }
    let (aid, given) = (dead::Aid::new(&layout, source.slots, &relay), layout.kits.iter().map(|l| l.covered));
    let given: Vec<_> = given.collect();
    for (i, a) in aheads.iter_mut().enumerate().skip(1) {
        assert_ne!(a.question(&mut holders[all[i]], &[]), Err(Abort::Used));
        let Stage::Dead(run, own) = &a.stage else { panic!("the batch is open") };
        look(run, own, &aid, &given);
    }
    true
}

/// 48 batches among 4, 7 and 10 holders.
fn dead_batches(look: Look) {
    let mut cases: Vec<_> = (0..48).map(|case| ([1, 1, 2, 1, 1, 2, 1, 3][case % 8], case as u64)).collect();
    let one = |_, &mut (f, case): &mut _| dead_batch(&mut holders(f), case, look);
    let dead = Meter::new(48).local(&(0..48).collect::<Vec<_>>(), &mut cases, one);
    println!("{} of 48 batches were opened", dead.iter().filter(|x| **x).count());
    assert!(dead.iter().filter(|x| **x).count() >= 36);
}

/// The clause ReadsEnd on the reads of these wires.
fn reads_end(plan: &Plan, outer: &dyn Outer, given: &[Wire]) {
    let nodes = nodes(plan);
    for (&w, i) in given.iter().flat_map(|w| (0..plan.count(*w)).map(move |i| (w, i))) {
        for (read, factor) in outer.reads(w, i).0 {
            let Read::Lane(u, _) = read else { continue };
            let (ring, op) = &nodes[number(u)];
            assert!(op.starts_with("Drawn") || op.starts_with("OfSet") || op == "Shown", "{op}");
            let Some(n) = ring.strip_prefix("Z(") else { continue };
            let held = plan.held(n.trim_end_matches(')').parse().unwrap());
            assert_eq!(factor % (1 << 22usize.saturating_sub(held)), 0);
        }
    }
}

/// Refine.SeedEngineFirm.Dispute.ReadsEnd: a given wire reads lanes of drawn or shown wires, or of values of sets, and
/// 2^(22 - h) divides the factor of a lane modulo 2^n whose points are held in h bits.
#[test]
fn law_reads_end() {
    dead_batches(&|run, own, aid, given| {
        [own as &dyn Outer, aid].iter().for_each(|x| reads_end(run.plan(), *x, given))
    });
}

/// Replies that no batch has given.
struct Any(Vec<(Public, Vec<u64>)>);

impl batch::Replies for Any {
    fn wide(&self, p: Public) -> &[u64] {
        &self.0.iter().find(|x| x.0 == p).unwrap().1
    }

    fn bits(&self, p: Public) -> &[u64] {
        self.wide(p)
    }
}

/// The same on the plans of all eight rows and all counts of preparers, with random replies.
#[test]
fn law_reads_end_on_all_rows() {
    let mut cases: Vec<_> = (1..9).flat_map(|f| (2 * f + 1..3 * f + 2).map(move |m| (f, m))).collect();
    let ids: Vec<_> = (0..cases.len()).collect();
    Meter::new(ids.len()).local(&ids, &mut cases, |case, &mut (f, m)| {
        let (p, mut x) = (Profile::robust(f).unwrap(), hash::oracle("frazil-robust/rows", &[&[case as u8]]));
        let group = Group::decode(&[&p.encode()[..], &[7; 64], &[3; 160], &[0; 6 * 736]].concat()).unwrap();
        let terms = Terms { n: p.n, f, holders: [7; 64], long: Long::Aes, slots: f + 1 };
        for (k, kits) in [1, m - 2 * f, 65, 511, 512].into_iter().enumerate() {
            let order =
                Order { attempts: [0, 1, 128][k % 3], kits, coins: k, short: k % 2 == 0, late: [0; 32] };
            let (kid, setup, preparers) = (group.kid, group.setup, ((1 << m) - 1) << (k % (p.n + 1 - m)));
            let request = Request {
                kid,
                setup,
                preparers,
                outsiders: 0,
                body: order.encode(),
                salts: vec![[1; 64]; m],
            };
            let source = Source::new(&group, Birth::of(&request, &[])).unwrap();
            let (layout, plan) = batch::Layout::new(&p, &terms, &source).unwrap();
            let mut words = |p: Public, count: usize, bits: u32| {
                let mut b = vec![0; 8 * count];
                x.squeeze(&mut b);
                (p, b.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()) >> (64 - bits)).collect())
            };
            let mut replies = Vec::new();
            for l in &layout.kits {
                let count = plan.count(l.covered);
                replies.push(words(l.shown, count, 22));
                for lift in l.circle.iter().chain(&l.low) {
                    replies.extend(lift.square.map(|u| words(u, count, 22)));
                    replies.extend(lift.kept.map(|u| words(u, count.div_ceil(64), 64)));
                }
            }
            let given: Vec<_> = layout.kits.iter().map(|l| l.covered).collect();
            reads_end(&plan, &dead::Aid::new(&layout, source.slots, &Any(replies)), &given);
        }
    });
}

/// Refine.SeedEngineFirm.Dispute.ReadsHold: each carried point that a wire reads is there, and the point of a lane of a
/// given wire is the sum that the coordinator and the preparer read, in each coordinate modulo 2^22. The part on sides
/// of ties asks nothing here: the given wires are those of kits alone, and no wire holds residues.
#[test]
fn law_reads_hold() {
    dead_batches(&reads_hold);
}

fn reads_hold(run: &Run, own: &dead::Own, aid: &dead::Aid, given: &[Wire]) {
    let nodes = nodes(run.plan());
    let all: Vec<_> = (0..nodes.len()).filter(|&w| nodes[w].1 == "Given").collect();
    let whole = |w: &usize| nodes[*w].0 == "K" || nodes[*w].0.starts_with("L(");
    assert!(all.iter().all(|w| whole(w) || given.iter().any(|x| number(*x) == *w)));
    assert!(nodes.iter().all(|x| x.0 != "Residue" && x.0 != "F"));
    for &w in given {
        let count = run.plan().count(w);
        for (i, c) in (0..run.wide(w).len()).map(|k| (k % count, k / count)) {
            let (reads, term) = aid.reads(w, i);
            assert_eq!(own.reads(w, i), (reads.clone(), term));
            let point = |read| match read {
                Read::Lane(u, k) => run.wide(u)[c * run.plan().count(u) + k],
                Read::Carried(n) => own.carried_wide(n).expect("a carried point")[c],
            };
            let start = if c == 0 { term as u64 } else { 0 };
            let sum = reads.iter().fold(start, |s, x| s.wrapping_add(point(x.0).wrapping_mul(x.1 as u64)));
            assert_eq!(sum % (1 << 22), run.wide(w)[c * count + i] % (1 << 22));
        }
    }
}

/// The same in two dead batches on each row among 13 to 22 holders, and in one among 25. Record: runs/laws-long.txt.
#[test]
#[ignore = "a batch among 25 holders draws from 735,471 seeds"]
fn long_reads_hold_among_13_to_25() {
    let mut cases: Vec<_> = (4..9).flat_map(|f| [(f, 100), (f, 200)]).take(9).collect();
    Meter::new(9).local(&(0..9).collect::<Vec<_>>(), &mut cases, |_, &mut (f, first)| {
        let case = (first..first + 9).find(|&case| dead_batch(&mut holders(f), case, &reads_hold));
        println!("{} holders: batch {} was opened", 3 * f + 1, case.unwrap());
    });
}
