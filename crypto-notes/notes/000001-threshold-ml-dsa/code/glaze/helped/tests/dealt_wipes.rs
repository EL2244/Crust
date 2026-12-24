//! No freed block of a key or pool on dealt masks and no dead frame after a step holds a value marked below.
//! The stack search skips short or plain marks (limbs, bits, twins) and all that of_engine and a_key set.
//! dealt_freed.rs needs no mark for random words that a pool frees. It sees no small value and no key load.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;

use common::{Source, dealt, keys};
use dealt_support::{CTX, MSG, Messages, Reply, Rig, SMALL, flipped, seven, stores};
use glaze::draw::Draw;
use glaze_helped::dealt::coordinator::After;
use glaze_helped::dealt::deal::Deal;
use glaze_helped::dealt::engine::{Engine, Next, Parts, Passed, Relay, Replies};
use glaze_helped::dealt::fp::Fp;
use glaze_helped::dealt::{attempt, names, relation};
use glaze_helped::pieces::{Held, Laws};
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use pingo::engine::Coins;
use pingo::{hash, stream};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::hint::black_box;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves. It reads
/// bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

type Secrets = Vec<(String, Vec<u8>)>;

/// The names of the secrets that a freed block holds.
fn left(secrets: &Secrets) -> Vec<&str> {
    let (freed, mut heads, mut seen) =
        (FREED.take(), HashMap::<_, Vec<_>>::new(), vec![false; secrets.len()]);
    secrets.iter().enumerate().for_each(|(i, s)| heads.entry(&s.1[..8]).or_default().push(i));
    for (b, at) in freed.iter().flat_map(|b| (0..b.len().saturating_sub(7)).map(move |at| (b, at))) {
        heads
            .get(&b[at..at + 8])
            .into_iter()
            .flatten()
            .for_each(|&i| seen[i] |= b[at..].starts_with(&secrets[i].1));
    }
    secrets.iter().zip(seen).filter(|s| s.1).map(|s| &s.0.0[..]).collect()
}

/// The first 32 bytes of values as they lie in memory.
fn raw<T>(x: &[T]) -> Vec<u8> {
    assert!(size_of_val(x) >= 32);
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), 32) }.to_vec()
}

/// Bit c of each of the first 192 values, packed.
fn plane(x: &[u8], c: usize) -> Vec<u8> {
    x[..192].chunks(8).map(|b| (0..8).map(|i| (b[i] >> c & 1) << i).sum()).collect()
}

const SEEDS: Seeds = Seeds::Fixed("wipes");

/// The masks of a deal of place 1, and the points of a reader and of another receiver.
fn of_deal(name: &str, deal: &Deal, out: &mut Secrets) {
    let made = deal.make(seven()[1].groups());
    let (parts, last) = (deal.parts(&made.listing).unwrap().1, made.zero.len() - 2);
    let mut add = |what: &str, x: Vec<u8>| out.push((format!("{name} {what}"), x));
    add("zero", raw(&made.zero));
    add("last zero", raw(&made.zero[last..]));
    add("own", raw(&made.own));
    add("last own", raw(&made.own[last..]));
    for j in [2, 5] {
        let points = deal.points(deal.drafts(seven()[j].groups()), &made.root, &parts[j]).unwrap();
        add("point", raw(&points.residues));
        add("last point", raw(&points.residues[last..]));
        if deal.small > 0 {
            add("small point", raw(&points.small));
            add("own small", raw(&made.own_small));
        }
    }
}

fn of_coins(passed: &Passed, out: &mut Secrets) {
    out.extend([("bits".into(), raw(&passed.own)), ("packed bits".into(), plane(&passed.own, 0))]);
    for p in [1, 4] {
        out.extend([
            ("points".into(), raw(&passed.points[p])),
            ("plane".into(), plane(&passed.points[p], 3)),
        ]);
    }
}

/// The draws of place 1 for a block, but for what a call of attempt 0 shows.
fn of_draws(rig: &Rig, b: usize, out: &mut Secrets) {
    let (own, pid) = (seven()[1].groups().pair(1).0, rig.pid());
    let draw = |e: u8, x: &[u8; 32]| Draw::new("pingo/draw", &[own, &pid, &[b as u8, 0], &[1, 0], &[e], x]);
    let seed = draw(3, &SEEDS.get("roots", 1, 0)).key();
    let (mut four, mut five) = (draw(4, &seed), draw(5, &SEEDS.get("commit", 1, b as u64)));
    let (mut first, _) = (attempt::fix(&mut four), four.key());
    let (second, salt) = (attempt::fix(&mut four), four.key());
    five.fill(&mut [0; 48]);
    let latent = attempt::draw(&mut five, &mut first, &attempt::twist(rig.c.names()[2], b, 0, 1));
    out.extend([("seed of a block".into(), seed.to_vec()), ("salt".into(), salt.to_vec())]);
    out.extend([("direction".into(), raw(&first.base.direction)), ("a".into(), raw(&second.base.a))]);
    out.extend([("first a".into(), raw(&first.base.a)), ("latent".into(), raw(&latent.g))]);
    out.extend([first.u, second.u].map(|u| ("limbs".into(), u.map(u32::to_le_bytes).concat())));
}

/// Nonces, shares, kappa c and scores. Small scores are too plain to tell from chance.
fn of_scores(out: &mut Secrets) {
    let (mut rig, roots) = Rig::roots(seven(), SMALL, SEEDS, Source::Middle(0), &|_, _| {});
    rig.finish(&roots);
    for b in 0..2 {
        let (mut s, reveal) = rig.before_reveal(b);
        let sent = rig.reveals(&reveal).unwrap();
        let score = rig.c.revealed(&mut s, &sent).unwrap();
        for i in 0..7 {
            let own = rig.private(i, b, &reveal[0], &score);
            for k in 0..2 {
                let product = glaze::ring::mul_sparse(&own.scored[k].unwrap().0, &own.shape.kappa);
                out.extend([20, 100, 180].map(|at| ("kappa c of each attempt".into(), raw(&product[at..]))));
                out.push(("nonce".into(), raw(&own.nonces[k][0])));
                out.push(("nonce modulo q".into(), raw(&glaze::fips::reduce(&own.nonces[k][0]))));
            }
            if own.scored.iter().all(|x| x.unwrap().1.abs() > 8) {
                out.push((
                    "scores".into(),
                    own.scored.iter().flat_map(|x| x.unwrap().1.to_le_bytes()).collect(),
                ));
            }
            let step = pingo::key::inverse(1024);
            let share = own.share[0].map(|x| mldsa::ring::mul(mldsa::ring::reduce_signed(x), step));
            out.push(("share".into(), raw(&share)));
        }
    }
}

/// What the proof of place 1 on block 0 masks, in the forms that prover and checkers hold, a leaf that stays shut, and
/// the keys of a lock. It gives the challenge of the called attempt.
fn of_proof(rig: &mut Rig, out: &mut Secrets) -> [i64; 256] {
    let (deal, pid) = (names::block_deal(&rig.group, &rig.pid(), 0, 1), rig.pid());
    let made = deal.make(seven()[1].groups());
    let masks = deal.points(deal.drafts(seven()[5].groups()), &made.root, &[]).unwrap();
    let (s, proofs, each) = rig.before_answer(0);
    let sent = names::residues(&proofs[1][162..162 + 4050], 405).unwrap();
    let value = |i: usize| (sent[i] + made.zero[i]).centred();
    let point = |i: usize| sent[i] + masks.residues[i];
    let short = [value(259) - (1 << 16), value(260), value(261), value(262) - (1 << 16)].map(|x| x as i64);
    out.push(("entries".into(), raw(&[value(259), value(260)])));
    out.push(("short entries".into(), raw(&short)));
    out.push(("row masks".into(), raw(&[309, 310, 311, 312].map(|i| value(i) as i64))));
    out.push(("points of entries".into(), raw(&[point(0), point(1)])));
    out.push(("halves".into(), raw(&[0, 1, 2, 3].map(|i| point(i).value() as u64 & ((1 << 40) - 1)))));
    let own = seven()[1].groups().pair(1).0;
    let draw = |e: u8, x: &[u8; 32]| Draw::new("pingo/draw", &[own, &pid, &[0, 0], &[1, 0], &[e], x]);
    let mut four = draw(4, &draw(3, &SEEDS.get("roots", 1, 0)).key());
    let _ = (attempt::fix(&mut four), four.key());
    let (leaf, mut bytes) = (relation::masked_leaf(&attempt::fix(&mut four), &made.zero), Vec::new());
    leaf.iter().for_each(|x| x.encode(&mut bytes));
    out.extend([("shut leaf".into(), raw(&leaf)), ("shut leaf as bytes".into(), raw(&bytes))]);
    let mut keys = Vec::new();
    rig.keys_of(1, s.view()).0.encode(&mut keys);
    out.push(("keys of a lock".into(), keys[..30].to_vec()));
    pingo::names::challenge(&each[1][4..52]).1
}

/// Of the link of place 1: kappa and the halves as residues, and the masks and the last row of a draw that is dropped.
fn of_link(out: &mut Secrets) {
    let (mut rig, roots) = Rig::roots(seven(), SMALL, SEEDS, Source::Middle(0), &|_, _| {});
    let each = rig.c.rooted(&roots).unwrap();
    let sent = rig.tosses(&each).unwrap();
    let list = rig.c.tossed(&sent).unwrap();
    let (link, pid, keys) = (rig.link(1, &list).unwrap(), rig.pid(), seven()[1].groups());
    let pool = &roots[1][192..names::rooted_len(SMALL) - 64];
    let unmask = |sent: &[u8], deal: Deal| -> Vec<Fp> {
        let masked = names::residues(sent, sent.len() / 10).unwrap();
        masked.iter().zip(&deal.make(keys).zero).map(|(&x, &r)| x + r).collect()
    };
    let kappa = unmask(&pool[..1280], names::pool_deal(&rig.group, &pid, SMALL, 1));
    let x = unmask(&link[84..84 + 7360], names::link_deal(&rig.group, &pid, SMALL, 1));
    let wide = |x: &[Fp]| x.iter().flat_map(|x| x.value().to_le_bytes()).collect::<Vec<_>>();
    assert!(x[..640].iter().all(|x| x.value() < 2));
    out.extend([
        ("kappa as residues".into(), wide(&kappa[1..5])),
        ("bits of halves".into(), wide(&x[..128])),
    ]);
    let mut d =
        Draw::new("pingo/draw", &[keys.pair(1).0, &pid, &[1, 0], &[9], &SEEDS.get::<32>("link", 1, 0)]);
    let word = |_| {
        let mut b = [0; 4];
        d.fill(&mut b);
        (u32::from_le_bytes(b) % (1 << 26)) as i64 - 24 * 1_100_000
    };
    let y: Vec<i64> = (0..).map(word).filter(|&y| y <= 24 * 1_100_000).take(96).collect();
    let (zero, mut masked) = (names::link_deal(&rig.group, &pid, SMALL, 1).make(keys), Vec::new());
    (0..96).for_each(|t| (Fp::signed(y[t] as i128) - zero.zero[640 + t]).encode(&mut masked));
    let mut first = Xof::labelled(b"pingo/dealt-link-rows");
    let parts: [&[u8]; 7] =
        [rig.c.names()[2], &[1, 0], &link[..64], pool, &link[64..84], &link[84..6484], &masked];
    parts.iter().for_each(|x| first.absorb_string(x));
    let mut s = first.finish();
    s.squeeze(&mut [0; 64]);
    let mut entries = (0..).map(|_| s.byte()).filter(|&b| b < 255).map(|b| b as i32 % 5 - 2);
    let rows = y.iter().map(|&y| (y, entries.by_ref().take(128).collect::<Vec<_>>()));
    let sum = |row: &[i32]| (0..128).map(|i| row[i] as i128 * kappa[i].centred()).sum::<i128>();
    let fails = |(y, row): &(i64, Vec<i32>)| (*y as i128 + sum(row)).abs() > 23 * 1_100_000;
    let row = rows.into_iter().find(fails).expect("the first draw is dropped").1;
    out.push(("dropped row".into(), row[..32].iter().flat_map(|x| x.to_le_bytes()).collect()));
    out.extend([("dropped masks".into(), raw(&y)), ("dropped masks as sent".into(), raw(&masked))]);
}

/// A stream of the dealing of place 1, and its terms of round 2 with no pad and its last pad.
fn of_engine(layout: glaze_helped::Layout, out: &mut Secrets) {
    let (mut rig, list) = Rig::named(seven(), layout, SEEDS);
    let (pid, keys) = (rig.pid(), seven()[1].groups());
    let sent = rig.each(|_, p| p.start(&list)).unwrap();
    let After::Coins(m) = rig.c.coins(&sent).unwrap() else { panic!() };
    let mut terms = rig.pools[1].coins(&m[1], &[1; 32]).unwrap()[..32].to_vec();
    let read = |label: &str, group: u32, input: &[u8]| {
        let mut bytes = vec![0u8; 32];
        stream::one(label, keys.seed(group), group as u64, input).squeeze(&mut bytes);
        bytes
    };
    out.push(("stream of a dealing".into(), read("pingo/dealt-deal", 0b111, &[&pid[..], &[1, 0]].concat())));
    let g = hash::digest("pingo/dealt-chain", &[&[1, 0], &pid, &[], &[]]);
    let pad = |l: usize| read("pingo/dealt-pad", 2 | 1 << l, &[&[2, 0], &g[..]].concat());
    [0, 2, 3, 4, 5, 6].map(pad).iter().for_each(|p| terms.iter_mut().zip(p).for_each(|(x, y)| *x ^= y));
    out.extend([("pad".into(), pad(6)), ("terms".into(), terms)]);
}

/// From the messages of Roots on: a block that signs, and one that is refused at Answer.
fn blocks(rig: &mut Rig, roots: &[Vec<u8>]) {
    rig.finish(roots);
    rig.pools[5].ahead(0).unwrap();
    rig.pools[5].ahead(1).unwrap();
    assert!(rig.whole(0).all());
    let each = rig.before_answer(1).2;
    let at = rig.in_answer(1, 5, 4).1.start;
    assert!(rig.pools[5].answer(&flipped(&each[5], at)).is_err());
    assert!(rig.pools[2].answer(&each[2][1..]).is_err());
    rig.pools[3].close(1);
}

/// The secrets of a pool on dealt coins, and these coins.
fn of_pool() -> (Secrets, Vec<Passed>) {
    let (mut known, roots) = Rig::roots(seven(), SMALL, SEEDS, Source::Middle(0), &|_, _| {});
    known.finish(&roots);
    let (g, pid, mut secrets) = (known.group.clone(), known.pid(), Secrets::new());
    of_deal("pool", &names::pool_deal(&g, &pid, SMALL, 1), &mut secrets);
    of_deal("link", &names::link_deal(&g, &pid, SMALL, 1), &mut secrets);
    for b in 0..2 {
        of_deal("block", &names::block_deal(&g, &pid, b, 1), &mut secrets);
        of_draws(&known, b, &mut secrets);
    }
    let c = of_proof(&mut known, &mut secrets);
    of_scores(&mut secrets);
    of_link(&mut secrets);
    assert!(secrets.iter().any(|s| s.0 == "scores"));
    // The streams of the deal of place 1 for the pool: the first word and the first value of each.
    let input = [&pid[..], &[1, 0, 0, 0, 0, 0, 3]].concat();
    for group in (0..128u32).filter(|g| g.count_ones() == 3 && g & 2 == 2) {
        let read = || stream::one("pingo/dealt-mask", seven()[1].groups().seed(group), group as u64, &input);
        let (mut word, value) = (vec![0; 8], Fp::draw(&mut read()));
        read().squeeze(&mut word);
        secrets.push(("stream of a deal".into(), word));
        secrets.push(("value of a deal".into(), raw(&[value, value])[..size_of::<Fp>()].to_vec()));
    }
    let coins = dealt::deal_coins(&g, SMALL, Source::Middle(0), &SEEDS.get("coins", 0, 0));
    of_coins(&coins[1], &mut secrets);
    let twins: Vec<u128> = coins[1].own[52..].iter().map(|&x| x as u128).collect();
    let wide: Vec<u8> = twins[..64].iter().flat_map(|x| x.to_le_bytes()).collect();
    secrets.push(("twins of a block as residues".into(), wide[..13 * 16].to_vec()));
    secrets.extend([("twins as residues".into(), wide), ("twins".into(), coins[1].own[52..116].to_vec())]);
    for group in [0b10, 0b11, 0b100_0010, 0b110, 0b110_0010] {
        secrets.push(("key of a group".into(), seven()[1].groups().seed(group).to_vec()));
    }
    let all = stores(7);
    let held = Held { sid: &g.sid, salt: &g.salt, groups: all[1].held().0, seeds: all[1].held().1 };
    let drawn = Laws::new(g.plan.row()).draw(&g.plan, held, 1, &[g.plan.all()]).unwrap();
    let shape = pingo::shape::shape(&g.plan.row().shaping(), &drawn.shares[0].1, 1024).unwrap();
    secrets.extend([("kappa".into(), raw(&shape.kappa)), ("rest".into(), raw(&drawn.shares[0].1[0]))]);
    secrets.push(("late kappa".into(), raw(&shape.kappa[100..])));
    let turned = glaze::ring::mul_sparse(&c, &shape.kappa);
    secrets.extend([20, 100, 180, 240].map(|i| ("kappa c".into(), raw(&turned[i..]))));
    let deal = names::pool_deal(&g, &pid, SMALL, 1);
    let made = deal.make(seven()[1].groups());
    let masks = deal.points(deal.drafts(seven()[5].groups()), &made.root, &[]).unwrap();
    let point = |t: usize, r: &[Fp]| Fp::signed(shape.kappa[t] as i128) - made.zero[t] + r[t];
    for r in [&masks.residues, &made.own] {
        secrets.push(("point of kappa".into(), raw(&[point(0, r), point(1, r)])));
    }
    (secrets, coins)
}

#[test]
fn a_pool_on_dealt_coins() {
    let (secrets, coins) = of_pool();
    let (mut rig, list) = Rig::named(seven(), SMALL, SEEDS);
    rig.c.coins_dealt(Coins { masked: coins[0].coins.masked.clone(), digest: [0; 64] });
    watched(|| {
        let mut sent = Vec::new();
        for (i, passed) in coins.into_iter().enumerate() {
            rig.pools[i].start_dealt(&list).unwrap();
            let (fresh, opening) = (SEEDS.get("roots", i, 0), SEEDS.get("opening", i, 0));
            sent.push(rig.pools[i].coins_dealt(passed, &fresh, &opening).unwrap());
        }
        blocks(&mut rig, &sent);
        drop(rig);
    });
    assert_eq!(left(&secrets), [""; 0]);
    // Control: the watch sees each secret.
    watched(|| drop(std::hint::black_box(secrets.clone())));
    assert_eq!(left(&secrets).len(), secrets.len());
}

/// The engine alone, to its pass.
fn passed(pid: &[u8; 64], layout: glaze_helped::Layout) -> Vec<Passed> {
    let parts = |i: usize| Parts { d: &seven()[i].group().d, keys: seven()[i].groups() };
    let (mut engines, mut sent): (Vec<_>, Vec<_>) =
        (0..7).map(|i| Engine::start(parts(i), pid, layout)).unzip();
    let (mut relay, mut out) = (Relay::new(parts(0).d, 2, pid, layout), Vec::new());
    while out.is_empty() {
        let (Replies::Each(each) | Replies::Last(each, _)) =
            relay.round(&core::mem::take(&mut sent)).unwrap();
        for (i, e) in core::mem::take(&mut engines).into_iter().enumerate() {
            match e.step(parts(i), &each[i], &[i as u8; 32]).unwrap() {
                Next::Send(e, m) => (engines.push(e), sent.push(m)).0,
                Next::Pass(p) => out.push(p),
            }
        }
    }
    out
}

/// The engine inside a pool, to its end or to a reply that all refuse.
#[test]
fn the_engine() {
    let (mut secrets, layout) = (Secrets::new(), glaze_helped::Layout { blocks: 1, attempts: 12 });
    of_coins(&passed(&Rig::named(seven(), layout, SEEDS).0.pid(), layout)[1], &mut secrets);
    of_engine(layout, &mut secrets);
    for cut in [0, 1, 4, 27, 30, 31] {
        let (mut rig, list) = Rig::named(seven(), layout, SEEDS);
        watched(|| {
            let mut sent = rig.each(|_, p| p.start(&list)).unwrap();
            for round in 1.. {
                let (After::Coins(m) | After::Roots(m)) = rig.c.coins(&sent).unwrap();
                let cut = |i: usize| if round == cut { &m[i][1..] } else { &m[i][..] };
                let last = rig.pools[0].roots_due();
                let step = |i: usize, p: &mut glaze_helped::dealt::session::Pool| match last {
                    true => p.roots(cut(i), &[9; 32], &[8; 32]),
                    false => p.coins(cut(i), &[i as u8; 32]),
                };
                let all: Vec<_> = rig.pools.iter_mut().enumerate().map(|(i, p)| step(i, p)).collect();
                match all.into_iter().collect() {
                    Ok(next) if !last => sent = next,
                    _ => break,
                }
            }
            drop(rig);
        });
        assert_eq!(left(&secrets), [""; 0], "a run that stops at {cut}");
    }
}

#[test]
fn a_key() {
    let plan = dealt::plan(7, 10, 2);
    let good = |s| keys::deal(&plan, &SEEDS.get("deal", 0, s)).ok().filter(|d| d.0[0].dealt_key().is_ok());
    let stores = (0..8).find_map(good).unwrap().0;
    let (g, key, (groups, seeds)) = (stores[0].group(), stores[0].dealt_key().unwrap(), stores[0].held());
    let held = Held { sid: &g.sid, salt: &g.salt, groups, seeds };
    let drawn = Laws::new(plan.row()).draw(&plan, held, 0, &[plan.all()]).unwrap();
    let shape = pingo::shape::shape(&plan.row().shaping(), &drawn.shares[0].1, 1024).unwrap();
    let mut secrets: Secrets =
        vec![("seed".into(), raw(seeds)), ("piece".into(), raw(&drawn.shares[0].0[0]))];
    secrets.extend([("kappa".into(), raw(&shape.kappa)), ("inverse".into(), raw(&shape.inverse))]);
    for group in [1, 0b11, 0b100_0001, 0b111, 0b110_0001] {
        let root = glaze_helped::pieces::root(&g.sid, group as u64, groups, seeds);
        secrets.extend([("root".into(), raw(&root[..])), ("key".into(), key.groups().seed(group).to_vec())]);
    }
    watched(|| drop(stores[0].dealt_key().unwrap()));
    assert_eq!(left(&secrets), [""; 0]);
}

const DEPTH: usize = 600 << 10;

#[inline(never)]
fn prepare() {
    black_box(&mut [0u8; DEPTH + 4096]);
}

/// Runs the call below a frame of 8 KiB, so that the frame of the search does not overwrite what the call leaves.
#[inline(never)]
fn deeper(call: &mut dyn FnMut()) {
    let pad = [0u8; 8192];
    black_box(&pad);
    call();
    black_box(&pad);
}

/// The names of the secrets whose first 24 bytes lie in the dead part of the stack below this call.
#[inline(never)]
fn behind(secrets: &Secrets) -> Vec<&str> {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: the stack is larger than DEPTH and was touched by prepare, so each read is of mapped memory.
    let dead: Vec<u8> =
        (1..DEPTH).rev().map(|i| unsafe { ((top - i) as *const u8).read_volatile() }).collect();
    let all: HashSet<&[u8]> = dead.windows(24).collect();
    secrets.iter().filter(|s| all.contains(&s.1[..24])).map(|s| &s.0[..]).collect()
}

/// Runs one step on a cleared stack, and asks that it leaves no secret there.
#[inline(never)]
fn clean<T>(name: &str, secrets: &Secrets, step: impl FnOnce() -> T) -> T {
    let (mut step, mut out) = (Some(step), None);
    prepare();
    deeper(&mut || out = step.take().map(|s| s()));
    assert_eq!(behind(secrets), [""; 0], "after {name}");
    out.unwrap()
}

#[inline(never)]
fn leaves_a_copy(secret: &[u8]) {
    let mut frame = [0u8; 4096];
    frame[..secret.len()].copy_from_slice(secret);
    black_box(&mut frame);
}

/// One round, with a search after the steps of the places 1, 2 and 5.
fn round(name: &str, secrets: &Secrets, rig: &mut Rig, step: &dyn Fn(&mut Rig, usize) -> Reply) -> Messages {
    let one = |i| if [1, 2, 5].contains(&i) { clean(name, secrets, || step(rig, i)) } else { step(rig, i) };
    (0..7).map(one).collect::<Result<_, _>>().unwrap()
}

fn steps_leave_no_secret() {
    let (mut secrets, coins) = of_pool();
    // The search reads 24 bytes, so shorter values go. So do bytes of single bits, which chance can match.
    secrets.retain(|s| s.1.len() >= 24 && s.1[..24].iter().filter(|&&b| b > 1 && b < 255).count() >= 3);
    for one in &secrets {
        prepare();
        deeper(&mut || leaves_a_copy(&one.1));
        assert!(behind(&secrets).contains(&&one.0[..]), "control");
    }
    let (mut rig, list) = Rig::named(seven(), SMALL, SEEDS);
    rig.c.coins_dealt(Coins { masked: coins[0].coins.masked.clone(), digest: [0; 64] });
    let (all, coins) = (&secrets, RefCell::new(coins));
    let sent = round("roots on dealt coins", all, &mut rig, &|r, i| {
        let fresh = Box::new((SEEDS.get("roots", i, 0), SEEDS.get("opening", i, 0)));
        r.pools[i].start_dealt(&list)?;
        r.pools[i].coins_dealt(coins.borrow_mut().remove(0), &fresh.0, &fresh.1)
    });
    let each = rig.c.rooted(&sent).unwrap();
    let sent = round("toss", all, &mut rig, &|r, i| r.pools[i].toss(&each[i]));
    let list = rig.c.tossed(&sent).unwrap();
    let sent = round("link", all, &mut rig, &|r, i| r.link(i, &list));
    let each = rig.c.linked(&sent).unwrap();
    round("ready", all, &mut rig, &|r, i| r.pools[i].ready(&each[i]).map(|()| Vec::new()));
    round("ahead", all, &mut rig, &|r, i| r.pools[i].ahead(0).map(|()| Vec::new()));
    let sent = round("commit", all, &mut rig, &|r, i| r.commit(i, &[0, 0]));
    let block = rig.c.committed(0, &sent).unwrap();
    let (mut s, each) = rig.c.reveal(block, rig.approvers, CTX, MSG).unwrap();
    let sent = round("reveal", all, &mut rig, &|r, i| r.reveal(i, &each[i]));
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let sent = round("score", all, &mut rig, &|r, i| r.score(i, &request));
    let request = rig.c.scored(&mut s, &sent, 0).unwrap().unwrap().1;
    let sent = round("prove", all, &mut rig, &|r, i| r.prove(i, &request));
    let each = rig.c.proved(&mut s, &sent).unwrap();
    let sent = round("answer", all, &mut rig, &|r, i| r.pools[i].answer(&each[i]));
    assert!(rig.end(s, &sent).all());
    let each = rig.before_answer(1).2;
    assert!(clean("a changed value", all, || rig.pools[2]
        .answer(&flipped(&each[2], each[2].len() - 1))
        .is_ok()));
    assert!(clean("a refusal", all, || rig.pools[1].answer(&flipped(&each[1], 70)).is_err()));
    clean("close", all, || rig.pools[5].close(1));
    // The engine, inside a pool of the same name.
    let (mut rig, list) = Rig::named(seven(), SMALL, SEEDS);
    of_coins(&passed(&rig.pid(), SMALL)[1], &mut secrets);
    secrets.retain(|s| s.1.len() >= 24 && s.1[..24].iter().filter(|&&b| b > 1 && b < 255).count() >= 3);
    let mut sent = round("start", &secrets, &mut rig, &|r, i| r.pools[i].start(&list));
    let last = loop {
        match rig.c.coins(&sent).unwrap() {
            After::Coins(m) => {
                sent = round("coins", &secrets, &mut rig, &|r, i| r.pools[i].coins(&m[i], &[i as u8; 32]))
            }
            After::Roots(m) => break m,
        }
    };
    let fresh = |i| Box::new((SEEDS.get("roots", i, 0), [i as u8; 32]));
    round("roots", &secrets, &mut rig, &|r, i| r.pools[i].roots(&last[i], &fresh(i).0, &fresh(i).1));
}

#[test]
fn steps_on_the_stack() {
    std::thread::Builder::new().stack_size(16 << 20).spawn(steps_leave_no_secret).unwrap().join().unwrap();
}

/// For the masks of each block, the twins of each block and the twins of the link: whether the own bits, the points in
/// the binary field and the points modulo p are wiped. Masks have no points modulo p.
fn wiped(pool: &glaze_helped::dealt::session::Pool) -> Vec<[bool; 3]> {
    let (passed, pooled, _) = pool.living().unwrap();
    let zero = |x: &[u8]| x.iter().all(|&b| b == 0);
    let one = |(from, to): (usize, usize)| {
        let prime = |p: &Vec<Fp>| from < 52 || p[from + 76..to + 76].iter().all(|&x| x == Fp::ZERO);
        let each = passed.points.iter().map(|p| zero(&p[from..to]));
        assert!(each.clone().all(|x| x) == each.clone().any(|x| x) && pooled.len() == 7);
        [zero(&passed.own[from..to]), each.clone().all(|x| x), pooled.iter().all(prime)]
    };
    [(0, 26), (26, 52), (52, 65), (65, 78), (78, 238)].map(one).to_vec()
}

/// A pool that lives on keeps nothing of its link after Ready, and nothing of a block after Answer or close.
#[test]
fn a_living_pool_forgets() {
    let (all, mask, twin) = ([true; 3], [false, false, true], [false; 3]);
    let mut rig = Rig::passing(seven());
    assert_eq!(wiped(&rig.pools[1]), [mask, mask, twin, twin, all]);
    assert!(rig.pools[1].living().unwrap().1.iter().all(|p| p[127] != Fp::ZERO), "the points of kappa stay");
    [1, 2, 3].iter().for_each(|&i| (0..2).for_each(|b| rig.pools[i].ahead(b).unwrap()));
    assert!(rig.whole(0).all());
    assert_eq!(wiped(&rig.pools[1]), [all, mask, all, twin, all]);
    assert_eq!(rig.pools[1].living().unwrap().2, [0, 6]);
    rig.pools[1].close(1);
    assert_eq!(wiped(&rig.pools[1]), [all; 5]);
    assert_eq!(rig.pools[1].living().unwrap().2, [0, 0]);
    // Drafts of a block that was refused go at the next step.
    assert!(rig.commit(2, &[1, 0, 0]).is_err());
    assert_eq!(rig.pools[2].living().unwrap().2, [0, 6]);
    assert!(rig.commit(2, &[0, 0]).is_err());
    assert_eq!(rig.pools[2].living().unwrap().2, [0, 0]);
}
