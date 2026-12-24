//! Copies of one signer prove again on one block, beside seven good signers, at 8 of 8. The coordinator is corrupt and
//! holds no store. Key and coins are dealt, and the coins are moved into the window, so that the first attempt of each
//! block is released. One message is approved.
use attacks_glaze::copies::{APPROVED, Ready, listed, moved};
use attacks_glaze::copies_proofs::{
    Committed, Reply, Shown, by_interpolation, by_places, by_points, difference, opened,
};
use attacks_glaze::plain::{Scored, World, fp, head, prove, release};
use attacks_glaze::{honest, report};
use glaze::latent::Latent;
use glaze::session::{Group, Signer};
use glaze_proof::Fp;
use harness::seed::Seeds;

const HIT: usize = 3;

/// A released block: its record, the request of Prove, the reply of the hit party, and for the judge its latent.
struct Released {
    block: Scored,
    request: Vec<u8>,
    reply: Reply,
    latent: Latent,
}

fn world() -> World {
    World::dealt(8, Seeds::Fixed("attacks-glaze/copies-proofs"))
}

fn released(w: &World, blocks: usize) -> (Ready<'_>, Vec<Signer>, Vec<Released>) {
    let (id, mut coins) = w.coins(0, blocks);
    honest::into_window(&mut coins);
    let (ready, mut s) = Ready::new(w, id, coins);
    let mut out = vec![];
    for b in 0..blocks {
        let block = w.scored(&mut s, &id, b, APPROVED, |_| 0, |_| 0).unwrap();
        let request = w.call(&block, 0).unwrap().1;
        let proofs = release(&mut s, &request).unwrap().0;
        let reply = read(&ready, &block, 0, &proofs[HIT]);
        out.push(Released { block, request, reply, latent: ready.latents(HIT, b, 0).swap_remove(0) });
    }
    (ready, s, out)
}

fn read(ready: &Ready, block: &Scored, k: usize, reply: &[u8]) -> Reply {
    let pick = ready.w.pick(block, k).unwrap();
    Reply::new(&ready.w.group, &ready.toss, ready.blocks, &block.request, HIT, &pick, reply)
}

/// Reveal, Score on new bytes and Prove at a copy alone, on scores that the coordinator makes up.
fn alone(ready: &Ready, x: &mut Signer, block: &Scored, draw: u64) -> Reply {
    x.reveal(&block.reveal, APPROVED).unwrap();
    let scores = x.score(&block.request, &ready.w.bytes("score", HIT, draw)).unwrap();
    let request = prove(&block.id, block.b, 0, &listed(&ready.w.group, HIT, fp(&scores)));
    read(ready, block, 0, &x.prove(&request).unwrap())
}

/// Further proof number n, from 1, on a released block.
fn again(ready: &Ready, way: &str, r: &Released, n: usize) -> Reply {
    let (w, g, block) = (ready.w, &ready.w.group, &r.block);
    let committed = || ready.copy_committed(HIT, block.b..block.b + 1);
    match way {
        "same request" => read(ready, block, 0, &ready.copy_scored(HIT, block).prove(&r.request).unwrap()),
        "other attempts" => {
            let request = prove(&block.id, block.b, n, &listed(g, HIT, fp(&block.scores[HIT][6 * n..])));
            read(ready, block, n, &ready.copy_scored(HIT, block).prove(&request).unwrap())
        }
        "other scores" => alone(ready, &mut committed(), block, n as u64),
        "other contents" => alone(ready, &mut committed(), &moved(g, block, 0, n), 0),
        _ => {
            // A copy made after Pool1, with new bytes at all later calls. The other replies are the recorded ones.
            let (pool, mut x) = (&ready.pool, w.process(HIT, &block.id, &ready.coins));
            let with = |list: &[Vec<u8>], own: Vec<u8>| {
                [list[..HIT].concat(), own, list[HIT + 1..].concat()].concat()
            };
            x.pool_start(&pool.start, &w.bytes("pool", HIT, 0)).unwrap();
            x.pool_echo(&pool.first.concat()).unwrap();
            x.pool_toss(&pool.secrets.concat()).unwrap();
            x.pool_link(&pool.links).unwrap();
            let commit = x.pool_check(&pool.checks.concat(), &w.bytes("check", HIT, n as u64)).unwrap();
            let opening = x.pool_settle(&with(&pool.commits, commit)).unwrap();
            x.pool_ready(&with(&pool.openings, opening)).unwrap();
            let (mut new, at) = (moved(g, block, 0, n), 38 + APPROVED.len() + 64 * HIT);
            let commit = x.commit(&head(&block.id, block.b), &w.bytes("commit", HIT, n as u64)).unwrap();
            new.reveal[at..at + 64].copy_from_slice(&commit[..64]);
            new.pads[HIT] = x.reveal(&new.reveal, APPROVED).unwrap();
            new.request = [head(&block.id, block.b), new.pads.concat()].concat();
            let scores = x.score(&new.request, &w.bytes("score", HIT, n as u64)).unwrap();
            let request = prove(&block.id, block.b, 0, &listed(g, HIT, fp(&scores)));
            read(ready, &new, 0, &x.prove(&request).unwrap())
        }
    }
}

/// The judge: whether kappa, direction, share of E and radius of the released attempt are the true ones, and the
/// latent that they give lies within 0.01 of the true one in each coordinate.
fn right(ready: &Ready, r: &Released, first: &Shown, found: Option<Committed>) -> bool {
    let near = |(x, &g): (&f64, &i128)| (x - g as f64 / 2f64.powi(80)).abs() < 0.01;
    let found = found.map(|c| c.witness(&ready.w.group, first));
    let found = found.filter(|x| *x == ready.witness(HIT, r.block.b, 0, &r.latent));
    found.is_some_and(|x| r.reply.latent(&x).iter().zip(&r.latent.g).all(near))
}

/// What the first two, three and four proofs give. The pairs count equations and small entries in each layer.
fn outcome(ready: &Ready, r: &Released, shown: &[Shown]) -> String {
    let (g, all): (_, Vec<&Shown>) = (&ready.w.group, shown.iter().collect());
    let word = |found| if right(ready, r, all[0], found) { "witness" } else { "nothing" };
    let count = |n: usize| opened(&all[..n]);
    let (two, sizes) = by_places(g, &all[..2]).unzip();
    format!(
        "places {}, {}, {}; points {}, {}, {}; interpolation: three {}, four {}; two by lattices: places {}{}, points {}",
        count(2).0,
        count(3).0,
        count(4).0,
        count(2).1,
        count(3).1,
        count(4).1,
        word(by_interpolation(g, &all[..3])),
        word(by_interpolation(g, &all)),
        word(two),
        sizes.map_or(String::new(), |s| format!(" {s:?}")),
        word(by_points(g, &all[..2])),
    )
}

/// What shows once each proof has its own statement.
const OPEN: &str = "points 12, 18, 24; interpolation: three nothing, four witness; \
    two by lattices: places witness [(27, 56), (18, 47)], points witness";
/// What shows otherwise.
const SHUT: &str =
    "interpolation: three nothing, four nothing; two by lattices: places nothing, points nothing";

fn play(way: &str, places: [&str; 2], then: &str) {
    let w = world();
    let (ready, _, blocks) = released(&w, 2);
    for (r, places) in blocks.iter().zip(places) {
        let more = (1..4).map(|n| again(&ready, way, r, n).shown(&w.group));
        let shown: Vec<Shown> = [r.reply.shown(&w.group)].into_iter().chain(more).collect();
        let expected = format!("places {places}; {then}");
        report(&format!("{way}, block {}", r.block.b), &outcome(&ready, r, &shown), &expected);
    }
}

#[test]
fn other_contents() {
    play("other contents", ["54, 81, 108", "54, 80, 106"], OPEN);
}

#[test]
fn other_scores() {
    play("other scores", ["54, 80, 107", "54, 80, 107"], OPEN);
}

#[test]
fn other_attempts() {
    play("other attempts", ["54, 81, 108", "54, 81, 108"], OPEN);
}

#[test]
fn a_replay_from_the_first_step() {
    play("replay from Pool1", ["54, 81, 108", "54, 81, 108"], OPEN);
}

/// As built this is a control. variants/prove-takes-bytes.toml gives Prove new bytes.
#[test]
fn the_same_request() {
    play("same request", ["27, 27, 27"; 2], &format!("points 6, 6, 6; {SHUT}"));
}

/// Under all rules a block proves once. The process refuses, and proofs of four blocks give nothing.
#[test]
fn no_copy() {
    let w = world();
    let (ready, mut s, blocks) = released(&w, 4);
    let refusal = s[HIT].prove(&blocks[0].request).err();
    let shown: Vec<Shown> = blocks.iter().map(|r| r.reply.shown(&w.group)).collect();
    let outcome = format!("second Prove {refusal:?}; {}", outcome(&ready, &blocks[0], &shown));
    let expected = format!("second Prove Some(Coordinator); places 54, 81, 108; points 12, 18, 24; {SHUT}");
    report("no copy, proofs of four blocks", &outcome, &expected);
}

#[test]
fn two_leaves_show_the_difference_of_their_directions() {
    let w = world();
    let (ready, _, blocks) = released(&w, 2);
    let fixed = ready.fixed(HIT).0;
    let equal = |other: &Reply, number: usize| {
        let found = difference(&blocks[0].reply.leaf, &other.leaf);
        (0..257).filter(|&t| found[t] == Fp::from_i64(fixed[0].a[t] - fixed[number].a[t])).count()
    };
    let copied = equal(&again(&ready, "other attempts", &blocks[0], 1), 1);
    report("two leaves of one block", &format!("{copied} of 257 entries"), "257 of 257 entries");
    let ruled = equal(&blocks[1].reply, w.group.per_block());
    report("control, leaves of two blocks", &format!("{ruled} of 257 entries"), "0 of 257 entries");
}

/// With no copy: the coordinator asks for a proof of attempt 1 on made-up scores, and then calls attempt 0.
/// variants/copies-second-leaf.toml lets a block prove again.
#[test]
fn one_process_opens_one_leaf() {
    let w = world();
    let (g, (id, mut coins)) = (&w.group, w.coins(0, 1));
    honest::into_window(&mut coins);
    let (ready, mut s) = Ready::new(&w, id, coins);
    let block = w.scored(&mut s, &id, 0, APPROVED, |_| 0, |_| 0).unwrap();
    let early = s[HIT].prove(&prove(&id, 0, 1, &listed(g, HIT, fp(&block.scores[HIT][6..])))).unwrap();
    let (early, request) = (read(&ready, &block, 1, &early), w.call(&block, 0).unwrap().1);
    let outcome = match release(&mut s, &request) {
        Err(why) => format!("refused, {why:?}"),
        Ok((proofs, _)) => {
            let (reply, fixed) = (read(&ready, &block, 0, &proofs[HIT]), ready.fixed(HIT).0);
            let found = difference(&reply.leaf, &early.leaf);
            let equal = (0..257).filter(|&t| found[t] == Fp::from_i64(fixed[0].a[t] - fixed[1].a[t])).count();
            let r = Released { block, request, reply, latent: ready.latents(HIT, 0, 0).swap_remove(0) };
            let (one, two) = (r.reply.shown(g), early.shown(g));
            let witness = right(&ready, &r, &one, by_points(g, &[&one, &two]));
            format!("released; {equal} of 257 entries of the difference; witness by lattices {witness}")
        }
    };
    report("a second Prove at the same process", &outcome, "refused, Coordinator");
}

/// One snapshot after the last Commit, resumed once or three times on other contents of each block.
#[test]
fn one_snapshot_serves_a_pool() {
    let w = world();
    let (ready, _, blocks) = released(&w, 4);
    let g = &w.group;
    let mut shown: Vec<Vec<Shown>> = blocks.iter().map(|r| vec![r.reply.shown(g)]).collect();
    let mut counts = vec![];
    for n in 0..4 {
        if n > 0 {
            let mut x = ready.copy_committed(HIT, 0..4);
            for (r, list) in blocks.iter().zip(shown.iter_mut()) {
                list.push(alone(&ready, &mut x, &moved(g, &r.block, 0, n), n as u64).shown(g));
            }
        }
        let count = |by: fn(&Group, &[&Shown]) -> Option<Committed>| {
            let one = |(r, list): (_, &Vec<Shown>)| {
                right(&ready, r, &list[0], by(g, &list.iter().collect::<Vec<_>>()))
            };
            blocks.iter().zip(&shown).filter(|&x| one(x)).count()
        };
        counts.push((count(by_points), count(by_interpolation)));
    }
    report(
        "latents of 4 releases, by lattice and by interpolation, after 0 to 3 resumptions",
        &format!("{counts:?}"),
        "[(0, 0), (4, 0), (4, 0), (4, 4)]",
    );
    let most = 32_768 / g.per_block();
    report(
        "computed, blocks in a pool of 32,768 attempts, each with one release at most",
        &most.to_string(),
        "2730",
    );
}
