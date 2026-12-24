//! Pingo with helpers online, on masks from seeds and the real engine: one keeper too many, and bytes that repeat at
//! Name at one signer. The coordinator is corrupt. It reads messages and the keys of the corrupt holders, and only a
//! judge reads other keys.
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../glaze/helped/tests/common/mod.rs"]
mod common;
mod helped_support;
use attacks_pingo::fit::{C, Roots, Slope, back, cosine, least_squares, rms, roots, roots_of};
use attacks_pingo::plain::score;
use attacks_pingo::{NEVER, expect, forges, say};
use common::rig::{CTX, World, set, world};
use common::{Source, approval, keys};
use glaze_helped::coordinator::{After, Coordinator, Session};
use glaze_helped::key::{Group, Key, Store};
use glaze_helped::lab::{Cheat, rule};
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::session::Pool;
use glaze_helped::{Abort, Layout};
use harness::Meter;
use harness::seed::Seeds;
use harness::stock::verifies;
use helped_support::{Split, first_part, image_less, piece, residues, second_part};
use mldsa::{Poly, ring};
use pingo::engine::{Relay, Replies};
use pingo::field::Fe;
use pingo::hash::{Digest, number};
use pingo::names::{self, CELL_BYTES, HASH, SD};
use pingo::params::{CELL, DIM, FOLD, LEAF, SIZES, at, centre};
use pingo::wire::{self, Reader};
use pingo::{latent, stream, tree};
use rayon::prelude::*;
use std::sync::{Arc, OnceLock};

/// On teams, the stores of the f + 1 keepers are read after the pool, and all processes stay honest. The coordinator
/// names to each active signer approvers that lack it, so that it helps, with one set for all that keep no lock where T_0
/// allows it. No idle signer and no holder outside is asked. Gates, approval keys, masks and locks come from the stolen
/// keys, under the content and view of each sender. Keepers that are corrupt before the pool can run the same steps.
/// It gives the counts of signatures and of answered blocks among six.
fn keepers_sign(n: usize, active: usize, closed: bool, approvers: usize) -> Result<[usize; 2], Abort> {
    let row = find(Kind::Teams, false, n, active).unwrap();
    let (f, t, teams) = (row.base.f, row.base.t, keys::lists(&row));
    let plan = Plan::new(&row, approvers, &teams).unwrap();
    let plan = if closed { plan.close().unwrap() } else { plan };
    let (signers, named) = keys::sets(&plan, 0);
    let (keepers, others) = named.split_at(f + 1);
    let idle = |j: &usize| signers.contains(j) && !named.contains(j);
    let outside = |j: &usize| !signers.contains(j);
    let rest = (0..n).filter(idle).chain((0..n).filter(|j| !closed && outside(j)));
    let order: Vec<usize> = keepers.iter().copied().chain(rest).chain(others.iter().copied()).collect();
    let without = |p: usize| Vec::from_iter(order.iter().copied().filter(|&j| j != named[p]).take(approvers));
    let v = |p| Some(without(p)).filter(|v| v.len() == approvers).unwrap_or(order[..approvers].to_vec());
    let last = teams[active - 1];
    assert!(
        plan.seeded().unwrap().iter().any(|g| g & last == last && g & set(keepers) == 0),
        "a piece is hidden"
    );
    let w: &'static World =
        Box::leak(Box::new(world(&plan, &signers, &named, &order[..approvers], "keepers")));
    let mut run = w.ready(Layout { blocks: 6, attempts: 8 }, Source::Engine, &|_, _| {});
    let (kid, mu, mut signed, mut answered) = (run.group.kid, run.mu(CTX, NEVER), 0, 0);
    let [pid, _, tr] = run.coordinator.names().map(|x| *x);
    for b in 0..6 {
        let committed = run.committed(b);
        let (mut s, each) = run.coordinator.reveal(committed, w.v, CTX, NEVER)?;
        let (cms, padded) = each[0][10..].split_at(64 * active);
        let sum = names::sum(&pid, b, padded);
        let ct = |p| glaze_helped::names::content(&tr, b, &mu, set(&v(p)), cms, &sum);
        let mut sent = vec![vec![0; 32 * (f + 1)]; n];
        for (p, &i) in named.iter().enumerate() {
            let ask = [&number(b)[..], &set(&v(p)).to_le_bytes(), &each[0][10..], &mu].concat();
            let mut sd: [u8; SD] = run.at(p).help(&ask)?.try_into().unwrap();
            for j in (0..n).filter(|j| p <= f && (idle(j) || outside(j))) {
                if idle(&j) {
                    names::cover(&ct(p), j, i, &run.gate(&ct(p), j, i), &mut sd);
                } else if v(p).contains(&j) {
                    let key = glaze_helped::names::approval(&run.link(i, j), &kid, &mu, j, i);
                    names::cover(&ct(p), j, i, &key, &mut sd);
                }
                // The coordinator's code takes off covers on the keys that it is given, here zeros.
                if idle(&j) || (w.v >> j) & 1 == 1 {
                    names::cover(s.content(), j, i, &[0; 32], &mut sd);
                }
            }
            sent[i] = sd.to_vec();
        }
        let request = run.coordinator.revealed(&mut s, &sent)?;
        let scores = run.scores(b, &request)?;
        let Some((_, request)) = run.coordinator.scored(&mut s, &scores)? else { continue };
        let proofs = run.proofs(b, &request)?;
        let asks = run.coordinator.proved(&mut s, &proofs)?;
        let replies = run.each(&Vec::from_iter(0..active), |p, x| x.answer(&asks[p]))?;
        let bare = |p: usize| {
            let vw = names::view(&ct(p), &asks[p][2..4 + HASH + 2 * active], &proofs).0;
            let mut z: Vec<Poly> =
                wire::unpack(&replies[p][32 * (f + 1)..], 23, 1280).unwrap().as_chunks().0.to_vec();
            for o in (0..active).filter(|&o| o != p && o.min(p) <= f) {
                let (key, pair) = (run.link(named[o.min(p)], named[o.max(p)]), set(&[named[p], named[o]]));
                names::shift(&mut stream::one("pingo/mask", &key, pair, &vw), o < p, &mut z);
            }
            if p <= f {
                let key = run.keys[p].seeds().locks(&vw, &Vec::from_iter(0..=f)).own.unwrap();
                names::shift(&mut names::lock(&vw, named[p], &key), false, &mut z);
                names::shift(&mut names::lock(s.view(), named[p], &Fe::ZERO), true, &mut z);
            }
            let mut out = vec![0; 32 * (f + 1)];
            z.iter().for_each(|l| wire::pack(l, 23, &mut out));
            out
        };
        let mut bare: Vec<_> = (0..active).map(bare).collect();
        bare.resize(t, vec![0; 32 * (f + 1)]);
        let signature = run.coordinator.answered(s, &bare)?;
        answered += 1;
        signed += usize::from(signature.is_some_and(|x| verifies(&run.group.public.pk, CTX, NEVER, &x)));
    }
    Ok([signed, answered])
}

/// One step above a bound, no set lacks a signer on six teams, and the first signer refuses to help inside V. On nine
/// teams the two signers that keep no lock get two sets, and the mask between them stays.
fn keepers_on(n: usize, active: usize, cases: [(bool, usize, bool); 4]) {
    for (closed, approvers, signs) in cases {
        let (got, kind) =
            (keepers_sign(n, active, closed, approvers), if closed { "closed" } else { "open" });
        say!(
            "{active} teams among {n}, {kind} key, {approvers} approvers: signatures with no approval, answered \
             blocks: {got:?}"
        );
        expect(got.is_ok_and(|x| x[0] > 0) == signs && got.is_ok_and(|x| x[1] > 0) == (signs || active == 9));
    }
}

#[test]
fn the_stores_of_the_keepers_sign_on_six_teams() {
    keepers_on(25, 6, [(false, 24, true), (false, 25, false), (true, 8, true), (true, 9, false)]);
}

#[test]
#[ignore = "about half a minute on four cores"]
fn the_stores_of_the_keepers_sign_on_nine_teams() {
    keepers_on(19, 9, [(false, 17, true), (false, 18, false), (true, 11, true), (true, 12, false)]);
}

const S: Seeds = Seeds::Fixed("helped repeats");
const ONE: &[u8] = b"one";

/// A generated key on stock pieces for the pair {0, 1} and the triangle {2, 3, 4}, with three approvers. The places
/// hold the parties 0, 3 and 4, which are active, and then 1 and 2.
fn five() -> &'static (Vec<Store>, Vec<Arc<Key>>) {
    static KEYS: OnceLock<(Vec<Store>, Vec<Arc<Key>>)> = OnceLock::new();
    KEYS.get_or_init(|| {
        let plan = keys::plan(&find(Kind::Triangle, true, 5, 3).unwrap());
        let stores = keys::generated(&mut Meter::new(5), &plan, S).stores;
        let held = [0, 3, 4, 1, 2].map(|i| Arc::new(stores[i].key(&[0, 1, 2, 3, 4], &[0, 3, 4]).unwrap()));
        (stores, held.to_vec())
    })
}

fn group() -> &'static Arc<Group> {
    five().1[0].group()
}

/// What the coordinator keeps of a pool.
struct Log {
    layout: Layout,
    names: Vec<Vec<u8>>,
    rounds: Vec<Vec<Vec<u8>>>,
    roots: Vec<Vec<u8>>,
    coins: Vec<u16>,
}

fn named(key: &Arc<Key>, layout: Layout, bytes: u64, without: u32) -> (Coordinator, Pool, Vec<u8>) {
    let (c, request) = Coordinator::new(key.group().clone(), key.set(), key.active(), layout).unwrap();
    let (mut pool, sent) =
        Pool::name(key.clone(), &request, layout, &S.get("name", key.place(), bytes)).unwrap();
    pool.cheat(Cheat { without, ..Cheat::default() });
    (c, pool, sent)
}

/// A pool of all signers, in which all leave these rules out.
fn first(keys: &[Arc<Key>], layout: Layout, pool: u64, without: u32) -> (Coordinator, Vec<Pool>, Log) {
    let (one, t) = (|key| named(key, layout, pool, without), keys.len());
    let (mut pools, names): (Vec<_>, Vec<_>) = keys.iter().map(one).map(|x| (x.1, x.2)).unzip();
    let mut c = one(&keys[0]).0;
    let list = c.named(&names).unwrap();
    let mut relay = Relay::new(&keys[0].group().d, c.names()[0], layout);
    let (mut rounds, mut coins) = (Vec::new(), Vec::new());
    let mut sent: Vec<_> = pools.iter_mut().map(|x| x.start(&list).unwrap()).collect();
    let roots: Vec<_> = loop {
        if let Replies::Last(_, last) = relay.round(&sent).unwrap() {
            coins = last.masked;
        }
        rounds.push(sent.clone());
        match c.coins(&sent).unwrap() {
            After::Coins(m) => sent = pools.iter_mut().map(|x| x.coins(&m).unwrap()).collect(),
            After::Roots(m) => {
                break (0..t)
                    .map(|p| pools[p].roots(&m[p], &S.get("roots", p, pool << 32)).unwrap())
                    .collect();
            }
        }
    };
    let lists = c.rooted(&roots).unwrap();
    let toss = c.tossed(&(0..t).map(|p| pools[p].toss(&lists[p]).unwrap()).collect::<Vec<_>>()).unwrap();
    pools.iter_mut().for_each(|x| x.ready(&toss).unwrap());
    (c, pools, Log { layout, names, rounds, roots, coins })
}

/// The signer at place p alone, on these bytes of Name and new ones at Roots. The coordinator lists its reply beside
/// the old ones, replays the engine and the roots of the others, and returns a constant polynomial through its point.
fn again(log: &Log, p: usize, name: u64, bytes: u64, without: u32) -> Option<(Coordinator, Pool)> {
    let (mut c, mut hit, own) = named(&five().1[p], log.layout, name, without);
    let (mut names, mut roots) = (log.names.clone(), log.roots.clone());
    names[p] = own;
    hit.start(&c.named(&names).unwrap()).unwrap();
    for sent in &log.rounds {
        match c.coins(sent).unwrap() {
            After::Coins(m) => drop(hit.coins(&m).ok()?),
            After::Roots(m) => roots[p] = hit.roots(&m[p], &S.get("roots", p, bytes)).ok()?,
        }
    }
    let point = hit.toss(&c.rooted(&roots).unwrap()[p]).ok()?;
    hit.ready(&c.tossed(&vec![point; 5]).unwrap()).ok()?;
    Some((c, hit))
}

/// The seed that opens the cm of place p, if its reply to Reveal lies under covers of corrupt idle signers alone.
fn uncovered(
    pid: &Digest,
    s: &Session,
    b: usize,
    p: usize,
    cm: &[u8],
    sent: &[u8],
    corrupt: &[usize],
) -> Option<[u8; SD]> {
    let (i, attempts) = (five().1[p].party(), 1);
    (0..1 << corrupt.len()).find_map(|some| {
        let mut sd: [u8; SD] = sent.try_into().unwrap();
        for key in (0..corrupt.len()).filter(|x| (some >> x) & 1 == 1).map(|x| &five().1[corrupt[x]]) {
            let (j, mut gate) = (key.party(), [0; 32]);
            stream::one("pingo/gate", &key.links()[i], set(&[i, j]), &names::input(s.content(), &[j, i]))
                .squeeze(&mut gate);
            names::cover(s.content(), j, i, &gate, &mut sd);
        }
        (names::commit(&names::input(pid, &[b, i]), &sd, attempts).0 == cm).then_some(sd)
    })
}

fn direction(layout: Layout, proof: &[u8]) -> Vec<i128> {
    let (at, extra) = (32 + 64 * tree::depth(layout.attempts), group().d.extra);
    wire::unpack_masked(&proof[at..at + wire::masked_len(&SIZES, extra)], &SIZES, extra).unwrap()[..DIM]
        .to_vec()
}

/// What a replay of a block shows of attempt 0.
struct Shown {
    score: u16,
    c: [i64; 256],
    direction: Vec<i128>,
}

/// Block b at the replayed signer alone. The coordinator makes up the commitments, seeds and scores of the other slots.
fn replay(
    log: &Log,
    (c, hit): &mut (Coordinator, Pool),
    p: usize,
    b: usize,
    how: &How,
    bytes: u64,
) -> Option<Shown> {
    let (g, pid, count, parties) = (group(), *c.names()[0], log.layout.attempts, [0, 3, 4]);
    let mut sds: Vec<[u8; SD]> = (0..3).map(|a| S.get("made up", a, bytes)).collect();
    let cm = |a: usize| names::commit(&names::input(&pid, &[b, parties[a]]), &sds[a], count).0;
    let mut commits: Vec<_> = (0..3).map(|a| [&cm(a)[..], &vec![0; count * CELL_BYTES]].concat()).collect();
    commits[p] = hit.commit(&number(b), &S.get("commit", p, bytes)).unwrap();
    let (s, each) = c.reveal(c.committed(b, &commits).unwrap(), set(how.approvers), b"", ONE).unwrap();
    let sent = match how.approvers.contains(&parties[p]) {
        true => hit.approve(&each[p], &approval(g, &[0, 1, 2, 3, 4], parties[p], b"", ONE)).unwrap(),
        false => hit.help(&each[p]).unwrap(),
    };
    let bare = uncovered(&pid, &s, b, p, &commits[p][..64], &sent, how.idle);
    sds[p] = bare.unwrap_or(sent.try_into().unwrap());
    let own = hit.score(&[&number(b)[..], &sds.concat()].concat(), &S.get("score", p, bytes)).ok()?;
    let (cms, padded) = (&each[p][10..202], &each[p][202..202 + count * CELL_BYTES]);
    let cells = names::open(&pid, b, &parties, cms, padded, &sds).unwrap();
    let mu = mldsa::hash::mu(&g.public.tr, b"", ONE).unwrap();
    let pick = pingo::steer::steer(&g.steering, &mu, &cells[..6], 3)?;
    let mut listed = [0, 0, 0];
    listed[p] = score(&own, 0);
    listed[(p + 1) % 3] = (g.d.low + 100).wrapping_sub(log.coins[b * count]).wrapping_sub(listed[p]) & 8191;
    let call =
        [number(b), number(0), listed[0].to_le_bytes(), listed[1].to_le_bytes(), listed[2].to_le_bytes()];
    let proof = hit.prove(&call.concat()).ok()?;
    Some(Shown { score: listed[p], c: pick.c, direction: direction(log.layout, &proof) })
}

/// The rules that all leave out, the approvers that the coordinator names, and the places of corrupt idle signers.
struct How {
    without: u32,
    approvers: &'static [usize],
    idle: &'static [usize],
}

/// The mean radius of a latent.
const RADIUS: f64 = 16.016;

/// A latent at the mean radius, from a difference of masked directions.
fn turned(tr: &Digest, b: usize, k: usize, party: usize, a: &[f64]) -> Vec<f64> {
    let m = latent::twist(tr, b, k, party).matrix();
    let row = |r: usize| (0..DIM).map(|t| m[r * DIM + t] as f64 * a[t]).sum::<f64>() * RADIUS / 2f64.powi(37);
    (0..DIM).map(row).collect()
}

/// Replays of one block, and kappa by least squares on the first counts of them. The mean of the masked directions
/// stands for their mask, and all scores lie under one mask.
fn kappa(p: usize, how: &How, counts: &[usize]) -> Vec<[f64; 256]> {
    let log = first(&five().1, Layout { blocks: 1, attempts: 1 }, 0, how.without).2;
    let one = |j| {
        let mut run = again(&log, p, 0, j, how.without)?;
        Some((replay(&log, &mut run, p, 0, how, j)?, *run.0.names()[2]))
    };
    let seen: Vec<_> = (1..=*counts.last().unwrap() as u64).into_par_iter().filter_map(one).collect();
    let fit = |&count: &usize| {
        let seen = &seen[..count.min(seen.len())];
        let moved = |x: &Shown, t: usize| (x.direction[t] - seen[0].0.direction[t]) as f64;
        let mean: Vec<_> =
            (0..DIM).map(|t| seen.iter().map(|x| moved(&x.0, t)).sum::<f64>() / count as f64).collect();
        let row = |(x, tr): &(Shown, Digest)| {
            let a: Vec<_> = (0..DIM).map(|t| moved(x, t) - mean[t]).collect();
            let g = turned(tr, 0, 0, five().1[p].party(), &a);
            let (c, g0) = (roots_of(&x.c), roots(g[..256].try_into().unwrap()));
            let r = back(&std::array::from_fn(|k| c[k].conj() * g0[k]));
            [r[0]].into_iter().chain((1..128).map(|t| r[t] - r[256 - t])).chain([g[256], 1.0]).collect()
        };
        let rows: Vec<Vec<f64>> = seen.par_iter().map(row).collect();
        let bare =
            |x: &Shown| (x.score.wrapping_sub(seen[0].0.score).wrapping_add(4096) & 8191) as f64 - 4096.0;
        let found = least_squares(&rows, &seen.iter().map(|x| bare(&x.0)).collect::<Vec<_>>()).unwrap();
        let at = |t: usize| {
            if t < 128 {
                found[t]
            } else if t > 128 {
                -found[256 - t]
            } else {
                0.0
            }
        };
        std::array::from_fn(|t| -16384.0 * at(t))
    };
    if seen.is_empty() { Vec::new() } else { counts.iter().map(fit).collect() }
}

/// The judge: the cosine on the coefficients 1 to 127, and the relative error at the roots.
fn judged(p: usize, found: &[f64; 256]) -> (f64, f64) {
    let truth = five().1[p].turns()[0].as_ref().unwrap().shape.kappa;
    let (x, y) = (roots(found), roots_of(&truth));
    let near = cosine(&found[1..128], &truth.map(|v| v as f64)[1..128]);
    (near, rms((0..128).map(|k| x[k].0 / y[k].0 - 1.0)))
}

/// Each count comes with a bound on the error.
fn kappa_shows(counts: &[usize], most: &[f64]) {
    let cases = [
        (
            0,
            How { without: rule::HELPERS, approvers: &[2, 3, 4], idle: &[4] },
            "gates from approvers only, party 2 corrupt",
        ),
        (1, How { without: 0, approvers: &[0, 1, 2], idle: &[3, 4] }, "all rules, both idle signers corrupt"),
    ];
    for (p, how, what) in cases {
        let found = kappa(p, &how, counts);
        for ((count, found), most) in counts.iter().zip(&found).zip(most) {
            let ((near, error), first) =
                (judged(p, found), std::array::from_fn(|t| if t == 0 { found[0] } else { 0.0 }));
            say!(
                "{what}, no approval, {count} replays: kappa at cosine {near:.3}, error {:.1}% at the roots ({:.0}% for \
                 its first coefficient alone)",
                100.0 * error,
                100.0 * judged(p, &first).1
            );
            expect(error < *most);
        }
        expect(found.len() == counts.len());
    }
}

#[test]
fn a_repeat_at_name_shows_kappa() {
    kappa_shows(&[300], &[0.12]);
    let kept = kappa(0, &How { without: 0, approvers: &[2, 3, 4], idle: &[4] }, &[10]).len();
    let log = first(&five().1, Layout { blocks: 1, attempts: 1 }, 0, rule::HELPERS).2;
    let fresh = again(&log, 0, 1, 1, rule::HELPERS).is_none();
    say!("control, all rules beside an honest idle helper: no replay gives a score: {}", kept == 0);
    say!("control, new bytes at Name, with their hash in the list: the replay does not get ready: {fresh}");
    expect(kept == 0 && fresh);
}

#[test]
#[ignore = "about a minute on four cores"]
fn a_repeat_at_name_shows_kappa_closely() {
    kappa_shows(&[500, 1000, 2000], &[0.07, 0.04, 0.025]);
}

/// The centres of the cells of attempt k, from a reply to Commit and the seed of its pad.
fn centres(name: &[u8], sd: &[u8], commit: &[u8], k: usize) -> Vec<Poly> {
    let pad = names::commit(name, sd.try_into().unwrap(), (commit.len() - 64) / CELL_BYTES).1;
    let cells = wire::unpack(&commit[64..], 10, pad.len()).unwrap();
    let cell = |x: usize| i64::from(cells[1536 * k + x].wrapping_sub(pad[1536 * k + x]) & 1023);
    residues(&(0..1536).map(|x| CELL * cell(x) + CELL / 2).collect::<Vec<_>>())
}

/// The releases of one pool, with two replays of party 0: their count, the count of signatures, and for each of the
/// eleven parts the sum of response times latent at the roots, for the own latent and for that of the release before.
fn releases(pool: u64, image: &[Poly]) -> (usize, usize, [Vec<Roots>; 2]) {
    let (layout, how) = (
        Layout { blocks: 40, attempts: 4 },
        How { without: rule::HELPERS, approvers: &[0, 3, 4], idle: &[] },
    );
    let (c, mut pools, log) = first(&five().1, layout, pool, how.without);
    let (g, keys, [pid, _, tr]) = (group(), &five().1, c.names());
    let mut replays: Vec<_> =
        (1..3).map(|r| again(&log, 0, pool, (pool << 32) + r, how.without).unwrap()).collect();
    let (mut count, mut signed, mut before) = (0, 0, [C::default(); 128]);
    let mut sums = [vec![[C::default(); 128]; 11], vec![[C::default(); 128]; 11]];
    for b in 0..layout.blocks {
        let bytes = (pool << 32) + ((b as u64) << 8);
        let commits: Vec<_> =
            (0..3).map(|p| pools[p].commit(&number(b), &S.get("commit", p, bytes)).unwrap()).collect();
        let (mut s, each) =
            c.reveal(c.committed(b, &commits).unwrap(), set(how.approvers), b"", ONE).unwrap();
        let mut sent = vec![Vec::new(); 5];
        for p in 0..5 {
            let ok = approval(g, keys[p].set(), keys[p].party(), b"", ONE);
            sent[keys[p].party()] = if p < 3 {
                pools[p].approve(&each[p], &ok).unwrap()
            } else {
                pools[p].help(&each[p]).unwrap()
            };
        }
        // The seeds come bare. The coordinator's code takes covers off, so it is handed them covered.
        for (a, i) in [0, 3, 4].into_iter().enumerate() {
            let mut sd: [u8; SD] = sent[i][..].try_into().unwrap();
            [1, 2]
                .into_iter()
                .for_each(|j| names::cover(s.content(), j, i, &sent[j][32 * a..32 * a + 32], &mut sd));
            sent[i] = sd.to_vec();
        }
        let request = c.revealed(&mut s, &sent).unwrap();
        let scores: Vec<_> =
            (0..3).map(|p| pools[p].score(&request, &S.get("score", p, bytes)).unwrap()).collect();
        let Some((k, call)) = c.scored(&mut s, &scores).unwrap() else { continue };
        let proofs: Vec<_> = (0..3).map(|p| pools[p].prove(&call).unwrap()).collect();
        let each = c.proved(&mut s, &proofs).unwrap();
        let replies: Vec<_> = (0..5).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
        let (vw, challenge) = (*s.view(), names::challenge(&each[0][4..4 + HASH]).0);
        signed += usize::from(c.answered(s, &replies).unwrap().is_some());
        // The response of party 0, with its lock and the masks of both cheaters taken off.
        let mut z: Vec<Poly> = wire::unpack(&replies[0][96..], 23, 1280).unwrap().as_chunks().0.to_vec();
        let xi = replies.iter().fold(Fe::ZERO, |x, r| x + Reader::new(r).field().unwrap());
        names::shift(&mut names::lock(&vw, 0, &xi), false, &mut z);
        for cheat in &keys[1..3] {
            let pair = set(&[0, cheat.party()]);
            names::shift(&mut stream::one("pingo/mask", &cheat.links()[0], pair, &vw), false, &mut z);
        }
        let w = centres(&names::input(pid, &[b, 0]), &request[2..2 + SD], &commits[0], k);
        second_part(g, &mut z, &w, &challenge, image);
        let others: Vec<_> =
            (0..2).filter_map(|r| replay(&log, &mut replays[r], 0, b, &how, bytes + 1 + r as u64)).collect();
        if others.len() < 2 {
            continue;
        }
        let own = direction(layout, &proofs[0]);
        let a: Vec<_> =
            (0..DIM).map(|t| others.iter().map(|x| (own[t] - x.direction[t]) as f64 / 2.0).sum()).collect();
        let latent = roots(turned(tr, b, k, 0, &a)[..256].try_into().unwrap());
        for l in 0..11 {
            let y = roots_of(&z[l].map(ring::centre));
            for r in 0..128 {
                sums[0][l][r] += latent[r].conj() * y[r];
                sums[1][l][r] += before[r].conj() * y[r];
            }
        }
        (count, before) = (count + 1, latent);
    }
    (count, signed, sums)
}

/// Gates come from approvers only. The active parties 3 and 4 are corrupt, party 0 approves one message, and its bytes
/// of Name repeat. Its rest is the piece that the cheaters lack.
#[test]
#[ignore = "about eight minutes on four cores"]
fn a_repeat_at_name_gives_the_hidden_piece() {
    let (g, stores) = (group(), &five().0);
    let sides =
        [piece(&stores[3], set(&[2, 3])), piece(&stores[3], set(&[3, 4])), piece(&stores[4], set(&[2, 4]))];
    let sides = residues(&(0..2816).map(|x| sides.iter().map(|p| p[x]).sum()).collect::<Vec<_>>());
    let image = image_less(g, &sides);
    let how = How { without: rule::HELPERS, approvers: &[0, 3, 4], idle: &[] };
    let start = roots(&kappa(0, &how, &[2000])[0]);
    let kept = kappa(0, &How { without: 0, ..how }, &[10]).len();
    say!(
        "one approval of party 0, 2000 replays for kappa, two for each pool, with two blocks for each release"
    );
    say!("control, all rules beside honest idle helpers: no replay gives a score: {}", kept == 0);
    expect(kept == 0);
    let pools: Vec<_> = (1..=80).into_par_iter().map(|pool| releases(pool, &image)).collect();
    let (scale, v) = (2f64.powi(22) / 2f64.ln(), pingo::shape::variances(&g.d.row).map(|x| x as f64));
    let rest = &five().1[0].turns()[0].as_ref().unwrap().shape.rest;
    for used in [20, 40, 50, 60, 70, 80] {
        let count: usize = pools[..used].iter().map(|x| x.0).sum();
        let mut out = Vec::new();
        for which in 0..2 {
            let sum =
                |l: usize, r: usize| pools[..used].iter().fold(C::default(), |s, x| s + x.2[which][l][r]);
            let mean = |l| {
                std::array::from_fn(|r| sum(l, r).times(257.0 / (256.0 * RADIUS * RADIUS * count as f64)))
            };
            let mean: Vec<Roots> = (0..11).map(mean).collect();
            let times = |kappa: &[f64; 128]| -> Vec<[f64; 256]> {
                mean.iter().map(|u| back(&std::array::from_fn(|r| u[r].times(kappa[r] / scale)))).collect()
            };
            // A rounded second part gives kappa again, by its formula, with the mean size for the first part.
            let mut found = times(&start.map(|x| x.0));
            for _ in 0..4 {
                let whole: Vec<_> =
                    found[5..].iter().map(|p| roots(&p.map(|x| x.round().clamp(-4.0, 4.0)))).collect();
                let size = |r: usize| {
                    whole.iter().map(|x| x[r].norm2()).sum::<f64>() / v[1] + 1280.0 * 20.0 / 3.0 / v[0]
                };
                found = times(&std::array::from_fn(|r| scale * size(r).sqrt()));
            }
            let key = first_part(g, &image, &found[5..], 4.0).map(|mut s| {
                (0..5).for_each(|l| ring::add_assign(&mut s[l], &sides[l]));
                s
            });
            let error =
                |l: usize| (0..256).map(|i| found[l][i] - rest[l][i] as f64 / 2.0).collect::<Vec<_>>();
            let right = (5..11).flat_map(error).filter(|e| e.abs() < 0.5).count();
            let errors = [rms((0..5).flat_map(error)), rms((5..11).flat_map(error))];
            out.push((errors, right, key.is_some_and(|s| forges(&g.public.pk, &s))));
        }
        let signed: usize = pools[..used].iter().map(|x| x.1).sum();
        let ((errors, right, forged), control) = (out[0], out[1]);
        say!(
            "{count} releases ({signed} signatures) in {used} pools: error {:.2} on the first part and {:.2} on the \
             second, {right} of 1536 round rightly, a forgery: {forged}; control, the latent of another release: {} and {}",
            errors[0],
            errors[1],
            control.1,
            control.2
        );
        expect(!control.2 && (forged || used < 80));
    }
}

/// The stolen places, the places whose responses stay hidden, and what the stolen pieces give.
struct Theft {
    stolen: Vec<usize>,
    hidden: Vec<usize>,
    split: Split,
}

/// Six teams among 25. The places 0 to 5 hold the first member of each team, and the idle ones three more of team 0.
fn teams() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    let plan = keys::plan(&find(Kind::Teams, false, 25, 6).unwrap());
    let (signers, named) = keys::sets(&plan, 0);
    W.get_or_init(|| world(&plan, &signers, &named, &named[..5], "stolen"))
}

fn theft(stolen: &[usize]) -> Theft {
    let (w, lists) = (teams(), keys::lists(teams().keys[0].group().plan.row()));
    let (g, hidden): (_, Vec<_>) = (w.keys[0].group(), (0..6).filter(|p| !stolen.contains(p)).collect());
    let held = (0..6).filter(|p| stolen.contains(p)).map(|p| piece(&w.stores[w.keys[p].party()], lists[p]));
    Theft { stolen: stolen.to_vec(), hidden, split: Split::new(g, &held.collect::<Vec<_>>()) }
}

/// All set seeds that place p holds, from stolen keys, or zeros where they lack one.
fn seeds_of(stolen: &[usize], p: usize) -> pingo::seeds::Seeds {
    let keys = &teams().keys;
    let find = |u| {
        let held = |j: &usize| Some(keys[*j].seeds().seeds[keys[*j].seeds().sets.binary_search(&u).ok()?]);
        stolen.iter().find_map(held).unwrap_or([0; 32])
    };
    let all = pingo::seeds::sets(9, 4, p).into_iter().map(find).collect();
    pingo::seeds::Seeds::new(keys[0].order(), 4, p, all).unwrap()
}

/// An honest pool, and for each theft and each hidden place the sums of least squares on the six second parts.
fn recorded(pool: u64, thefts: &[Theft]) -> (usize, Vec<Vec<Vec<Slope>>>) {
    let (keys, layout, v) = (&teams().keys, Layout { blocks: 40, attempts: 4 }, teams().v);
    let (c, mut pools, log) = first(keys, layout, pool, 0);
    let (g, [pid, _, tr], scale) = (keys[0].group(), c.names(), 2f64.powi(22) / 2f64.ln());
    let opened = |t: &Theft, p: usize| {
        let (seeds, sent) =
            (seeds_of(&t.stolen, p), glaze_helped::names::read_roots(g, layout, p, &log.roots[p]));
        let mask =
            seeds.known("pingo/kappa", &names::input(pid, &[0, keys[p].party()]), &names::KAPPA_SIZES, 0);
        let half: Vec<_> =
            (0..128).map(|i| (sent.as_ref().unwrap().kappa[0][i] - mask.ints[i]) as f64).collect();
        let at = |i: usize| {
            if i < 128 {
                half[i]
            } else if i > 128 {
                -half[256 - i]
            } else {
                0.0
            }
        };
        (seeds, roots(&std::array::from_fn(at)))
    };
    let read: Vec<Vec<_>> = thefts.iter().map(|t| t.hidden.iter().map(|&p| opened(t, p)).collect()).collect();
    let mut out: Vec<Vec<_>> = read.iter().map(|x| vec![vec![Slope::default(); 6]; x.len()]).collect();
    let mut count = 0;
    for b in 0..layout.blocks {
        let bytes = (pool << 32) + b as u64;
        let commits: Vec<_> =
            (0..6).map(|p| pools[p].commit(&number(b), &S.get("commit", p, bytes)).unwrap()).collect();
        let (mut s, each) = c.reveal(c.committed(b, &commits).unwrap(), v, b"", ONE).unwrap();
        let mut sent = vec![Vec::new(); 25];
        for (p, key) in keys.iter().enumerate() {
            let ok = approval(g, key.set(), key.party(), b"", ONE);
            sent[key.party()] = if p < 5 {
                pools[p].approve(&each[p], &ok).unwrap()
            } else {
                pools[p].help(&each[p]).unwrap()
            };
        }
        let request = c.revealed(&mut s, &sent).unwrap();
        let scores: Vec<_> =
            (0..6).map(|p| pools[p].score(&request, &S.get("score", p, bytes)).unwrap()).collect();
        let Some((k, call)) = c.scored(&mut s, &scores).unwrap() else { continue };
        let proofs: Vec<_> = (0..6).map(|p| pools[p].prove(&call).unwrap()).collect();
        let each = c.proved(&mut s, &proofs).unwrap();
        let replies: Vec<_> = (0..9).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
        let (vw, ct, challenge) = (*s.view(), *s.content(), names::challenge(&each[0][4..4 + HASH]).0);
        count += 1;
        for (t, (read, out)) in thefts.iter().zip(read.iter().zip(&mut out)) {
            let (mut z, mut w) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
            for &p in &t.hidden {
                let (i, sent) = (keys[p].party(), wire::unpack(&replies[p][160..], 23, 1280).unwrap());
                (0..5).for_each(|l| ring::add_assign(&mut z[l], &sent.as_chunks().0[l]));
                for o in (0..6).filter(|o| t.stolen.contains(o)) {
                    let pair = set(&[i, keys[o].party()]);
                    names::shift(
                        &mut stream::one("pingo/mask", &keys[o].links()[i], pair, &vw),
                        o < p,
                        &mut z,
                    );
                }
                if p < 5 {
                    let xi =
                        replies.iter().fold(Fe::ZERO, |x, r| x + Reader::new(&r[32 * p..]).field().unwrap());
                    names::shift(&mut names::lock(&vw, i, &xi), false, &mut z);
                }
                let own = centres(&names::input(pid, &[b, i]), &request[2 + SD * p..][..SD], &commits[p], k);
                (0..6).for_each(|j| ring::add_assign(&mut w[j], &own[j]));
            }
            let y: Vec<_> =
                t.split.second(g, z, &w, &challenge).iter().map(|p| roots_of(&p.map(ring::centre))).collect();
            for ((&p, (seeds, kappa)), out) in t.hidden.iter().zip(read).zip(out) {
                let (i, from, extra) = (keys[p].party(), 32 + 64 * tree::depth(4), g.d.extra);
                let masked = &proofs[p][from..from + wire::masked_len(&SIZES, extra)];
                let masked = wire::unpack_masked(masked, &SIZES, extra).unwrap();
                let early = seeds.known("pingo/early", &names::input(pid, &[b, i]), &SIZES[..LEAF], 0);
                let late = seeds.known("pingo/late", &names::input(&ct, &[k, i]), &SIZES[LEAF..], FOLD);
                let radius = masked[at::RADIUS] - late.ints[at::RADIUS - LEAF] + centre(at::RADIUS);
                let by = radius as f64 / (4096.0 * RADIUS);
                let a: Vec<_> = (0..DIM).map(|x| (masked[x] - early.ints[x]) as f64 * by).collect();
                let latent = roots(turned(tr, b, k, i, &a)[..256].try_into().unwrap());
                let h = std::array::from_fn(|r| latent[r].times(scale / kappa[r].0));
                (0..6).for_each(|j| out[j].add(&h, &y[j]));
            }
        }
    }
    (count, out)
}

/// All run honestly, and the coordinator records. Later f + 1 stores of the signer set are read, or f in the control.
#[test]
#[ignore = "about five minutes on four cores"]
fn stolen_stores_read_the_key_from_recorded_releases() {
    let cases = [
        (&[0, 1, 2, 3, 4][..], "five stores of active signers"),
        (&[0, 1, 6, 7, 8], "two stores of active signers and three of idle ones"),
        (&[0, 1, 2, 3], "control, four stores of active signers"),
    ];
    let (thefts, g) = (cases.map(|x| theft(x.0)), teams().keys[0].group());
    let pools: Vec<_> = (1..=24).into_par_iter().map(|pool| recorded(pool, &thefts)).collect();
    let mut enough = 0.0;
    for (x, t) in thefts.iter().enumerate() {
        let rest = |p: usize| &teams().keys[p].turns()[0].as_ref().unwrap().shape.rest;
        let truth = |y: usize| t.hidden.iter().map(|&p| rest(p)[5 + y / 256][y % 256] as f64 / 1024.0).sum();
        let truth: Vec<f64> = (0..1536).map(truth).collect();
        for used in [6, 10, 12, 14, 16, 24] {
            let count: usize = pools[..used].iter().map(|y| y.0).sum();
            let sums: Vec<_> = pools[..used].iter().map(|y| &y.1[x]).collect();
            let (error, slope, forged) = t.split.judge(g, &sums, &truth);
            let (what, rule) = (cases[x].1, error * (count as f64).sqrt());
            say!(
                "{what}, {count} releases: slope {slope:.2} and error {error:.2} on the second part, {rule:.1} over \
                 the root of the count, a forgery: {forged}"
            );
            expect([forged || used < 16, !forged && rule < 15.0, !forged && error > 1.4][x]);
            if forged && enough == 0.0 {
                enough = error;
            }
            if (x, used) == (1, 24) {
                say!(
                    "by this rule, with no floor, an error of {enough:.2} takes {:.0} releases",
                    (rule / enough).powi(2)
                );
            }
        }
    }
}
