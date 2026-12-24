//! Copies and repeats in signing, on the plain form of Pingo: a dealt key, the real engine, and 5 of 5 with three active
//! signers unless a play names another row or a dealer of coins. A copy is a new process on the old bytes and the
//! recorded requests. The coordinator is corrupt. It reads messages and the keys of the corrupt signers, and only a
//! judge reads other keys.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
use attacks_pingo::fit::{back, cosine, least_squares, rms, roots, roots_of};
use attacks_pingo::plain::{Tape, approval, made_up, read_proof, score, whole};
use attacks_pingo::{expect, forges, from_signatures, inverse, minus, say};
use common::{Source, keys};
use glaze::draw::Draw;
use harness::seed::Seeds;
use mldsa::{Poly, ring};
use num_bigint::{BigInt, Sign};
use pingo::coordinator::{Coordinator, Session};
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::hash::{self, Digest, number};
use pingo::key::Key;
use pingo::latent::{self, Fixed};
use pingo::names::{self, CELL_BYTES, HASH, SD};
use pingo::params::{self, DIM, at};
use pingo::session::Pool;
use pingo::wire::{self, Reader};
use rayon::prelude::*;
use std::ops::Range;
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("plain copies");
const ONE: &[u8] = b"one";
const TWO: &[u8] = b"two";

/// The keys of the first T parties, and for the judge the true s1.
fn dealt(t: usize, n: usize, active: usize) -> (Vec<Arc<Key>>, [Poly; 5]) {
    let (row, set) = (params::row(t, n, active).unwrap(), Vec::from_iter(0..t));
    let try_seed = |s| keys::deal(&row, &set, &S.get("deal", 0, s)).ok().map(|k| (s, k.1));
    let (s, held) = (0..8).find_map(try_seed).unwrap();
    let total = keys::pieces(&row, &[], &S.get("deal", 0, s)).unwrap().total;
    (held, std::array::from_fn(|l| std::array::from_fn(|i| ring::reduce_signed(total[256 * l + i] >> 10))))
}

/// The private draws of a step, for a judge or for the holder of the key.
fn draws(key: &Key, pid: &Digest, b: usize, step: u8, fresh: &[u8; 32]) -> Draw {
    let (own, party) = (&key.pairs[key.place()], key.set()[key.place()]);
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], fresh])
}

/// The true directions of a block, from the bytes of Roots.
fn directions(key: &Key, pid: &Digest, b: usize, count: usize, roots: &[u8; 32]) -> Vec<Fixed> {
    let mut r = draws(key, pid, b, 4, &draws(key, pid, b, 3, roots).key());
    (0..count).map(|_| (latent::fix(&mut r), r.key()).0).collect()
}

/// One honest block up to the request of Score: the replies to Commit, the requests and replies of Reveal.
struct Opened {
    s: Session,
    commits: Vec<Vec<u8>>,
    each: Vec<Vec<u8>>,
    reveals: Vec<Vec<u8>>,
    request: Vec<u8>,
}

fn opened(
    c: &Coordinator,
    keys: &[Arc<Key>],
    pools: &mut [Pool],
    b: usize,
    bytes: u64,
    message: &[u8],
) -> Opened {
    let commit = |p, x: &mut Pool| x.commit(&c.commit(b), &S.get("commit", p, bytes + b as u64)).unwrap();
    let commits = at_places(pools, &c.actives(b), commit);
    let (mut s, each) = c.reveal(c.committed(b, &commits).unwrap(), b"", message).unwrap();
    let reveal = |p: usize| pools[p].reveal_for(&each[p], &approval(&keys[p], message)).unwrap();
    let reveals: Vec<_> = (0..keys.len()).map(reveal).collect();
    let request = c.revealed(&mut s, &reveals).unwrap();
    Opened { s, commits, each, reveals, request }
}

/// One step at the listed places, side by side.
fn at_places(
    pools: &mut [Pool],
    places: &[usize],
    step: impl Fn(usize, &mut Pool) -> Vec<u8> + Sync,
) -> Vec<Vec<u8>> {
    let each = |(p, x)| places.contains(&p).then(|| step(p, x));
    let mut out: Vec<_> = pools.par_iter_mut().enumerate().map(each).collect();
    places.iter().map(|&p| out[p].take().unwrap()).collect()
}

/// A copy of the signer at place p of pool 0, made after Commit on block b.
fn copy(tape: &Tape, key: &Arc<Key>, b: usize) -> Pool {
    let p = key.place();
    let mut x = tape.ready(key, &S.get("name", p, 0), &S.get("roots", p, 0)).unwrap();
    x.commit(&number(b), &S.get("commit", p, b as u64)).unwrap();
    x
}

/// The difference of the masked directions of two proofs.
fn apart(key: &Key, layout: Layout, one: &[u8], two: &[u8]) -> Vec<i128> {
    let (x, y) = (read_proof(key, layout, one).0, read_proof(key, layout, two).0);
    (0..DIM).map(|i| x[i] - y[i]).collect()
}

fn differ(x: &Fixed, y: &Fixed) -> Vec<i128> {
    (0..DIM).map(|i| (x.a[i] - y.a[i]) as i128).collect()
}

/// What each signer in hit does in each block of a replay, beside corrupt signers at the places below them. They repeat
/// their bytes of Name and take new ones at Roots, Commit and Score. The other signers do not run: the coordinator makes
/// up their commitments and seeds, and sends their recorded gates.
fn repeat_at_name(t: usize, n: usize, active: usize, hit: Range<usize>) -> Vec<String> {
    let (keys, layout, f) = (dealt(t, n, active).0, Layout { blocks: t, attempts: 2 }, t / 2);
    let (c, mut pools, tape) = whole(&keys, layout, S, [0, 0]);
    let pid = *c.names()[0];
    // Score, and Prove on attempt 0 with scores that the coordinator makes up.
    let show =
        |c: &Coordinator, s: &mut Session, x: &mut Pool, (b, p): (usize, usize), request: &[u8], bytes| {
            let slot = c.actives(b).iter().position(|&a| a == p).unwrap();
            let own = x.score(request, &S.get("score", p, bytes)).ok()?;
            Some((score(&own, 0), x.prove(&made_up(c, s, b, slot, &own, 0).unwrap()).unwrap()))
        };
    let first = |b| {
        let mut o = opened(&c, &keys, &mut pools, b, 0, ONE);
        let mut shown = vec![None; t];
        for p in hit.clone().filter(|p| c.actives(b).contains(p)) {
            shown[p] = show(&c, &mut o.s, &mut pools[p], (b, p), &o.request, b as u64);
        }
        (o.reveals, shown)
    };
    let old: Vec<_> = (0..t).map(first).collect();
    let again = |p: usize| tape.rooted(&keys[p], &S.get("name", p, 0), &S.get("roots", p, 1)).unwrap();
    let mut side: Vec<_> = (0..t).map(|p| (p < hit.end).then(|| again(p))).collect();
    let mut c = Coordinator::new(keys[0].group().clone(), keys[0].set(), layout).unwrap().0;
    c.named(&tape.names).unwrap();
    tape.sent.iter().for_each(|m| drop(c.coins(m).unwrap()));
    let roots: Vec<_> = (0..t).map(|p| side[p].as_ref().map_or(&tape.roots[p], |x| &x.1).clone()).collect();
    let lists = c.rooted(&roots).unwrap();
    let point = |p: usize| side[p].as_mut().map_or(vec![0; 32], |x| x.0.toss(&lists[p]).unwrap());
    let toss = c.tossed(&(0..t).map(point).collect::<Vec<_>>()).unwrap();
    side.iter_mut().flatten().for_each(|x| x.0.ready(&toss).unwrap());
    let mut out = vec![Vec::new(); t];
    for b in 0..t {
        let actives = c.actives(b);
        let made = |p: usize| S.get::<SD>("made up", p, b as u64);
        let commit = |&p: &usize| match &mut side[p] {
            Some(x) => x.0.commit(&c.commit(b), &S.get("commit", p, 100 + b as u64)).unwrap(),
            None => {
                let cm = names::commit(&names::input(&pid, &[b, p]), &made(p), layout.attempts).0;
                [&cm[..], &vec![0; layout.attempts * CELL_BYTES]].concat()
            }
        };
        let commits: Vec<_> = actives.iter().map(commit).collect();
        let (mut s, each) = c.reveal(c.committed(b, &commits).unwrap(), b"", ONE).unwrap();
        let reveal = |p: usize| match &mut side[p] {
            Some(x) => x.0.reveal_for(&each[p], &approval(&keys[p], ONE)).unwrap(),
            None => old[b].0[p].clone(),
        };
        let mut reveals: Vec<_> = (0..t).map(reveal).collect();
        // The seeds that the coordinator made up, and those of the corrupt signers, go under covers that come off again.
        // So only the seed of a signer that repeats can be missing.
        for (a, &p) in actives.iter().enumerate().filter(|x| !hit.contains(x.1)) {
            let mut sd = made(p);
            if p < hit.start {
                draws(&keys[p], &pid, b, 5, &S.get("commit", p, 100 + b as u64)).fill(&mut sd);
            }
            for j in (0..t).filter(|j| a <= f && !actives.contains(j)) {
                names::cover(s.content(), j, p, &reveals[j][32 * a..32 * a + 32], &mut sd);
            }
            reveals[p] = sd.to_vec();
        }
        let request = c.revealed(&mut s, &reveals).unwrap();
        for p in hit.clone() {
            let Some((sent, shown)) = &old[b].1[p] else {
                out[p].push("idle");
                continue;
            };
            let again = show(&c, &mut s, &mut side[p].as_mut().unwrap().0, (b, p), &request, 100 + b as u64);
            // The judge: the proofs differ by the two directions, and the scores by far less than a new mask would give.
            let truth = |r| directions(&keys[p], &pid, b, 1, &S.get("roots", p, r)).remove(0);
            let same = |(own, proof): (u16, Vec<u8>)| {
                let near = own.wrapping_sub(*sent).wrapping_add(200) & 8191 < 400;
                near && apart(&keys[p], layout, shown, &proof) == differ(&truth(0), &truth(1))
            };
            out[p].push(again.map_or("stops", |x| if same(x) { "shows" } else { "hides" }));
        }
    }
    hit.map(|p| out[p].join(" ")).collect()
}

/// In each block a signer stops at Score, or it scores and proves under the old masks, which shows two differences.
#[test]
fn a_repeat_at_name_stops_where_a_keeper_meets_a_good_idle_signer() {
    let play = |(t, n, active), want: &str| {
        let got = repeat_at_name(t, n, active, t / 2..t / 2 + 1).concat();
        say!(
            "Name repeats at place {} beside f cheaters, {t} of {n} with {active} active, by block: {got}",
            t / 2
        );
        expect(got == want);
    };
    play((5, 5, 3), "stops stops shows idle idle");
    play((5, 7, 5), "shows shows shows shows shows");
    play((9, 13, 7), "stops stops shows shows shows idle idle shows shows");
    let all = repeat_at_name(5, 5, 3, 0..5).join(" ").matches("shows").count();
    say!("Name repeats at all five, nobody corrupt: {all} of 15 active signers show");
    expect(all == 15);
    let (keys, layout) = (dealt(5, 5, 3).0, Layout { blocks: 5, attempts: 2 });
    let tape = whole(&keys, layout, S, [0, 0]).2;
    let refused = tape.rooted(&keys[2], &S.get("name", 2, 1), &S.get("roots", 2, 1)).is_none();
    say!("control, new bytes at Name: the replay is refused: {refused}");
    expect(refused);
}

/// Copies of place 2 from before Toss are shown lists in which a corrupt signer has changed a root.
#[test]
fn a_copy_at_toss_opens_the_toss_of_any_list() {
    let (keys, layout) = (dealt(5, 5, 3).0, Layout { blocks: 5, attempts: 2 });
    let (mut c, _, tape) = whole(&keys, layout, S, [0, 0]);
    let (mut opened, mut stale, mut seen) = (0, 0, std::collections::BTreeSet::new());
    for j in 1..=20u8 {
        let mut roots = tape.roots.clone();
        *roots[0].last_mut().unwrap() ^= j;
        let lists = c.rooted(&roots).unwrap();
        let lst = *c.names()[1];
        let cheat = |p: usize| keys[p].seeds.common("pingo/toss", &lst).encode().to_vec();
        let mut copy = tape.rooted(&keys[2], &S.get("name", 2, 0), &S.get("roots", 2, 0)).unwrap().0;
        let point = copy.toss(&lists[2]).unwrap();
        // The judge: the polynomial passes through the points of both good signers on this list.
        let mut true_toss = |third: &[u8]| {
            let toss = c.tossed(&[cheat(0), cheat(1), third.to_vec(), vec![0; 32], vec![0; 32]]).unwrap();
            let part = |l: usize| Reader::new(&toss[32 * l..]).field().unwrap();
            let at = |x: Fe| part(0) + x * (part(1) + x * part(2));
            seen.insert(toss[..32].to_vec());
            (3..5).all(|p| at(Fe::small(p as u64 + 1)) == keys[p].seeds.common("pingo/toss", &lst))
        };
        opened += usize::from(true_toss(&point));
        stale += usize::from(true_toss(&tape.points[2]));
    }
    let mut once = tape.rooted(&keys[2], &S.get("name", 2, 0), &S.get("roots", 2, 0)).unwrap().0;
    let again = once.toss(&tape.lists[2]).is_ok() && once.toss(&tape.lists[2]).is_err();
    say!("Toss, a copy for each of 20 lists that no good signer has seen: {opened} true tosses");
    say!(
        "control, the recorded point in place of a copy: {stale} true tosses; a second Toss is refused: {again}"
    );
    expect(opened == 20 && stale == 0 && again && seen.len() == 40);
}

/// Copies of place 1 from after Commit bind contents that the coordinator makes up, and are handed the seed that has
/// shown on the true content. No signer is corrupt, no other one runs again, and place 1 approves one message.
#[test]
fn scores_on_other_contents_give_kappa_times_the_latent() {
    let (keys, layout) = (dealt(5, 5, 3).0, Layout { blocks: 5, attempts: 2 });
    let (c, mut pools, tape) = whole(&keys, layout, S, [0, 0]);
    let (pid, tr, g) = (*c.names()[0], *c.names()[2], keys[0].group());
    let first = opened(&c, &keys, &mut pools, 0, 0, ONE);
    let shown: [u8; SD] = first.request[2 + SD..2 + 2 * SD].try_into().unwrap();
    let mu = mldsa::hash::mu(&g.public.tr, b"", ONE).unwrap();
    let resume = |j: u64, handed: bool| {
        let mut x = copy(&tape, &keys[1], 0);
        let mut sds: Vec<[u8; SD]> = (0..3).map(|p| S.get("made up", p, j)).collect();
        let cm = |p: usize| names::commit(&names::input(&pid, &[0, p]), &sds[p], layout.attempts).0;
        let cms = [&cm(0)[..], &first.commits[1][..64], &cm(2)].concat();
        let padded = vec![0; layout.attempts * CELL_BYTES];
        let request = [&number(0)[..], &cms, &padded].concat();
        let covered = x.reveal_for(&request, &approval(&keys[1], ONE)).unwrap();
        sds[1] = if handed { shown } else { covered[..].try_into().unwrap() };
        let o = x.score(&[&number(0)[..], &sds.concat()].concat(), &S.get("score", 1, j)).ok()?;
        let cells = names::open(&pid, 0, &[0, 1, 2], &cms, &padded, &sds).unwrap();
        Some((pingo::steer::steer(&g.steering, &mu, &cells[..6], 3)?.c, score(&o, 0)))
    };
    let seen: Vec<_> = (0..700).into_par_iter().filter_map(|j| resume(j, true)).collect();
    // The judge: a score is minus the product of c with kappa times the latent, over 2^14, plus terms free of it.
    let fixed = directions(&keys[1], &pid, 0, 1, &S.get("roots", 1, 0)).remove(0);
    let mut r = draws(&keys[1], &pid, 0, 5, &S.get("commit", 1, 0));
    r.fill(&mut [0; SD]);
    let latent = latent::draw(&mut r, &fixed, &latent::twist(&tr, 0, 0, 1)).g.clone();
    let latent = roots(&std::array::from_fn(|i| latent[i] as f64 / 2f64.powi(80 + 14)));
    let kappa = roots_of(&keys[1].turns[0].as_ref().unwrap().shape.kappa);
    let truth = back(&std::array::from_fn(|k| (kappa[k] * latent[k]).times(-1.0)));
    let rows: Vec<Vec<f64>> =
        seen.iter().map(|x| x.0.iter().map(|&v| v as f64).chain([1.0]).collect()).collect();
    let moved =
        |x: &([i64; 256], u16)| ((x.1.wrapping_sub(seen[0].1).wrapping_add(4096) & 8191) as f64) - 4096.0;
    let scores: Vec<f64> = seen.iter().map(moved).collect();
    let error = |rows: &[Vec<f64>], y: &[f64]| {
        let found = least_squares(rows, y).unwrap();
        (rms((0..256).map(|i| found[i] - truth[i])) / rms(truth), cosine(&found[..256], &truth))
    };
    for m in [270, 300, 400, 700] {
        let m = m.min(seen.len());
        let ((e, cos), other) = (error(&rows[..m], &scores[..m]), error(&rows[..m - 1], &scores[1..m]).1);
        say!(
            "{m} contents: error {:.1}%, cosine {cos:.3}; control, scores beside other challenges: {other:.2}",
            100.0 * e
        );
        expect((m < 300 || e < 0.075) && other.abs() < 0.25);
    }
    let others = [100, 200, 300, 390]
        .map(|a| format!("{:.1}%", 100.0 * error(&rows[a..a + 300], &scores[a..a + 300]).0));
    say!("four other runs of 300 contents: error {}", others.join(", "));
    let early = (1000..1010).filter_map(|j| resume(j, false)).count();
    let twice = pools[1].reveal_for(&first.each[1], &approval(&keys[1], ONE)).is_err();
    say!(
        "control, the seed still under its covers: {early} of 10 copies score; a second Reveal is refused: {twice}"
    );
    expect(early == 0 && twice);
}

/// The replies to Answer, from the request of Prove on.
fn answered(c: &Coordinator, pools: &mut [Pool], b: usize, s: &mut Session, call: &[u8]) -> Vec<Vec<u8>> {
    let proofs: Vec<_> = c.actives(b).iter().map(|&p| pools[p].prove(call).unwrap()).collect();
    let each = c.proved(s, &proofs).unwrap();
    (0..pools.len()).map(|p| pools[p].answer(&each[p]).unwrap()).collect()
}

fn scores(c: &Coordinator, pools: &mut [Pool], b: usize, request: &[u8], bytes: u64) -> Vec<Vec<u8>> {
    at_places(pools, &c.actives(b), |p, x| x.score(request, &S.get("score", p, bytes + b as u64)).unwrap())
}

/// Nobody is corrupt. All signers are copied after Commit and sign a second message. The reader holds two signatures.
#[test]
fn two_signatures_give_the_key_if_all_are_copied() {
    let ((keys, s1), layout) = (dealt(5, 5, 3), Layout { blocks: 40, attempts: 4 });
    let pk = &keys[0].group().public.pk;
    for (bytes, what) in [(0, "all copied after Commit"), (1000, "control, new bytes at Commit")] {
        let ((c, mut one, _), (_, mut two, _)) =
            (whole(&keys, layout, S, [0, 0]), whole(&keys, layout, S, [0, 0]));
        let (mut called, mut again, mut pairs, mut found, mut forged) = (0, 0, 0, 0, 0);
        for b in 0..layout.blocks {
            let mut x = opened(&c, &keys, &mut one, b, 0, ONE);
            let mut y = opened(&c, &keys, &mut two, b, bytes, TWO);
            let (ox, oy) =
                (scores(&c, &mut one, b, &x.request, 0), scores(&c, &mut two, b, &y.request, 1000));
            let Some((k, first)) = c.scored(&mut x.s, &ox).unwrap() else { continue };
            called += 1;
            let Some((_, second)) = c.scored_from(&mut y.s, &oy, k).unwrap().filter(|y| y.0 == k) else {
                continue;
            };
            again += 1;
            let (rx, ry) =
                (answered(&c, &mut one, b, &mut x.s, &first), answered(&c, &mut two, b, &mut y.s, &second));
            let (Some(sx), Some(sy)) = (c.answered(x.s, &rx).unwrap(), c.answered(y.s, &ry).unwrap()) else {
                continue;
            };
            harness::stock::assert_verifies(pk, b"", ONE, &sx);
            harness::stock::assert_verifies(pk, b"", TWO, &sy);
            pairs += 1;
            let got = from_signatures(&sx, &sy);
            found += usize::from(got == Some(s1));
            forged += usize::from(got.is_some_and(|s| forges(pk, &s)));
        }
        say!(
            "{what}: {called} called, {again} pass again, {pairs} pairs of signatures, {found} give s1, {forged} forge"
        );
        expect(pairs > 15 && found == forged && found == if bytes == 0 { pairs } else { 0 });
    }
}

/// The sum of the responses of the listed signers, as sent or with the locks taken off by the sums toward the keepers.
fn summed(
    c: &Coordinator,
    b: usize,
    s: &Session,
    replies: &[Vec<u8>],
    listed: &[usize],
    unlock: bool,
) -> [Poly; 5] {
    let mut z = [[0; 256]; 5];
    for &p in listed {
        let values = wire::unpack(&replies[p][96..], 23, 1280).unwrap();
        (0..1280).for_each(|x| z[x / 256][x % 256] = ring::add(z[x / 256][x % 256], values[x]));
    }
    for (m, keeper) in c.actives(b).into_iter().enumerate().filter(|x| unlock && listed.contains(&x.1)) {
        let xi = replies.iter().fold(Fe::ZERO, |sum, r| sum + Reader::new(&r[32 * m..]).field().unwrap());
        names::shift(&mut names::lock(s.view(), keeper, &xi), false, &mut z);
    }
    z
}

/// One message is approved. The coordinator moves the padded sum for the copies, and reads responses, not signatures.
/// In the controls one signer of each block runs once, and its recorded messages are sent again.
#[test]
fn one_message_serves_a_coordinator_that_moves_the_sum() {
    let ((keys, s1), layout) = (dealt(5, 5, 3), Layout { blocks: 20, attempts: 4 });
    let g = keys[0].group();
    let cases = [
        (None, "all copied after Commit"),
        (Some(4), "one good idle signer"),
        (Some(1), "one good active signer"),
    ];
    for (good, what) in cases {
        let ((c, mut one, _), (_, mut two, _)) =
            (whole(&keys, layout, S, [0, 0]), whole(&keys, layout, S, [0, 0]));
        let (mut pairs, mut found, mut forged) = (0, 0, 0);
        for b in 0..layout.blocks {
            let (actives, copied) = (c.actives(b), |p: usize| good.is_none_or(|g| p != (b + g) % 5));
            let mut x = opened(&c, &keys, &mut one, b, 0, ONE);
            let ox = scores(&c, &mut one, b, &x.request, 0);
            let Some((k, first)) = c.scored(&mut x.s, &ox).unwrap() else { continue };
            let px: Vec<_> = actives.iter().map(|&p| one[p].prove(&first).unwrap()).collect();
            let each = c.proved(&mut x.s, &px).unwrap();
            let rx: Vec<_> = (0..5).map(|p| one[p].answer(&each[p]).unwrap()).collect();
            let cx = names::challenge(&each[0][4..4 + HASH]).0;
            let mut moved = x.commits.clone();
            moved[0][64 + k * CELL_BYTES + 1] ^= 1;
            let (mut s, each) = c.reveal(c.committed(b, &moved).unwrap(), b"", ONE).unwrap();
            for p in (0..5).filter(|&p| copied(p)) {
                if actives.contains(&p) {
                    two[p].commit(&c.commit(b), &S.get("commit", p, b as u64)).unwrap();
                }
                two[p].reveal_for(&each[p], &approval(&keys[p], ONE)).unwrap();
            }
            // All seeds have shown, so the coordinator needs no gate. It covers them for its own bookkeeping.
            let mut listed = x.reveals.clone();
            for (a, &p) in actives.iter().enumerate() {
                let mut sd: [u8; SD] = x.request[2 + SD * a..2 + SD * (a + 1)].try_into().unwrap();
                for j in (0..5).filter(|j| !actives.contains(j)) {
                    names::cover(s.content(), j, p, &x.reveals[j][32 * a..32 * a + 32], &mut sd);
                }
                listed[p] = sd.to_vec();
            }
            let request = c.revealed(&mut s, &listed).unwrap();
            let mut step = |p: usize, old: &[u8], call: &dyn Fn(&mut Pool) -> Vec<u8>| {
                if copied(p) { call(&mut two[p]) } else { old.to_vec() }
            };
            let bytes = |p| S.get("score", p, 1000 + b as u64);
            let slots = || actives.iter().copied().enumerate();
            let oy: Vec<_> =
                slots().map(|(a, p)| step(p, &ox[a], &|x| x.score(&request, &bytes(p)).unwrap())).collect();
            let Some((_, second)) = c.scored_from(&mut s, &oy, k).unwrap().filter(|y| y.0 == k) else {
                continue;
            };
            let py: Vec<_> = slots().map(|(a, p)| step(p, &px[a], &|x| x.prove(&second).unwrap())).collect();
            let each = c.proved(&mut s, &py).unwrap();
            let ry: Vec<_> = (0..5).map(|p| step(p, &rx[p], &|x| x.answer(&each[p]).unwrap())).collect();
            let over = inverse(&minus(&cx, &names::challenge(&each[0][4..4 + HASH]).0)).unwrap();
            let twice: Vec<_> = actives.iter().copied().filter(|&p| copied(p)).collect();
            let read = |unlock| -> [Poly; 5] {
                let (y, z) =
                    (summed(&c, b, &x.s, &rx, &twice, unlock), summed(&c, b, &s, &ry, &twice, unlock));
                std::array::from_fn(|l| ring::multiply(&minus(&y[l], &z[l]), &over))
            };
            // The judge: the sum of the shares of the active signers that answered twice.
            let mut shares = [[0; 256]; 5];
            for turn in twice.iter().map(|&p| keys[p].turns[b % 5].as_ref().unwrap()) {
                (0..5).for_each(|l| ring::add_assign(&mut shares[l], &turn.share[l]));
            }
            let got = [read(true), read(false)];
            let key = got.map(|x| std::array::from_fn(|l| minus(&x[l], &g.fraction[l])));
            pairs += 1;
            found += usize::from(got.contains(&shares));
            forged += usize::from(key.iter().any(|x| *x == s1 && forges(&g.public.pk, x)));
        }
        say!(
            "one message, {what}: {pairs} pairs of responses, {found} give the sum of their shares, {forged} forge"
        );
        expect(pairs > 8 && found == forged && found == if good.is_some() { 0 } else { pairs });
    }
}

/// How many attempts pass, how many of them pass again on a second message after a copy of all signers from Commit, and
/// how many pass in another pool. A dealer draws coins by the law of the engine.
fn passes(t: usize, n: usize, active: usize, blocks: usize, coins: Source) {
    let (keys, layout) = (dealt(t, n, active).0, Layout { blocks, attempts: 32 });
    let passing = |(pool, message, bytes): (u64, &[u8], u64)| {
        let meter = &mut harness::Meter::new(n);
        let run = common::pool(meter, &keys, layout, coins, S, pool, &|_, _| {}).unwrap();
        let (c, mut pools) = (run.coordinator, run.pools.into_iter().flatten().collect::<Vec<_>>());
        let mut out = vec![false; layout.count()];
        for b in 0..blocks {
            let mut o = opened(&c, &keys, &mut pools, b, 1000 * pool, message);
            let (sent, mut from) = (scores(&c, &mut pools, b, &o.request, bytes), 0);
            while let Some((k, _)) = c.scored_from(&mut o.s, &sent, from).unwrap() {
                (out[32 * b + k], from) = (true, k + 1);
            }
        }
        out
    };
    let runs: Vec<_> = [(0, ONE, 0), (0, TWO, 1000), (1, TWO, 1000)].into_iter().map(passing).collect();
    let both = |x: usize| runs[0].iter().zip(&runs[x]).filter(|(a, b)| **a && **b).count();
    let (first, again, other) = (both(0), both(1), both(2));
    say!(
        "{t} of {n}, {active} active: {first} of {} attempts pass, {again} of them pass again ({:.2}); control, in \
         another pool: {other}",
        layout.count(),
        again as f64 / first as f64
    );
    expect(20 * again > 17 * first && 2 * other < first);
}

#[test]
fn a_second_pass_is_likely() {
    passes(5, 5, 3, 20, Source::Engine);
}

#[test]
#[ignore = "about six minutes on four cores"]
fn a_second_pass_is_likely_on_more_attempts_and_rows() {
    passes(5, 5, 3, 100, Source::Engine);
    passes(7, 10, 4, 28, Source::Engine);
    passes(9, 13, 9, 28, Source::Dealer);
    passes(13, 19, 13, 20, Source::Dealer);
}

fn big(x: Fe) -> BigInt {
    BigInt::from_bytes_le(Sign::Plus, &x.encode())
}

/// The nearest integer to a / b.
fn nearest(a: &BigInt, b: &BigInt) -> BigInt {
    let (a, b) = if b.sign() == Sign::Minus { (-a, -b) } else { (a.clone(), b.clone()) };
    let (top, below): (BigInt, BigInt) = (2 * a + &b, 2 * b);
    let q = &top / &below;
    if (top % below).sign() == Sign::Minus { q - 1 } else { q }
}

/// The short n and psi with alpha n + beta psi = d modulo P, where psi is about 2^28 times longer, by the closest
/// vector in a reduced lattice of two dimensions.
fn two_short(alpha: Fe, beta: Fe, d: Fe) -> (BigInt, BigInt) {
    let (w, over) = (BigInt::from(1 << 28), beta.inverse());
    let p: BigInt = (BigInt::from(1) << 255) - 19;
    let dot = |x: &[BigInt; 2], y: &[BigInt; 2]| &x[0] * &y[0] + &x[1] * &y[1];
    let (mut u, mut v, target) = ([0.into(), p], [w.clone(), big(-(alpha * over))], big(d * over));
    loop {
        if dot(&u, &u) < dot(&v, &v) {
            std::mem::swap(&mut u, &mut v);
        }
        let q = nearest(&dot(&u, &v), &dot(&v, &v));
        if q.sign() == Sign::NoSign {
            break;
        }
        u = [&u[0] - &q * &v[0], &u[1] - &q * &v[1]];
    }
    let det = &u[0] * &v[1] - &u[1] * &v[0];
    let (a, b) = (nearest(&(&target * &v[0]), &det), nearest(&-(&target * &u[0]), &det));
    ((&a * &u[0] + &b * &v[0]) / w, target + a * &u[1] + b * &v[1])
}

/// The gaps eta for which Rest on eta and on eta - d differs as the last three entries of two proofs do.
fn gaps(theta: i128, x: &[i128], y: &[i128]) -> Vec<i128> {
    let rest = |e: i128| pingo::squares::rest((theta - e) as u128, (theta + e) as u128);
    let (d, last) = (x[at::GAP] - y[at::GAP], at::SQUARES + 16);
    let moved = |e: i128| [0, 1, 2].map(|j| rest(e)[j] - rest(e - d)[j]);
    let want = [0, 1, 2].map(|j| x[last + j] - y[last + j]);
    let (start, end) = (-theta + d.max(0), theta + d.min(0));
    if start >= end {
        return Vec::new();
    }
    let (mut low, mut high, rising) = (start, end, moved(end)[0] > moved(start)[0]);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if (moved(mid)[0] < want[0]) == rising { low = mid } else { high = mid }
    }
    ((low - 40).max(start)..(low + 40).min(end)).filter(|&e| moved(e) == want).collect()
}

/// What a reader takes from a proof, and what the judge knows of it.
struct Shown {
    masked: Vec<i128>,
    first: Fe,
    weights: [Fe; 2],
    proof: Vec<u8>,
    norm: i128,
    product: i128,
    gap: i128,
}

/// Place 1 is copied after Reveal. The coordinator alone resumes it with new bytes until it has both roundings of a
/// score, and calls each with scores that it makes up. All other signers run once. The control for two proofs of one
/// attempt is a variant in which the late masks read the score.
#[test]
fn second_scores_and_proofs_show_products_and_directions() {
    let (keys, layout) = (dealt(5, 5, 3).0, Layout { blocks: 5, attempts: 8 });
    let (c, mut pools, tape) = whole(&keys, layout, S, [0, 0]);
    let (pid, tr, key) = (*c.names()[0], *c.names()[2], &keys[1]);
    let (d, mut all, mut runs) = (&key.group().d, Vec::new(), Vec::new());
    for b in [0, 1, 4] {
        let mut o = opened(&c, &keys, &mut pools, b, 0, ONE);
        let slot = c.actives(b).iter().position(|&p| p == 1).unwrap();
        let fixed = directions(key, &pid, b, layout.attempts, &S.get("roots", 1, 0));
        let resumed = |j: u64| {
            let mut x = copy(&tape, key, b);
            x.reveal_for(&o.each[1], &approval(key, ONE)).unwrap();
            let sent = x.score(&o.request, &S.get("score", 1, j)).unwrap();
            (x, sent)
        };
        let replies: Vec<_> = (0..40).into_par_iter().map(|j| resumed(j).1).collect();
        let other = |k| (1..40).find(|&j| score(&replies[j], k) != score(&replies[0], k));
        let wanted = (0..layout.attempts).map(|k| (k, [Some(0), other(k)])).collect::<Vec<_>>();
        let copies: Vec<Vec<_>> =
            wanted.par_iter().map(|w| w.1.iter().flatten().map(|&j| resumed(j as u64)).collect()).collect();
        for ((k, which), both) in wanted.into_iter().zip(copies) {
            runs.extend(which[1].map(|j| j + 1));
            let prove = |(mut x, sent): (Pool, Vec<u8>)| {
                let proof = x.prove(&made_up(&c, &mut o.s, b, slot, &sent, k).unwrap()).unwrap();
                let hash = c.proved(&mut o.s, &vec![proof.clone(); 3]).unwrap()[0][4..4 + HASH].to_vec();
                let (masked, folding) = read_proof(key, layout, &proof);
                let name = names::statement(&names::input(&pid, &[b, 1]), o.s.content(), k, &hash);
                let bytes: Vec<u8> = masked.iter().flat_map(|v| v.to_le_bytes()).collect();
                let mut h = hash::xof("pingo/fold", &[&[0], &name, &sent[2 * k..2 * k + 2], &bytes]);
                h.squeeze(&mut [0; 64]);
                let w: Vec<Fe> = (0..6).map(|_| hash::field(&mut h)).collect();
                // The judge's values: the norm and the product (R7) on the coordinates 0 to 255, and the gap.
                let kappa = &key.turns[b].as_ref().unwrap().shape.kappa;
                let mut kc = glaze::ring::mul_sparse(&names::challenge(&hash).1, kappa).to_vec();
                kc.push((d.b * d.b - kc.iter().map(|v| v * v).sum::<i64>()).isqrt());
                let (a, turn) = (&fixed[k].a, latent::twist(&tr, b, k, 1).matrix());
                let row = |r: usize| (0..256).map(|t| turn[r * DIM + t] as i128 * a[t] as i128).sum::<i128>();
                let input = names::input(o.s.content(), &[k, 1]);
                let late =
                    key.seeds.known("pingo/late", &input, &params::SIZES[params::LEAF..], params::FOLD);
                Shown {
                    gap: masked[at::GAP] - late.ints[at::GAP - params::LEAF],
                    product: (0..DIM).map(|r| kc[r] as i128 * row(r)).sum(),
                    norm: a[..256].iter().map(|v| (v * v) as i128).sum(),
                    first: folding[0],
                    weights: [w[0], w[5]],
                    masked,
                    proof,
                }
            };
            all.push((b, k, both.into_iter().map(prove).collect::<Vec<_>>()));
        }
        // The original has not scored yet. It scores once.
        let bytes = S.get("score", 1, 0);
        assert!(pools[1].score(&o.request, &bytes).is_ok() && pools[1].score(&o.request, &bytes).is_err());
    }
    let solve = |x: &Shown, y: &Shown| {
        let (norm, product) = (Fe::small(4) * (x.weights[0] - y.weights[0]), x.weights[1] - y.weights[1]);
        let (n, psi) = two_short(norm, product, x.first - y.first);
        [n == x.norm.into(), psi == x.product.into(), gaps(d.tolerance, &x.masked, &y.masked) == [x.gap]]
    };
    let both: Vec<_> = all.iter().filter(|x| x.2.len() == 2).map(|x| solve(&x.2[0], &x.2[1])).collect();
    let got = [0, 1, 2].map(|j| both.iter().filter(|x| x[j]).count());
    runs.sort();
    say!(
        "Score, 24 attempts: {} show both roundings within 40 runs, half within {}",
        both.len(),
        runs[runs.len() / 2]
    );
    say!(
        "two proofs of one attempt give the norm, the product on 256 coordinates and the gap in {got:?} cases"
    );
    expect(both.len() > 20 && got == [both.len(); 3]);
    let truth = |x: &(usize, usize, Vec<Shown>)| {
        directions(key, &pid, x.0, x.1 + 1, &S.get("roots", 1, 0)).remove(x.1)
    };
    let (mut within, mut across) = ([0, 0], [0, 0]);
    for (i, x) in all.iter().enumerate() {
        for y in &all[i + 1..] {
            let shows = apart(key, layout, &x.2[0].proof, &y.2[0].proof) == differ(&truth(x), &truth(y));
            let tally = if x.0 == y.0 { &mut within } else { &mut across };
            *tally = [tally[0] + usize::from(shows), tally[1] + 1];
        }
    }
    say!(
        "Prove: {} of {} pairs of attempts in one block give the difference of directions",
        within[0],
        within[1]
    );
    say!("control, pairs from two blocks, under two masks: {} of {}", across[0], across[1]);
    expect(within[0] == within[1] && across[0] == 0);
}
