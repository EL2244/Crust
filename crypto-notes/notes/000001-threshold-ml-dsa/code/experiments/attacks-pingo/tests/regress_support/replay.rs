//! Further pools of one honest signer on the name of a pool that has released, in the plain form at 5 of 5. The signers
//! at the places 0, 1 and 2 are honest and active, those at 3 and 4 are corrupt and idle, and the signer at 0 runs the
//! further pools. Each pool has one block of one attempt, on the real engine.
use super::*;
use attacks_pingo::plain::made_up;
use attacks_pingo::say;
use pingo::coordinator::After;
use pingo::engine::{Coins, Engine, Next, Parts};
use pingo::names::KAPPA_SIZES;
use pingo::params::{FOLD, LEAF, SIZES};
use pingo::relation::{self, Statement};
use pingo::seeds;
use rayon::prelude::*;

const S: Seeds = Seeds::Fixed("replay");
const ONE: Layout = Layout { blocks: 1, attempts: 1 };

/// How a further pool comes by the old name.
#[derive(Clone, Copy, PartialEq)]
pub enum Road {
    /// It is started on the old bytes of Name.
    Repeat,
    /// It is started on new bytes, and shown the old list.
    Fresh,
    /// It was started on bytes of its own before the list was made, and the list holds its string at a corrupt place.
    Place,
}

fn parts(key: &Key) -> Parts<'_> {
    Parts { d: &key.group().d, set: key.set(), place: key.place(), seeds: &key.seeds, pairs: &key.pairs }
}

/// The gates of a corrupt idle signer for the three keepers.
fn gates(key: &Key, ct: &Digest) -> Vec<u8> {
    let mut out = vec![0; 96];
    for (i, gate) in out.chunks_mut(32).enumerate() {
        stream::one("pingo/gate", &key.pairs[i], key.pair(i), &names::input(ct, &[key.place(), i]))
            .squeeze(gate);
    }
    out
}

/// Its reply to Answer, by steps 15 to 17, from the messages of Roots and the request.
fn answer(key: &Key, [pid, _, tr]: [&Digest; 3], ct: &Digest, roots: &[Vec<u8>], request: &[u8]) -> Vec<u8> {
    let (d, hash, head) = (&key.group().d, &request[4..4 + HASH], 10 + HASH);
    let proofs: Vec<_> = request[head..].chunks(names::proof_len(d, ONE)).map(<[u8]>::to_vec).collect();
    let (vw, weights) = names::view(ct, &request[2..head], &proofs);
    let (c, sums) = (names::challenge(hash).1, key.seeds.bit_points(&names::input(pid, &[0]), &[0, 1, 2], 0));
    let point = |p: usize| {
        let (masked, folding) = read_proof(key, ONE, &proofs[p]);
        let (block, twist) = (names::input(pid, &[0, p]), latent::twist(tr, 0, 0, p));
        let early = key.seeds.points(p, "pingo/early", &block, &SIZES[..LEAF], 0);
        let late = key.seeds.points(p, "pingo/late", &names::input(ct, &[0, p]), &SIZES[LEAF..], FOLD);
        let sent = names::read_roots(d, ONE, p, &roots[p]).unwrap().kappa.swap_remove(0);
        let mask = key.seeds.points(p, "pingo/kappa", &block, &KAPPA_SIZES, 0);
        let kappa: Vec<Fe> = sent.iter().zip(&mask.ints).map(|(x, m)| Fe::signed(*x) - *m).collect();
        let (name, sent) = (names::statement(&block, ct, 0, hash), score(&request[4 + HASH..], p));
        let st = Statement { name: &name, c: &c, rotation: &twist.matrix(), shift: twist.shift, sent };
        let masks = [&early.ints[..], &late.ints].concat();
        relation::point(d, st, &masked, &folding.try_into().unwrap(), &masks, &late.fields, &kappa, &sums[p])
    };
    let delta = (0..3).fold(Fe::ZERO, |sum, p| sum + weights[p] * point(p));
    let (locks, weight) = (key.seeds.locks(&vw, &[0, 1, 2]), seeds::lagrange(5)[key.place()]);
    let mut out: Vec<Fe> = (0..3).map(|m| weight * (locks.keys[m] + locks.blinds[m] * delta)).collect();
    for other in (0..5).filter(|&o| o != key.place()) {
        let mut s = stream::one("pingo/pad", &key.pairs[other], key.pair(other), &vw);
        for part in &mut out {
            let pad = pingo::hash::field(&mut s);
            *part = if other > key.place() { *part + pad } else { *part - pad };
        }
    }
    out.iter().flat_map(Fe::encode).collect()
}

/// A proof of the signer at place 0, as the coordinator sees it.
struct Proved {
    masked: Vec<i128>,
    tr: Digest,
    c: [i64; 256],
    o: u16,
}

/// The recorded first run of a pool.
struct First {
    names: Vec<Vec<u8>>,
    replies: Vec<Vec<u8>>,
    verdict: Vec<u8>,
    coins: Coins,
    roots: Vec<Vec<u8>>,
}

/// One further pool on the recorded replies, with new bytes from Roots on. The other honest signers do not run. The
/// cheaters complete the toss and send gates, and the coordinator makes up the other commitments and scores.
fn further(keys: &[Arc<Key>], first: &First, mut x: Pool, bytes: u64) -> Option<Proved> {
    x.start(&first.names.concat()).ok()?;
    first.replies.iter().for_each(|m| drop(x.coins(m).unwrap()));
    let mut roots = first.roots.clone();
    roots[0] = x.roots(&first.verdict, &S.get("roots", 0, bytes)).unwrap();
    let mut c = Coordinator::new(keys[0].group().clone(), keys[0].set(), ONE).unwrap().0;
    c.named(&first.names).unwrap();
    c.coins_dealt(Coins { masked: first.coins.masked.clone(), digest: first.coins.digest });
    let own = x.toss(&c.rooted(&roots).unwrap()[0]).unwrap();
    let at = |p: usize| keys[p].seeds.common("pingo/toss", c.names()[1]);
    let (one, four, five) = (Reader::new(&own).field().unwrap(), at(3), at(4));
    // The values at 2 and 3 of the polynomial through the points at 1, 4 and 5.
    let mix = |w: [i128; 3]| {
        (Fe::signed(w[0]) * one + Fe::signed(w[1]) * four + Fe::signed(w[2]) * five) * Fe::small(6).inverse()
    };
    let points = [one, mix([3, 6, -3]), mix([1, 8, -3]), four, five].map(|p| p.encode().to_vec());
    x.ready(&c.tossed(&points).unwrap()).unwrap();
    let (pid, made) = (*c.names()[0], |p: usize| S.get::<SD>("made up", p, bytes));
    let other =
        |p| [&names::commit(&names::input(&pid, &[0, p]), &made(p), 1).0[..], &[0; CELL_BYTES]].concat();
    let commits = [x.commit(&c.commit(0), &S.get("commit", 0, bytes)).unwrap(), other(1), other(2)];
    let (mut s, each) = c.reveal(c.committed(0, &commits).unwrap(), b"", MESSAGE).unwrap();
    let own = x.reveal_for(&each[0], &approval(&keys[0], MESSAGE)).unwrap();
    let mut reveals = vec![own, vec![], vec![], gates(&keys[3], s.content()), gates(&keys[4], s.content())];
    for p in [1, 2] {
        let mut sd = made(p);
        (3..5).for_each(|j| names::cover(s.content(), j, p, &reveals[j][32 * p..32 * p + 32], &mut sd));
        reveals[p] = sd.to_vec();
    }
    let sent = x.score(&c.revealed(&mut s, &reveals).unwrap(), &S.get("score", 0, bytes)).unwrap();
    let proof = x.prove(&made_up(&c, &mut s, 0, 0, &sent, 0)?).ok()?;
    let hash = c.proved(&mut s, &vec![proof.clone(); 3]).unwrap()[0][4..4 + HASH].to_vec();
    let (masked, tr) = (masked_direction(&keys[3], ONE, &proof), *c.names()[2]);
    Some(Proved { masked, tr, c: names::challenge(&hash).1, o: score(&sent, 0) })
}

/// One pool. If it releases: the sum, and the proofs of the signer at place 0, the first from the release.
fn pool(keys: &[Arc<Key>], number: u64, road: Road, count: u64) -> Option<(Long, Vec<Proved>)> {
    let (g, set) = (keys[0].group(), keys[0].set());
    let (mut c, request) = Coordinator::new(g.clone(), set, ONE).unwrap();
    let named = |p: usize, j: u64| {
        Pool::name(keys[p].clone(), &request, ONE, &S.get("name", p, (number << 8) + j)).unwrap()
    };
    let (mut pools, mut names): (Vec<_>, Vec<_>) = (0..3).map(|p| named(p, 0)).unzip();
    let (waiting, strings): (Vec<_>, Vec<_>) =
        (1..=count).map(|j| named(0, if road == Road::Repeat { 0 } else { j })).unzip();
    names.extend((0..2).map(|j| if road == Road::Place { strings[j].clone() } else { vec![j as u8; 32] }));
    let list = c.named(&names).unwrap();
    let pid = *c.names()[0];
    let mut cheats: Vec<_> = (3..5).map(|p| Engine::start_on(&parts(&keys[p]), &pid, ONE).unwrap()).collect();
    let mut sent: Vec<_> = pools.iter_mut().map(|x| x.start(&list).unwrap()).collect();
    let mut replies = Vec::new();
    let verdict = loop {
        sent.extend(cheats.iter().map(|x| x.1.clone()));
        let m = match c.coins(&sent).unwrap() {
            After::Coins(m) => m,
            After::Roots(each) => break each,
        };
        let step = |(j, x): (usize, (Engine, _))| match x.0.step_on(&parts(&keys[3 + j]), &m).unwrap() {
            Next::Send(e, out) => (e, out),
            Next::Pass(_) => panic!("a round before the last"),
        };
        cheats = cheats.into_iter().enumerate().map(step).collect();
        sent = pools.iter_mut().map(|x| x.coins(&m).unwrap()).collect();
        replies.push(m);
    };
    let Ok(Next::Pass(coins)) = cheats.swap_remove(0).0.step_on(&parts(&keys[3]), &verdict[3]) else {
        panic!("a pass")
    };
    let bytes = number << 8;
    let root = |p: usize| {
        pools.get_mut(p).map_or(Vec::new(), |x| x.roots(&verdict[p], &S.get("roots", p, bytes)).unwrap())
    };
    let roots: Vec<_> = (0..5).map(root).collect();
    let lists = c.rooted(&roots).unwrap();
    let point = |p: usize| pools.get_mut(p).map_or(vec![0; 32], |x| x.toss(&lists[p]).unwrap());
    let toss = c.tossed(&(0..5).map(point).collect::<Vec<_>>()).unwrap();
    pools.iter_mut().for_each(|x| x.ready(&toss).unwrap());
    let commits: Vec<_> =
        (0..3).map(|p| pools[p].commit(&c.commit(0), &S.get("commit", p, bytes)).unwrap()).collect();
    let (mut s, each) = c.reveal(c.committed(0, &commits).unwrap(), b"", MESSAGE).unwrap();
    let mut reveals: Vec<_> =
        (0..3).map(|p| pools[p].reveal_for(&each[p], &approval(&keys[p], MESSAGE)).unwrap()).collect();
    reveals.extend((3..5).map(|p| gates(&keys[p], s.content())));
    let request = c.revealed(&mut s, &reveals).unwrap();
    let scores = (0..3).map(|p| pools[p].score(&request, &S.get("score", p, bytes)).unwrap()).collect();
    let mut x = Block { b: 0, s, commits, request, scores };
    let call = c.scored(&mut x.s, &x.scores).unwrap()?.1;
    let proofs: Vec<_> = (0..3).map(|p| pools[p].prove(&call).unwrap()).collect();
    let each = c.proved(&mut x.s, &proofs).unwrap();
    let mut answers: Vec<_> = (0..3).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
    answers.extend((3..5).map(|p| answer(&keys[p], c.names(), x.s.content(), &roots, &each[p])));
    let (cells, hash) = (x.cells(&pid, &[0, 1, 2], ONE, 0), each[0][4..4 + HASH].to_vec());
    let (masked, c_first) = (masked_direction(&keys[3], ONE, &proofs[0]), names::challenge(&hash).1);
    let mut proved = vec![Proved { masked, tr: *c.names()[2], c: c_first, o: x.score(0, 0) }];
    let call = Call { b: 0, k: 0, view: *x.s.view(), hash, cells, replies: answers, veils: None };
    let first = First { names, replies, verdict: verdict[0].clone(), coins, roots };
    proved.extend(waiting.into_iter().zip(1..).filter_map(|(x, j)| further(keys, &first, x, bytes + j)));
    Some((shown(g, set, &call, &[]), proved))
}

/// Runs pools, and reads the rest of the signer at place 0 after each marked count of releases. It gives the count of
/// further proofs and the last estimate.
pub fn play(what: &str, road: Road, count: u64, pools: u64, marks: &[usize]) -> (usize, Near) {
    let keys = dealt(5, 5, 3);
    let latents = |(z, proved): (Long, Vec<Proved>)| {
        let masked: Vec<_> = proved.iter().map(|p| p.masked.clone()).collect();
        // With one proof under a mask, the masked direction itself is the best guess.
        let bare = || vec![masked[0].iter().map(|&x| x as f64).collect()];
        let each = if masked.len() > 1 { less_mean(&masked) } else { bare() };
        let one = |(p, a): (&Proved, Vec<f64>)| Scored {
            c: p.c,
            g: turned(&rotation(&p.tr, 0, 0, 0), &a, RADIUS),
            o: p.o,
        };
        (z, proved.iter().zip(each).map(one).collect::<Vec<_>>())
    };
    let all: Vec<_> =
        (0..pools).into_par_iter().filter_map(|n| pool(&keys, n, road, count).map(latents)).collect();
    let (sums, groups): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    let (g, more) = (keys[0].group(), groups.iter().map(|g| g.len() - 1).sum::<usize>());
    let (truth, true_kappa, known) = (rest(&keys[0], 0), kappa(&keys[0], 0), known(g, 0, &[3, 4]));
    say!(
        "{what}: {} releases, and {more} of {} further pools prove",
        sums.len(),
        sums.len() * count as usize
    );
    say!("  the rest at place 0: {}", sizes(&truth, &known));
    let (mut slopes, mut last) = (Slopes::default(), None);
    for n in 1..=marks[marks.len() - 1] {
        slopes.add(&head(&groups[n - 1][0].g), &at_roots(&sums[n - 1]));
        if marks.contains(&n) {
            let found = joined(g, &kappa_from(&groups[..n]), &known);
            let got = near(&slopes.times(&found), &truth, if more > 0 { &known } else { &[[0.0; 256]; 11] });
            if more > 0 {
                let rule = rule(g, &true_kappa, 3, n as f64 * count as f64 / (count + 1) as f64);
                say!("  {n} releases: {got}; by the rule {rule:.2}");
            } else {
                say!("  {n} releases: cosine {:.2} with the whole rest", got.cosine);
            }
            last = Some(got);
        }
    }
    (more, last.unwrap())
}
