//! One store too many, on the plain form of Pingo at 5 of 7 with five active signers, a dealt key and the real engine.
//! The adversary holds the keys at the places 0, 3 and 4, and in the controls those at 0 and 3. The signers at 1 and 2
//! are keepers, and only a judge reads their keys.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use attacks_pingo::plain::{Tape, read_proof, whole};
use attacks_pingo::{expect, say};
use harness::seed::Seeds;
use pingo::coordinator::Coordinator;
use pingo::engine::ext::Ext;
use pingo::engine::{Coins, Engine, Layout, Next, Parts, Relay, Replies};
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::key::Key;
use pingo::lab::{Cheat, Lie};
use pingo::names::{self, KAPPA_SIZES, SD};
use pingo::params::{DIM, FOLD, LEAF, SIZES, at, centre};
use pingo::relation::{self, Statement, Witness};
use pingo::session::Pool;
use pingo::wire::Reader;
use pingo::{latent, nonce, score, seeds, steer};
use rayon::prelude::*;
use regress_support::*;
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("stores");
const THREE: &[usize] = &[0, 3, 4];
const TWO: &[usize] = &[0, 3];

fn held<'a>(keys: &'a [Arc<Key>], places: &[usize]) -> Vec<&'a Key> {
    places.iter().map(|&p| &*keys[p]).collect()
}

/// The set seeds of the signer at a place, taken from the held keys, with zeros for a seed that none of them has.
fn rebuilt(held: &[&Key], place: usize) -> seeds::Seeds {
    let (set, row) = (held[0].set(), &held[0].group().d.row);
    let find = |u: &u32| {
        held.iter().find_map(|k| k.seeds.sets.iter().position(|x| x == u).map(|i| k.seeds.seeds[i]))
    };
    let all = seeds::sets(row.t, row.f, place).iter().map(|u| find(u).unwrap_or([0; 32])).collect();
    seeds::Seeds::new(set, row.f, place, all).unwrap()
}

/// The masked coins, which the coordinator forms from the recorded messages.
fn masked_coins(key: &Key, pid: &Digest, tape: &Tape) -> Vec<u16> {
    let mut relay = Relay::new(&key.group().d, pid, tape.layout);
    let last = tape.sent.iter().map(|m| relay.round(m).unwrap()).last();
    let Some(Replies::Last(_, coins)) = last else { panic!("the last round") };
    coins.masked
}

/// The masks of the scores of the signer in a slot, for each attempt of a block.
fn masks(s: &seeds::Seeds, pid: &Digest, b: usize, layout: Layout) -> Vec<u16> {
    s.bit_sums(&names::input(pid, &[b]), 5, s.me, layout.attempts).iter().map(seeds::mask_of).collect()
}

/// kappa, from the message of Roots.
fn unmasked_kappa(key: &Key, s: &seeds::Seeds, pid: &Digest, tape: &Tape) -> Vec<i128> {
    let sent = names::read_roots(&key.group().d, tape.layout, s.me, &tape.roots[s.me]).unwrap();
    let mask = s.known("pingo/kappa", &names::input(pid, &[0, s.me]), &KAPPA_SIZES, 0);
    sent.kappa[0].iter().zip(&mask.ints).map(|(x, m)| x - m).collect()
}

/// The entries of a proof.
fn unmasked(
    key: &Key,
    s: &seeds::Seeds,
    pid: &Digest,
    ct: &Digest,
    call: &Call,
    layout: Layout,
    proof: &[u8],
) -> Vec<i128> {
    let early = s.known("pingo/early", &names::input(pid, &[call.b, s.me]), &SIZES[..LEAF], 0);
    let late = s.known("pingo/late", &names::input(ct, &[call.k, s.me]), &SIZES[LEAF..], FOLD);
    let (masked, mask) = (read_proof(key, layout, proof).0, [&early.ints[..], &late.ints].concat());
    (0..SIZES.len()).map(|i| masked[i] - mask[i] + centre(i)).collect()
}

/// The judge runs the draws of a signer again: its scores of a block, and the entries of attempt k.
fn truth(key: &Key, c: &Coordinator, x: &Block, layout: Layout, k: usize) -> (Vec<i64>, Vec<i128>) {
    let ([pid, _, tr], p, g, b) = (c.names(), key.place(), key.group(), x.b);
    let turn = key.turns[0].as_ref().unwrap();
    let mut early = draws(key, pid, b, 4, &draws(key, pid, b, 3, &S.get("roots", p, 0)).key());
    let mut commit = draws(key, pid, b, 5, &S.get("commit", p, b as u64));
    let mut round = draws(key, pid, b, 7, &S.get("score", p, b as u64));
    commit.fill(&mut [0; SD]);
    let mu = mldsa::hash::mu(&g.public.tr, b"", MESSAGE).unwrap();
    let sums = key.seeds.bit_sums(&names::input(pid, &[b]), 5, p, layout.attempts);
    let (mut scores, mut entries) = (Vec::new(), Vec::new());
    for j in 0..layout.attempts {
        let (fixed, twist) = ((latent::fix(&mut early), early.key()).0, latent::twist(tr, b, j, p));
        let l = latent::draw(&mut commit, &fixed, &twist);
        nonce::build(&mut commit, g, turn, &l.g[..256]);
        let each = x.cells(pid, key.set(), layout, j);
        let sum = |r: usize| {
            std::array::from_fn(|i| (each.iter().map(|v| v[256 * r + i]).sum::<u32>() & 1023) as u16)
        };
        let pick = steer::steer(&g.steering, &mu, &Vec::from_iter((0..6).map(sum)), 5).unwrap();
        scores.push(score::rounded(&mut round, &g.d, &turn.shape.kappa, &pick.c, &l).unwrap());
        if j == k {
            let st = Statement {
                name: &[],
                c: &pick.c,
                rotation: &twist.matrix(),
                shift: twist.shift,
                sent: x.score(p, j),
            };
            let (radius, kappa) = (latent::radius(&l), &turn.kappa_half());
            let w = Witness {
                a: &fixed.a,
                u: fixed.u,
                shell: l.shell,
                radius,
                kappa,
                score: scores[j],
                sums: &sums[j],
            };
            entries = relation::entries(&g.d, st, w).0;
            (0..DIM).for_each(|i| entries[i] = fixed.a[i] as i128);
            entries[at::U] = fixed.u as i128;
        }
    }
    (scores, entries)
}

#[test]
fn three_stores_open_a_recorded_pool() {
    let (keys, layout) = (dealt(5, 7, 5), Layout { blocks: 10, attempts: 6 });
    let (c, mut pools, tape) = whole(&keys, layout, S, [0, 0]);
    let pid = *c.names()[0];
    let run = |b| {
        let mut x = scored(&c, &keys, &mut pools, b, S, 0);
        let call = x.answered(&c, &keys[0], &mut pools, layout);
        (x, call)
    };
    let record: Vec<_> = (0..layout.blocks).map(run).collect();
    let d = masked_coins(&keys[0], &pid, &tape);
    let coins = |of: &dyn Fn(usize, usize) -> Vec<u16>| -> Vec<u16> {
        let one = |b| {
            (0..5)
                .map(|p| of(p, b))
                .fold(vec![0u16; 6], |s, m| (0..6).map(|k| s[k].wrapping_add(m[k])).collect())
        };
        (0..layout.blocks).flat_map(one).zip(&d).map(|(m, d)| d.wrapping_sub(m) & 8191).collect()
    };
    let true_coins = coins(&|p, b| masks(&keys[p].seeds, &pid, b, layout));
    for read in [THREE, TWO] {
        let (held, [mut scores, mut kappas, mut proofs, mut all]) = (held(&keys, read), [0; 4]);
        let found = coins(&|p, b| masks(&rebuilt(&held, p), &pid, b, layout));
        let right = found.iter().zip(&true_coins).filter(|(x, y)| x == y).count();
        let mean = found.iter().map(|&e| f64::from(e) * DELTA).sum::<f64>() / 60.0;
        for p in [1, 2] {
            let s = rebuilt(&held, p);
            let kappa = keys[p].turns[0].as_ref().unwrap().kappa_half().map(i128::from);
            kappas += usize::from(unmasked_kappa(held[0], &s, &pid, &tape) == kappa);
            for (x, call) in &record {
                let (n, entries) = truth(&keys[p], &c, x, layout, call.as_ref().map_or(0, |y| y.0.k));
                let mask = masks(&s, &pid, x.b, layout);
                scores +=
                    (0..6).filter(|&k| moved(x.score(p, k).wrapping_add(mask[k]), 0) == n[k] as f64).count();
                if let Some((call, sent)) = call {
                    let got = unmasked(held[0], &s, &pid, x.s.content(), call, layout, &sent[p]);
                    (proofs, all) = (proofs + usize::from(got == entries), all + 1);
                }
            }
        }
        say!(
            "{} stores read after the pool: {right} of 60 coins (mean {mean:.1} nats), {scores} of 120 scores, {kappas} \
             of 2 kappas, all 311 entries in {proofs} of {all} proofs",
            read.len()
        );
        let whole = read.len() == 3;
        expect(all > 10 && [right, scores, kappas, proofs] == if whole { [60, 120, 2, all] } else { [0; 4] });
    }
}

/// The cheater at place 0 adds 400 units to its scores, and the coordinator calls an attempt whose true sum lies under
/// the window. The cheaters form the keys of the locks from their seeds and mend their own parts.
#[test]
fn three_cheaters_pass_any_score() {
    let (keys, layout) = (dealt(5, 7, 5), Layout { blocks: 6, attempts: 4 });
    let d = &keys[0].group().d;
    for corrupt in [THREE, TWO] {
        let (c, mut pools, tape) = whole(&keys, layout, S, [1, 1]);
        let (held, coin) = (held(&keys, corrupt), masked_coins(&keys[0], c.names()[0], &tape));
        pools[0].cheat(Cheat { lie: Lie::Shift(400), ..Cheat::default() });
        let (mut called, mut signed) = (0, 0);
        for b in 0..layout.blocks {
            let mut x = scored(&c, &keys, &mut pools, b, S, 1);
            let listed = |k: usize| (0..5).map(|p| x.score(p, k)).collect::<Vec<_>>();
            let low = |&k: &usize| !names::passes(d, coin[4 * b + k].wrapping_sub(400) & 8191, &listed(k));
            let Some(k) = (0..4).filter(low).find(|&k| names::passes(d, coin[4 * b + k], &listed(k))) else {
                continue;
            };
            let request = c.scored_from(&mut x.s, &x.scores, k).unwrap().unwrap().1;
            let proofs: Vec<_> = (0..5).map(|p| pools[p].prove(&request).unwrap()).collect();
            let each = c.proved(&mut x.s, &proofs).unwrap();
            let mut replies: Vec<_> = (0..5).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
            for m in 0..3 {
                let part = |r: &Vec<u8>| Reader::new(&r[32 * m..]).field().unwrap();
                let key = rebuilt(&held, m).locks(x.s.view(), &[0, 1, 2]).own.unwrap();
                let mended = part(&replies[0]) + key - replies.iter().fold(Fe::ZERO, |s, r| s + part(r));
                replies[0][32 * m..32 * m + 32].copy_from_slice(&mended.encode());
            }
            // The judge: the sent score is 400 units too high, so the true sum lies outside the window.
            assert_eq!(pools[0].gains()[k], 400);
            called += 1;
            let valid =
                |sig: Vec<u8>| harness::stock::verifies(&keys[0].group().public.pk, b"", MESSAGE, &sig);
            signed += usize::from(c.answered(x.s, &replies).unwrap().is_some_and(valid));
        }
        say!(
            "{} cheaters, a false score: {called} attempts under the window called, {signed} signed",
            corrupt.len()
        );
        expect(called > 3 && if corrupt.len() == 3 { signed + 1 >= called } else { signed == 0 });
    }
}

fn xor(messages: &[&[u8]]) -> Vec<u8> {
    (0..messages[0].len()).map(|i| messages.iter().fold(0, |x, m| x ^ m[i])).collect()
}

/// The part of each message of Verdict toward place v.
fn toward(messages: &[Vec<u8>], v: usize) -> Vec<u8> {
    let part = |j: usize| &messages[j][32 * (v - usize::from(v > j))..][..32];
    xor(&Vec::from_iter((0..5).filter(|&j| j != v).map(part)))
}

/// Five engines on these seeds and pair keys.
fn engines(
    key: &Key,
    parts: &[(seeds::Seeds, Vec<[u8; 32]>)],
    pid: &Digest,
    layout: Layout,
) -> Vec<(Engine, Vec<u8>)> {
    (0..5).map(|p| Engine::start_on(&of(key, parts, p), pid, layout).unwrap()).collect()
}

fn of<'a>(key: &'a Key, parts: &'a [(seeds::Seeds, Vec<[u8; 32]>)], place: usize) -> Parts<'a> {
    Parts { d: &key.group().d, set: key.set(), place, seeds: &parts[place].0, pairs: &parts[place].1 }
}

/// One round of five engines on one reply.
fn step(
    key: &Key,
    parts: &[(seeds::Seeds, Vec<[u8; 32]>)],
    now: Vec<(Engine, Vec<u8>)>,
    reply: &[u8],
) -> Vec<(Engine, Vec<u8>)> {
    let one = |(p, x): (usize, (Engine, Vec<u8>))| match x.0.step_on(&of(key, parts, p), reply).unwrap() {
        Next::Send(e, out) => (e, out),
        Next::Pass(_) => panic!("a round before the last"),
    };
    now.into_iter().enumerate().map(one).collect()
}

/// The coins on which the engine at place 0 passes when it is handed its own message of Verdict.
fn passed(key: &Key, parts: &[(seeds::Seeds, Vec<[u8; 32]>)], mut now: Vec<(Engine, Vec<u8>)>) -> Coins {
    let (first, mut own) = (now.swap_remove(0).0, Vec::new());
    first.kept().unwrap().encode(&mut own);
    let Ok(Next::Pass(coins)) = first.step_on(&of(key, parts, 0), &own) else { panic!("a pass") };
    coins
}

/// An honest run of five engines.
fn rehearsal(key: &Key, parts: &[(seeds::Seeds, Vec<[u8; 32]>)], pid: &Digest, layout: Layout) -> Vec<u16> {
    let mut now = engines(key, parts, pid, layout);
    while !now[0].0.at_verdict() {
        let reply = xor(&Vec::from_iter(now.iter().map(|x| &x.1[..])));
        now = step(key, parts, now, &reply);
    }
    passed(key, parts, now).masked
}

/// The cheaters run twins of the honest engines on the seeds that they hold. They raise all masked coins by 1,024 in the
/// open rounds, read from the twins what each honest signer expects at Verdict, and add it to the reply.
#[test]
fn three_cheaters_pass_any_coin() {
    let (keys, layout) = (dealt(5, 7, 5), Layout { blocks: 4, attempts: 4 });
    let (g, key) = (keys[0].group(), &*keys[0]);
    for corrupt in [THREE, TWO] {
        let held = held(&keys, corrupt);
        let pair = |p: usize, o: usize| {
            held.iter().find_map(|k| [(p, o), (o, p)].iter().find(|x| x.0 == k.place()).map(|x| k.pairs[x.1]))
        };
        let twin = |p: usize| (rebuilt(&held, p), (0..5).map(|o| pair(p, o).unwrap_or([0; 32])).collect());
        let twins: Vec<_> = (0..5).map(twin).collect();
        let (mut c, request) = Coordinator::new(g.clone(), key.set(), layout).unwrap();
        let named =
            |k: &Arc<Key>| Pool::name(k.clone(), &request, layout, &S.get("name", k.place(), 2)).unwrap();
        let (mut pools, names): (Vec<_>, Vec<_>) = keys.iter().map(named).unzip();
        let (list, honest) =
            (c.named(&names).unwrap(), Vec::from_iter((0..5).filter(|p| !corrupt.contains(p))));
        let pid = *c.names()[0];
        let goal: Vec<u16> = rehearsal(key, &twins, &pid, layout).iter().map(|d| (d + 1024) & 8191).collect();
        let mut now = engines(key, &twins, &pid, layout);
        let mut sent: Vec<_> = now.iter().map(|x| x.1.clone()).collect();
        honest.iter().for_each(|&p| sent[p] = pools[p].start(&list).unwrap());
        for round in 1.. {
            let mut reply = xor(&Vec::from_iter(sent.iter().map(|m| &m[..])));
            if (13..=25).contains(&round) {
                let bits = (0..16).map(|k| (goal[k] >> (round - 13) & 1) << k).sum::<u16>();
                reply = bits.to_le_bytes().to_vec();
            }
            now = step(key, &twins, now, &reply);
            sent = now.iter().map(|x| x.1.clone()).collect();
            honest.iter().for_each(|&p| sent[p] = pools[p].coins(&reply).unwrap());
            if now[0].0.at_verdict() {
                break;
            }
        }
        let of_twins: Vec<_> = now.iter().map(|x| x.1.clone()).collect();
        let mended = |v: usize| {
            let (mut out, gap) =
                (Vec::new(), Ext::decode(&toward(&of_twins, v)).plus(&now[v].0.kept().unwrap()));
            Ext::decode(&toward(&sent, v)).plus(&gap).encode(&mut out);
            out
        };
        let mut roots = vec![None; 5];
        honest.iter().for_each(|&p| roots[p] = pools[p].roots(&mended(p), &S.get("roots", p, 2)).ok());
        let (pass, coins, mut signed) = (roots.iter().flatten().count(), passed(key, &twins, now), 0);
        // The judge: the coins of an honest run on the true seeds.
        let real = |k: &Arc<Key>| (rebuilt(&[k], k.place()), k.pairs.clone());
        let truth = rehearsal(key, &Vec::from_iter(keys.iter().map(real)), &pid, layout);
        let wrong = (0..16).filter(|&k| coins.masked[k] != truth[k]).count();
        if pass == honest.len() {
            let again = || Coins { masked: coins.masked.clone(), digest: coins.digest };
            for &p in corrupt {
                pools[p].start_dealt(&list).unwrap();
                roots[p] = pools[p].coins_dealt(again(), &S.get("roots", p, 2)).ok();
            }
            c.coins_dealt(again());
            let lists = c.rooted(&Vec::from_iter(roots.into_iter().flatten())).unwrap();
            let toss = c.tossed(&Vec::from_iter((0..5).map(|p| pools[p].toss(&lists[p]).unwrap()))).unwrap();
            pools.iter_mut().for_each(|x| x.ready(&toss).unwrap());
            for b in 0..layout.blocks {
                let mut x = scored(&c, &keys, &mut pools, b, S, 2);
                let listed = |k: usize| Vec::from_iter((0..5).map(|p| x.score(p, k)));
                let under =
                    |&k: &usize| !names::passes(&g.d, goal[4 * b + k].wrapping_sub(1024) & 8191, &listed(k));
                let Some(k) = (0..4).find(under) else { continue };
                let outside = !names::passes(&g.d, truth[4 * b + k], &listed(k));
                let request = c.scored_from(&mut x.s, &x.scores, k).unwrap().filter(|y| y.0 == k).unwrap().1;
                let proofs: Vec<_> = (0..5).map(|p| pools[p].prove(&request).unwrap()).collect();
                let each = c.proved(&mut x.s, &proofs).unwrap();
                let replies: Vec<_> = (0..5).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
                let valid = |sig: Vec<u8>| harness::stock::verifies(&g.public.pk, b"", MESSAGE, &sig);
                signed += usize::from(outside && c.answered(x.s, &replies).unwrap().is_some_and(valid));
            }
        }
        say!(
            "{} cheaters, {wrong} of 16 masked coins false: {pass} of {} honest signers pass, and {signed} of 4 blocks \
             sign on an attempt whose true sum lies outside the window",
            corrupt.len(),
            honest.len()
        );
        expect(wrong > 12 && if corrupt.len() == 3 { pass == 2 && signed > 2 } else { pass == 0 });
    }
}

/// What a reader of some stores takes from one release: the sum, and the latents of the signers at 1 and 2.
struct Seen {
    z: Long,
    g: [Vec<f64>; 2],
}

/// Least squares on the latents that the stores open.
fn rests_from_stores(pools: u64, blocks: usize, marks: &[usize]) {
    let (keys, layout) = (dealt(5, 7, 5), Layout { blocks, attempts: 1 });
    let pool = |number: u64| {
        let (c, mut pools, tape) = whole(&keys, layout, S, [100 + number; 2]);
        let [pid, _, tr] = c.names();
        let sides =
            [THREE, TWO].map(|read| (held(&keys, read), [1, 2].map(|p| rebuilt(&held(&keys, read), p))));
        let block = |b| {
            let mut x = scored(&c, &keys, &mut pools, b, S, 100 + number);
            let (call, proofs) = x.answered(&c, &keys[0], &mut pools, layout)?;
            let turns = [1, 2].map(|p| rotation(tr, b, call.k, p));
            Some(sides.each_ref().map(|(held, seeds)| {
                let latent = |j: usize| {
                    let e = unmasked(held[0], &seeds[j], pid, x.s.content(), &call, layout, &proofs[j + 1]);
                    let a: Vec<f64> = e[..DIM].iter().map(|&v| v as f64).collect();
                    turned(&turns[j], &a, e[at::RADIUS] as f64 / 4096.0)
                };
                Seen { z: shown(keys[0].group(), keys[0].set(), &call, held), g: [latent(0), latent(1)] }
            }))
        };
        let seen: Vec<_> = (0..layout.blocks).filter_map(block).collect();
        let kappa = |(held, seeds): &(Vec<&Key>, [seeds::Seeds; 2])| {
            seeds.each_ref().map(|s| {
                let half = unmasked_kappa(held[0], s, pid, &tape);
                in_nats(&std::array::from_fn(|t| match t {
                    0..128 => half[t] as i64,
                    128 => 0,
                    _ => -half[256 - t] as i64,
                }))
            })
        };
        (seen, sides.each_ref().map(kappa))
    };
    let all: Vec<_> = (0..pools).into_par_iter().map(pool).collect();
    for (side, read) in [THREE, TWO].into_iter().enumerate() {
        let (g, mut slopes) = (keys[0].group(), [Slopes::default(), Slopes::default()]);
        let parts = [1, 2].map(|p| (rest(&keys[p], 0), known(g, p, read)));
        for (p, (truth, known)) in (1..).zip(&parts) {
            say!("{} stores, the rest at place {p}: {}", read.len(), sizes(truth, known));
        }
        for (n, seen) in (1..).zip(all.iter().flat_map(|p| &p.0)) {
            let z = at_roots(&seen[side].z);
            (0..2).for_each(|j| slopes[j].add(&head(&seen[side].g[j]), &z));
            if !marks.contains(&n) || side == 1 && n < marks[marks.len() - 1] {
                continue;
            }
            for j in 0..2 {
                let less = if side == 0 { &parts[j].1[..] } else { &[[0.0; 256]; 11] };
                let got = near(&slopes[j].times(&all[0].1[side][j]), &parts[j].0, less);
                let rule = rule(g, &kappa(&keys[j + 1], 0), 2, n as f64);
                if side == 0 {
                    say!("  {n} releases, place {}: {got}; by the rule {rule:.2}", j + 1);
                } else {
                    say!(
                        "  control, {n} releases, place {}: cosine {:.2} with the whole rest",
                        j + 1,
                        got.cosine
                    );
                }
                expect(if side == 0 { (got.error / rule - 1.0).abs() < 0.2 } else { got.cosine.abs() < 0.1 });
            }
        }
    }
}

#[test]
fn latents_from_three_stores_show_the_rests() {
    rests_from_stores(8, 24, &[60]);
}

#[test]
#[ignore = "about eight minutes on four cores"]
fn latents_from_three_stores_show_the_rests_at_length() {
    rests_from_stores(52, 100, &[250, 500, 1000, 2000]);
}
