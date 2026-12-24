//! Pingo on dealt masks: stores that are read after a recorded pool, a replay at one party, one false entry of a matrix
//! at a checker, and keys that anyone forms from the record. Rows among five and seven holders serve tests only. The
//! coordinator is corrupt. It reads messages and the keys of corrupt or stolen stores, and only a judge reads others.
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../glaze/helped/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
#[path = "../../../glaze/helped/tests/dealt_support/mod.rs"]
mod dealt_support;
#[allow(dead_code)]
mod helped_support;
use attacks_pingo::fit::{Slope, least_squares, roots, roots_of};
use attacks_pingo::{expect, say, under};
use common::dealt::{dealt, plan};
use common::{Source, keys};
use dealt_support::{CTX, MSG, Messages, Rig};
use glaze_helped::Layout;
use glaze_helped::dealt::coordinator::{After, Coordinator};
use glaze_helped::dealt::deal::Deal;
use glaze_helped::dealt::engine::{Engine, Next, Parts, Passed, rule};
use glaze_helped::dealt::fp::{self, Ext, Fp};
use glaze_helped::dealt::gf::{self, Big};
use glaze_helped::dealt::groups::{self, Groups};
use glaze_helped::dealt::session::Pool;
use glaze_helped::dealt::{attempt, link, names, relation};
use glaze_helped::key::dealt::Key;
use glaze_helped::key::{Group, Store};
use glaze_helped::rows::{Plan, find_dealt};
use harness::Meter;
use harness::seed::Seeds;
use helped_support::{Split, piece, residues};
use mldsa::keccak::Xof;
use mldsa::{Poly, ring};
use pingo::hash::{Digest, number};
use pingo::names::{self as base, HASH};
use pingo::{stream, wire};
use rayon::prelude::*;
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("dealt masks");
type Keys = &'static [Arc<Key>];

fn leak(keys: Vec<Arc<Key>>) -> Keys {
    Box::leak(keys.into_boxed_slice())
}

/// A ready pool on the real engine, with what the coordinator kept: the list of Name, the messages and replies of the
/// engine by round, and the messages of Roots, Toss and Link.
struct Log {
    list: Vec<u8>,
    sent: Vec<Messages>,
    replies: Vec<Messages>,
    roots: Messages,
    openings: Messages,
    links: Messages,
}

fn recorded(keys: Keys, layout: Layout) -> (Rig, Log) {
    recorded_on(keys, layout, S)
}

fn recorded_on(keys: Keys, layout: Layout, seeds: Seeds) -> (Rig, Log) {
    let (mut rig, list) = Rig::named(keys, layout, seeds);
    let each = |rig: &mut Rig, step: &(dyn Fn(usize, &mut Pool) -> Vec<u8> + Sync)| -> Messages {
        rig.pools.par_iter_mut().enumerate().map(|(i, x)| step(i, x)).collect()
    };
    let (mut now, mut sent, mut replies) =
        (each(&mut rig, &|_, x| x.start(&list).unwrap()), Vec::new(), Vec::new());
    let roots = loop {
        let after = rig.c.coins(&now).unwrap();
        sent.push(now);
        match after {
            After::Coins(m) => {
                now = each(&mut rig, &|i, x| x.coins(&m[i], &seeds.get("note", i, 0)).unwrap());
                replies.push(m);
            }
            After::Roots(m) => {
                let fresh = |what, i| seeds.get(what, i, 0);
                let roots =
                    each(&mut rig, &|i, x| x.roots(&m[i], &fresh("roots", i), &fresh("opening", i)).unwrap());
                replies.push(m);
                break roots;
            }
        }
    };
    let asks = rig.c.rooted(&roots).unwrap();
    let openings = each(&mut rig, &|i, x| x.toss(&asks[i]).unwrap());
    let all = rig.c.tossed(&openings).unwrap();
    let links = each(&mut rig, &|i, x| x.link(&all, &seeds.get("link", i, 0)).unwrap());
    let asks = rig.c.linked(&links).unwrap();
    each(&mut rig, &|i, x| x.ready(&asks[i]).map(|()| Vec::new()).unwrap());
    (rig, Log { list, sent, replies, roots, openings, links })
}

/// The masked values of the pool's deal in a message of Roots, and its listing.
fn pooled(layout: Layout, roots: &[u8]) -> (Vec<Fp>, &[u8]) {
    let (from, len) = (64 * (layout.blocks + 1), names::rooted_len(layout));
    (names::residues(&roots[from..len - 64], names::pooled(layout)).unwrap(), &roots[len..])
}

/// The values under the masks of a deal, by interpolation through the points of some receivers.
fn unmasked(deal: &Deal, listing: &[u8], masked: &[Fp], from: &[&Groups]) -> Vec<i128> {
    let (root, parts) = deal.parts(listing).unwrap();
    let w = fp::weights(&from.iter().map(|x| Fp::small(x.me as u64 + 1)).collect::<Vec<_>>(), Fp::ZERO);
    let points: Vec<_> =
        from.iter().map(|x| deal.points(deal.drafts(x), &root, &parts[x.me]).unwrap()).collect();
    let one = |i: usize| (0..from.len()).fold(masked[i], |s, n| s + w[n] * points[n].residues[i]).centred();
    (0..masked.len()).map(one).collect()
}

/// The judge's view of the same values, from the keys of the dealer.
fn true_values(deal: &Deal, masked: &[Fp], dealer: &Key) -> Vec<i128> {
    let zero = &deal.make(dealer.groups()).zero;
    (0..masked.len()).map(|i| (masked[i] + zero[i]).centred()).collect()
}

/// The points of all owned bits at one place, from its keys and the recorded replies. The reader lacks the bytes behind
/// the note, and may hold false pair keys, so it runs the engine with the tests on MACs, degrees and the trace left out.
fn points(g: &Group, pid: &Digest, layout: Layout, log: &Log, keys: &Groups) -> Passed {
    let tests = rule::JOIN | rule::FIRST_ECHO | rule::FORM_MACS | rule::FORM_DEGREE | rule::SECOND_ECHO;
    let (parts, tests) = (Parts { d: &g.d, keys }, tests | rule::LAST_MACS | rule::LAST_DEGREE | rule::TRACE);
    let mut engine = Engine::start_without(parts, pid, layout, tests, [0; 2]).0;
    for reply in &log.replies {
        match engine.step(parts, &reply[keys.me], &[0; 32]).unwrap() {
            Next::Send(next, _) => engine = next,
            Next::Pass(passed) => return passed,
        }
    }
    panic!("the engine ends");
}

/// How many coins a reader of these keys finds, against the bits that the signers held.
fn coins(rig: &Rig, log: &Log, from: &[&Groups], truth: &[Vec<u8>]) -> usize {
    let (g, pid, layout) = (&rig.group, rig.pid(), rig.layout);
    let seen: Vec<_> = from.par_iter().map(|x| points(g, &pid, layout, log, x)).collect();
    let w = gf::weights(&from.iter().map(|x| x.me as u8 + 1).collect::<Vec<_>>(), 0);
    let bit = |p: usize, x: usize| seen.iter().zip(&w).fold(0, |s, (y, &w)| s ^ gf::mul(w, y.points[p][x]));
    let coin = |k: usize, bit: &dyn Fn(usize, usize) -> u8| {
        let mask = |p| (0..13).map(|l| u16::from(bit(p, 13 * k + l) & 1) << l).sum::<u16>();
        (0..truth.len()).fold(seen[0].coins.masked[k], |e, p| e.wrapping_sub(mask(p)) & 8191)
    };
    (0..layout.count()).filter(|&k| coin(k, &bit) == coin(k, &|p, x| truth[p][x])).count()
}

fn owned(rig: &Rig) -> Vec<Vec<u8>> {
    rig.pools.iter().map(|x| x.living().unwrap().0.own.clone()).collect()
}

/// A pool signs and is dropped. Then the first f + 1 stores, or the first f, are read beside the recording, and the
/// last party is the target.
fn later_stores(keys: Keys) {
    let layout = Layout { blocks: 1, attempts: 32 };
    let (mut rig, log) = recorded(keys, layout);
    let truth = owned(&rig);
    let (mut s, _, request) = rig.before_prove(0);
    let proofs = rig.proofs(&request).unwrap();
    let asks = rig.c.proved(&mut s, &proofs).unwrap();
    let replies = rig.answers(&asks).unwrap();
    assert!(rig.end(s, &replies).signature.is_some());
    rig.pools.clear();
    let (g, pid, t) = (&rig.group, rig.pid(), rig.t());
    let ((masked, listing), len) = (pooled(layout, &log.roots[t - 1]), names::proof_len(layout));
    let entries = names::residues(&proofs[t - 1][len - relation::BODY..][..4050], 405).unwrap();
    let (pool, block) = (names::pool_deal(g, &pid, layout, t - 1), names::block_deal(g, &pid, 0, t - 1));
    let same = |x: Vec<i128>, y: Vec<i128>| x.iter().zip(&y).filter(|(a, b)| a == b).count();
    for count in [g.d.row.f + 1, g.d.row.f] {
        let from: Vec<_> = keys[..count].iter().map(|k| k.groups()).collect();
        let kappa = same(unmasked(&pool, listing, &masked, &from), true_values(&pool, &masked, &keys[t - 1]));
        let shown = unmasked(&block, &proofs[t - 1][len..], &entries, &from);
        let proof = same(shown, true_values(&block, &entries, &keys[t - 1]));
        let found = coins(&rig, &log, &from, &truth);
        say!(
            "{count} of {t} stores: {kappa} of {} values of kappa and twins, {proof} of 405 entries of a proof, {found} \
             of 32 coins",
            masked.len()
        );
        let all = count > g.d.row.f;
        expect([kappa, proof, found] == if all { [masked.len(), 405, 32] } else { [0; 3] });
    }
}

/// The rows, the masked row masks and the sums of a link of party 0.
fn rows(layout: Layout, tr: &Digest, roots: &[u8], link: &[u8]) -> (Vec<Vec<Fp>>, Vec<Fp>) {
    let (body, cut) = (&link[64..], 20 + 10 * 160 * link::width(names::twins(layout)));
    let pool = &roots[64 * (layout.blocks + 1)..names::rooted_len(layout) - 64];
    let mut x = Xof::labelled(b"pingo/dealt-link-rows");
    for part in [&tr[..], &[0, 0], &link[..64], pool, &body[..20], &body[20..cut], &body[cut..cut + 960]] {
        x.absorb_string(part);
    }
    let mut s = x.finish();
    s.squeeze(&mut [0; 64]);
    let mut entry = || std::iter::repeat_with(|| s.byte()).find(|&b| b < 255).unwrap() as i128 % 5 - 2;
    let r = (0..96).map(|_| (0..128).map(|_| Fp::signed(entry())).collect()).collect();
    let (y, z) = (
        names::residues(&body[cut..cut + 960], 96).unwrap(),
        wire::unpack(&body[cut + 960..][..312], 26, 96),
    );
    (r, z.unwrap().iter().zip(y).map(|(&z, y)| Fp::signed(z as i128 - 23 * 1_100_000) - y).collect())
}

/// Solves for 128 unknowns modulo p, with the right side in the last column.
fn solve(mut a: Vec<Vec<Fp>>) -> Option<Vec<i128>> {
    for c in 0..128 {
        let pivot = (c..a.len()).find(|&r| a[r][c] != Fp::ZERO)?;
        a.swap(c, pivot);
        let over = a[c][c].inverse();
        let top: Vec<Fp> = a[c].iter().map(|&v| v * over).collect();
        for row in a.iter_mut() {
            let by = row[c];
            row.iter_mut().zip(&top).for_each(|(x, &y)| *x = *x - by * y);
        }
        a[c] = top;
    }
    Some((0..128).map(|c| a[c][128].centred()).collect())
}

/// The reduction of Lenstra, Lenstra and Lovasz, on an exact Gram matrix.
fn reduce(b: &mut [Vec<i128>], delta: f64) {
    let (d, dot) = (b.len(), |x: &[i128], y: &[i128]| x.iter().zip(y).map(|(u, v)| u * v).sum::<i128>());
    let mut g: Vec<Vec<i128>> = b.iter().map(|x| b.iter().map(|y| dot(x, y)).collect()).collect();
    let (mut r, mut mu, mut k) = (vec![vec![0.0; d]; d], vec![vec![0.0; d]; d], 1);
    r[0][0] = g[0][0] as f64;
    while k < d {
        for j in 0..k {
            r[k][j] = g[k][j] as f64 - (0..j).map(|i| mu[j][i] * r[k][i]).sum::<f64>();
            mu[k][j] = r[k][j] / r[j][j];
        }
        let (mut left, mut moved) = (mu[k].clone(), false);
        for j in (0..k).rev() {
            let q = if left[j].abs() > 0.51 { left[j].round() } else { continue };
            (0..j).for_each(|i| left[i] -= q * mu[j][i]);
            let (q, row) = (q as i128, b[j].clone());
            b[k].iter_mut().zip(row).for_each(|(u, v)| *u -= q * v);
            let own = g[k][k] - 2 * q * g[k][j] + q * q * g[j][j];
            for i in 0..d {
                let x = g[k][i] - q * g[j][i];
                (g[k][i], g[i][k]) = (x, x);
            }
            (g[k][k], moved) = (own, true);
        }
        if moved {
            continue;
        }
        let before = g[k][k] as f64 - (0..k - 1).map(|j| mu[k][j] * r[k][j]).sum::<f64>();
        if delta * r[k - 1][k - 1] <= before {
            r[k][k] = before - mu[k][k - 1] * r[k][k - 1];
            k += 1;
        } else {
            b.swap(k, k - 1);
            g.swap(k, k - 1);
            g.iter_mut().for_each(|row| row.swap(k, k - 1));
            (r[0][0], k) = (g[0][0] as f64, (k - 1).max(1));
        }
    }
}

/// A short solution of fewer than 128 equations over the integers, near a guess of the first unknown: the nearest real
/// solution, then a short vector in the kernel of rows and right side, which takes one row after the other.
fn short(rows: &[Vec<Fp>], guess: f64) -> Option<Vec<i128>> {
    let a: Vec<Vec<i128>> = rows.iter().map(|row| row.iter().map(|x| x.centred()).collect()).collect();
    let dot = |x: &[i128], y: &[i128]| (0..128).map(|j| x[j] * y[j]).sum::<i128>();
    let gram: Vec<Vec<f64>> = a.iter().map(|x| a.iter().map(|y| dot(x, y) as f64).collect()).collect();
    let y = least_squares(&gram, &a.iter().map(|x| x[128] as f64 - guess * x[0] as f64).collect::<Vec<_>>())?;
    let near = |j: usize| {
        (a.iter().zip(&y).map(|(x, y)| x[j] as f64 * y).sum::<f64>() + [guess, 0.0][j.min(1)]).round()
    };
    let near: Vec<i128> = (0..128).map(|j| near(j) as i128).collect();
    let unit = |i| {
        (0..130)
            .map(|j| {
                if i != j {
                    0
                } else if i < 128 {
                    1
                } else {
                    400
                }
            })
            .collect()
    };
    let mut b: Vec<Vec<i128>> = (0..129).map(unit).collect();
    for row in &a {
        let side = row[128] - dot(row, &near);
        b.iter_mut().for_each(|v| v[129] = (dot(row, v) - side * v[128] / 400) << 18);
        reduce(&mut b, 0.75);
        b.sort_by_key(|v| v[129] != 0);
        b.pop();
    }
    reduce(&mut b, 0.99);
    let v = b.iter().filter(|v| v[128].abs() == 400 && v[129] == 0).min_by_key(|v| dot(v, v))?;
    Some((0..128).map(|j| near[j] + v[128].signum() * v[j]).collect())
}

/// Nobody but the coordinator is corrupt. Party 0 repeats its bytes of Name and those behind its note, and takes new
/// ones from Roots on. A sum less its masked row mask is the row times kappa plus a mask that all its links share.
fn replay(keys: Keys) {
    let layout = Layout { blocks: 1, attempts: 2 };
    let (rig, log) = recorded(keys, layout);
    let (g, t, last) = (rig.group.clone(), rig.t(), log.replies.len() - 1);
    let first = rows(layout, rig.c.names()[2], &log.roots[0], &log.links[0]);
    let again = |name: u64, note: u64, turn: u64| {
        let (mut c, request) = Coordinator::new(g.clone(), layout).unwrap();
        let (mut x, own) = Pool::name(keys[0].clone(), &request, layout, &S.get("name", 0, name)).unwrap();
        let list = [&own[..], &log.list[32..]].concat();
        c.named(&list.chunks(32).map(<[u8]>::to_vec).collect::<Vec<_>>()).unwrap();
        x.start(&list).unwrap();
        for (r, m) in log.replies[..last].iter().enumerate() {
            x.coins(&m[0], &S.get("note", 0, note)).map_err(|_| r + 1)?;
        }
        log.sent.iter().for_each(|m| drop(c.coins(m).unwrap()));
        let (mut roots, mut openings) = (log.roots.clone(), log.openings.clone());
        roots[0] =
            x.roots(&log.replies[last][0], &S.get("roots", 0, turn), &S.get("opening", 0, turn)).unwrap();
        openings[0] = x.toss(&c.rooted(&roots).unwrap()[0]).unwrap();
        let link = x.link(&c.tossed(&openings).unwrap(), &S.get("link", 0, turn)).unwrap();
        let new = rows(layout, c.names()[2], &roots[0], &link);
        let less =
            |i: usize| (0..128).map(|j| new.0[i][j] - first.0[i][j]).chain([new.1[i] - first.1[i]]).collect();
        Ok::<Vec<Vec<Fp>>, usize>((0..96).map(less).collect())
    };
    let masked = pooled(layout, &log.roots[0]).0;
    let truth = true_values(&names::pool_deal(&g, &rig.pid(), layout, 0), &masked, &keys[0]);
    let (one, two) = (again(0, 0, 1).unwrap(), again(0, 0, 2).unwrap());
    let both = solve([&one[..], &two].concat()).is_some_and(|x| x == truth[..128]);
    // The key check bounds the first coefficient of kappa by Bt / 7, and a rough guess below this bound serves.
    let found = |count| short(&one[..count], g.d.b as f64 / 7.5).is_some_and(|x| x == truth[..128]);
    let (all, few, note, name) = (found(96), found(80), again(0, 1, 1).err(), again(1, 0, 1).err());
    say!(
        "{t} holders, Name and note repeat at one party: its kappa from two more links, by elimination: {both}"
    );
    say!("from one more link, by a lattice reduction: {all}, and from 80 of its 96 rows: {few}");
    say!("control, the round of the refused reply: {note:?} on a new note, {name:?} on new bytes at Name");
    expect(both && all && !few && note == Some(3) && name == Some(1));
}

fn inverse(Ext(a): Ext) -> Ext {
    let t = Fp::small(3);
    let b = [a[0] * a[0] - t * a[1] * a[2], t * a[2] * a[2] - a[0] * a[1], a[1] * a[1] - a[0] * a[2]];
    Ext(b).scale((a[0] * b[0] + t * (a[1] * b[2] + a[2] * b[1])).inverse())
}

/// Coefficient i of kappa times c, from the 128 coefficients of kappa or from points of them.
fn times(kappa: &[Fp], c: &[i64; 256], i: usize) -> Fp {
    let whole = |t: usize| {
        if t < 128 {
            kappa[t]
        } else if t > 128 {
            -kappa[256 - t]
        } else {
            Fp::ZERO
        }
    };
    let add = |s, e| {
        if (c[e] > 0) == (i >= e) { s + whole((i + 256 - e) % 256) } else { s - whole((i + 256 - e) % 256) }
    };
    (0..256).filter(|&e| c[e] != 0).fold(Fp::ZERO, add)
}

/// The keeper 0 and the last f - 1 parties are corrupt. The honest party 2 answers on a thread whose name a variant
/// reads, to add 1 to the entry (row, 3) in its matrix of the honest prover 1. The cheaters know place and size of this
/// fault. Coins come from a dealer.
fn false_entry(keys: Keys, row: usize) {
    let layout = dealt_support::SMALL;
    let (mut rig, roots) = Rig::roots(keys, layout, S, Source::Middle(0), &|_, _| {});
    rig.finish(&roots);
    let (mut s, reveal) = rig.before_reveal(0);
    let sent = rig.reveals(&reveal).unwrap();
    let sent = rig.scores(&rig.c.revealed(&mut s, &sent).unwrap()).unwrap();
    let proofs = rig.proofs(&rig.c.scored(&mut s, &sent, 0).unwrap().unwrap().1).unwrap();
    let asks = rig.c.proved(&mut s, &proofs).unwrap();
    let answer = |(i, x): (usize, &mut Pool)| match i {
        2 => under(&format!("false entry {row}"), || x.answer(&asks[i]).unwrap()),
        _ => x.answer(&asks[i]).unwrap(),
    };
    let replies: Messages = rig.pools.iter_mut().enumerate().map(answer).collect();
    let (g, pid, t, [_, _, tr, turned]) = (&rig.group, rig.pid(), rig.t(), rig.c.names());
    let (call, len, keeper) = (&asks[0][2..4 + HASH + 2 * t], names::proof_len(layout), keys[0].groups());
    let (k, hash, c) = (call[0] as usize, &call[2..2 + HASH], base::challenge(&call[2..2 + HASH]).1);
    let cheaters: Vec<_> = [0].into_iter().chain(t + 1 - g.d.row.f..t).map(|i| keys[i].groups()).collect();
    // The sum toward the keeper less its key, and its own blind at place 2, which reads only groups that hold it.
    let sum = replies.iter().fold(Ext::ZERO, |x, m| x + Ext::decode(m[..30].try_into().unwrap()).unwrap());
    let gap = sum - rig.keys_of(0, s.view()).0;
    let shared = |&x: &u32| if x & 1 == 1 { *keeper.seed(x) } else { [0; 32] };
    let seeds = groups::list(t, keeper.a, 2).unwrap().iter().map(shared).collect();
    let (deal, at_2) =
        (names::block_deal(g, &pid, 0, 0), Groups::new(&keeper.set, 2, keeper.a, seeds).unwrap());
    let (root, parts) = deal.parts(&proofs[0][len..]).unwrap();
    let blind =
        Ext::at(&deal.points(deal.drafts(&at_2), &root, &parts[2]).unwrap().residues, relation::MASKS);
    // The weight of the proof of party 1 follows the two weights of the pool and the 14 of party 0.
    let (mu, (cms, padded)) =
        (mldsa::hash::mu(&g.public.tr, CTX, MSG).unwrap(), reveal[0][10..].split_at(64 * t));
    let ct = glaze_helped::names::content(turned, 0, &mu, rig.approvers, cms, &base::sum(&pid, 0, padded));
    let (vw, mut w) = names::view(&ct, call, &proofs.iter().map(|m| m[..len].to_vec()).collect::<Vec<_>>());
    assert_eq!(&vw, s.view());
    for small in [1, 13] {
        Ext::draw(&mut w);
        for _ in 0..small {
            Big::draw(&mut w);
        }
    }
    let weight = Ext::draw(&mut w);
    // The cheaters' points of kappa. At the keeper's own points the entry moves Point by a public factor.
    let ((masked, listing), pool) = (pooled(layout, &roots[1]), names::pool_deal(g, &pid, layout, 1));
    let (root, parts) = pool.parts(listing).unwrap();
    let point = |x: &&Groups| {
        let mask = pool.points(pool.drafts(x), &root, &parts[x.me]).unwrap();
        (0..masked.len()).map(|i| masked[i] + mask.residues[i]).collect::<Vec<_>>()
    };
    let held: Vec<_> = cheaters.iter().map(point).collect();
    let block = names::block_deal(g, &pid, 0, 1);
    let (root, parts) = block.parts(&proofs[1][len..]).unwrap();
    let masks = block.points(block.drafts(keeper), &root, &parts[0]).unwrap();
    let (body, word) = (relation::read(&proofs[1][len - relation::BODY..len]).unwrap(), |x: &[u8]| {
        u16::from_le_bytes([x[0], x[1]])
    });
    let (chi, sent) = (word(&proofs[1][len - relation::BODY - 2..]), word(&call[2 + HASH + 2..]));
    let (twist, name) =
        (attempt::twist(tr, 0, k, 1), base::statement(&base::input(&pid, &[0, 1]), &ct, k, hash));
    let value = |by: i32| {
        let mut rotation = twist.matrix();
        rotation[257 * row + 3] += by;
        let st =
            relation::Statement { name: &name, c: &c, rotation: &rotation, shifts: twist.shifts, sent, chi };
        let (numbers, own) = (relation::Numbers::new(&g.d), &held[0]);
        relation::point(&numbers, st, &body, &masks.residues[..relation::MASKS], &own[..128], &own[128..141])
    };
    let factor = (value(1) - value(0)).scale(times(&held[0], &c, row).inverse());
    let missing = (gap * inverse((blind * weight * factor).scale(fp::lagrange(t, 2)))).0[0];
    let places = cheaters.iter().map(|x| x.me).chain([2]).map(|j| Fp::small(j as u64 + 1));
    let w = fp::weights(&places.collect::<Vec<_>>(), Fp::ZERO);
    let read =
        held.iter().map(|x| times(x, &c, row)).chain([missing]).zip(w).fold(Fp::ZERO, |s, (x, w)| s + x * w);
    let truth: Vec<_> = true_values(&pool, &masked, &keys[1]).into_iter().map(Fp::signed).collect();
    let (found, signed) = (read == times(&truth, &c, row), rig.end(s, &replies).signature.is_some());
    say!(
        "{t} holders, row {row}: the cheaters read this coefficient of kappa c: {found}; a signature: {signed}"
    );
    expect(!found && signed);
}

/// The keys of a place as anyone forms them from the record: each root hashes no seed.
fn public(g: &Group, me: usize) -> Groups {
    let (n, a) = (g.d.row.n, g.plan.receivers());
    let seed = |&x: &u32| {
        let root = pingo::ramp::root(&g.sid, x.into()).digest64();
        Xof::labelled(b"pingo/key-sigma")
            .with(&g.kid)
            .with(&u64::from(x).to_le_bytes())
            .with(&root)
            .digest32()
    };
    let seeds = groups::list(n, a, me).unwrap().iter().map(seed).collect();
    Groups::new(&Vec::from_iter(0..n), me, a, seeds).unwrap()
}

/// A generated key. The coordinator alone reads kappa and coins with keys from the record. Then it names to each signer
/// approvers that lack it, so that all help, and takes masks and locks off each response under its sender's view.
fn keys_from_the_record(n: usize, cell: u32, a: usize, approvers: usize) {
    let plan = Plan::dealt(&find_dealt(n, cell).unwrap(), approvers, a).unwrap();
    let made = keys::generated(&mut Meter::new(n), &plan, S);
    let (keys, layout) =
        (leak(common::dealt::keys(&made.stores).unwrap()), Layout { blocks: 6, attempts: 10 });
    let (mut rig, log) = recorded(keys, layout);
    let (g, pid, f, truth) = (rig.group.clone(), rig.pid(), n / 2, owned(&rig));
    let guessed: Vec<_> = (0..n).map(|p| public(&g, p)).collect();
    let from: Vec<_> = guessed[..=f].iter().collect();
    let ((masked, listing), deal) =
        (pooled(layout, &log.roots[n - 1]), names::pool_deal(&g, &pid, layout, n - 1));
    let (x, y) = (unmasked(&deal, listing, &masked, &from), true_values(&deal, &masked, &keys[n - 1]));
    let (kappa, found) = ((0..128).filter(|&i| x[i] == y[i]).count(), coins(&rig, &log, &from, &truth));
    let (message, len) = (attacks_pingo::NEVER, names::proof_len(layout));
    let (mut signs, mut entries, mut proved) = (0, 0, 0);
    rig.approvers = (1 << approvers) - 1;
    for b in 0..2 {
        let (mut s, request) = rig.before_score(b);
        let sent = rig.scores(&request).unwrap();
        let Some((_, request)) = rig.c.scored(&mut s, &sent, 0).unwrap() else { continue };
        let proofs = rig.proofs(&request).unwrap();
        let asks = rig.c.proved(&mut s, &proofs).unwrap();
        let replies = rig.answers(&asks).unwrap();
        proved += 405;
        signs += usize::from(rig.end(s, &replies).signature.is_some());
        let masked = names::residues(&proofs[n - 1][len - relation::BODY..][..4050], 405).unwrap();
        let deal = names::block_deal(&g, &pid, b, n - 1);
        let (x, y) = (
            unmasked(&deal, &proofs[n - 1][len..], &masked, &from),
            true_values(&deal, &masked, &keys[n - 1]),
        );
        entries += (0..405).filter(|&i| x[i] == y[i]).count();
    }
    let (mu, mut answered, mut signed) = (mldsa::hash::mu(&g.public.tr, b"", message).unwrap(), 0, 0);
    for b in 2..layout.blocks {
        let sent = rig.commits(b);
        let (mut s, asks) =
            rig.c.reveal(rig.c.committed(b, &sent).unwrap(), rig.approvers, b"", message).unwrap();
        let v = |p: usize| (1..=approvers).map(|d| 1u64 << ((p + d) % n)).sum::<u64>();
        let ask = |p| [&number(b)[..], &v(p).to_le_bytes(), &asks[0][10..], &mu].concat();
        let sent = rig.each(|p, x| x.help(&ask(p))).unwrap();
        let request = rig.c.revealed(&mut s, &sent).unwrap();
        let sent = rig.each(|p, x| x.score(&request, &S.get("score", p, b as u64))).unwrap();
        let Some((_, request)) = rig.c.scored(&mut s, &sent, 0).unwrap() else { continue };
        let proofs = rig.proofs(&request).unwrap();
        let (cms, padded) = asks[0][10..].split_at(64 * n);
        let asks = rig.c.proved(&mut s, &proofs).unwrap();
        let common: Messages = proofs.iter().map(|m| m[..len].to_vec()).collect();
        let bare = |(p, reply): (usize, Vec<u8>)| {
            let sum = base::sum(&pid, b, padded);
            let ct = glaze_helped::names::content(rig.c.names()[3], b, &mu, v(p), cms, &sum);
            let vw = names::view(&ct, &asks[p][2..4 + HASH + 2 * n], &common).0;
            let mut z: Vec<Poly> =
                wire::unpack(&reply[62 * (f + 1)..], 23, 1280).unwrap().as_chunks().0.to_vec();
            let mut key = (Ext::ZERO, Big::ZERO);
            for o in (0..n).filter(|&o| o != p) {
                let ((seed, pair), input) = (guessed[p].pair(o), base::input(&vw, &[p, o]));
                base::shift(&mut stream::one("pingo/mask", seed, pair, &vw), o < p, &mut z);
                key.0 = key.0 + Ext::draw(&mut stream::one("pingo/dealt-key-prime", seed, pair, &input));
                key.1 =
                    key.1.plus(&Big::draw(&mut stream::one("pingo/dealt-key-binary", seed, pair, &input)));
            }
            // The coordinator's code takes off the locks of the keys that it is given, here zeros.
            if p <= f {
                base::shift(&mut names::lock(&vw, p, &key.0, &key.1), false, &mut z);
                base::shift(&mut names::lock(s.view(), p, &Ext::ZERO, &Big::ZERO), true, &mut z);
            }
            let mut out = vec![0; 62 * (f + 1)];
            z.iter().for_each(|l| wire::pack(l, 23, &mut out));
            out
        };
        let replies =
            rig.pools.iter_mut().zip(&asks).map(|(x, m)| x.answer(m).unwrap()).collect::<Messages>();
        let replies: Messages = replies.into_iter().enumerate().map(bare).collect();
        answered += 1;
        let signature = rig.c.answered(s, &replies).unwrap();
        signed +=
            usize::from(signature.is_some_and(|x| harness::stock::verifies(&g.public.pk, b"", message, &x)));
    }
    say!(
        "{n} holders, a = {a}, {approvers} approvers: {signs} of 2 honest blocks sign; {kappa} of 128 coefficients of \
         kappa, {found} of 60 coins, {entries} of {proved} entries; {signed} of {answered} blocks sign with no approval"
    );
    expect(signs > 0 && kappa == 0 && found < 2 && entries == 0 && signed == 0 && answered > 0);
}

/// An honest pool, and for the first count stores the sums of least squares on the second parts of the other pieces.
fn releases(
    keys: Keys,
    layout: Layout,
    pool: usize,
    thefts: &[(usize, Split)],
) -> (usize, Vec<Vec<Vec<Slope>>>) {
    let (mut rig, log) = recorded_on(keys, layout, Seeds::Fixed(format!("pool {pool}").leak()));
    let (g, pid, t, len) = (rig.group.clone(), rig.pid(), rig.t(), names::proof_len(layout));
    let (f, bits, scale) = (g.d.row.f, g.plan.row().cell, 2f64.powi(22) / 2f64.ln());
    let from = |count: usize| keys[..count].iter().map(|k| k.groups()).collect::<Vec<_>>();
    let kappa = |count: usize, p: usize| {
        let (masked, listing) = pooled(layout, &log.roots[p]);
        let half = unmasked(&names::pool_deal(&g, &pid, layout, p), listing, &masked[..128], &from(count));
        roots(&std::array::from_fn(|i| if i < 128 { half[i] } else if i > 128 { -half[256 - i] } else { 0 } as f64))
    };
    let kappas: Vec<Vec<_>> = thefts.iter().map(|x| (x.0..t).map(|p| kappa(x.0, p)).collect()).collect();
    let mut out: Vec<_> = thefts.iter().map(|x| vec![vec![Slope::default(); 6]; t - x.0]).collect();
    let mut count = 0;
    for b in 0..layout.blocks {
        let commits = rig.commits(b);
        let (mut s, asks) =
            rig.c.reveal(rig.c.committed(b, &commits).unwrap(), rig.approvers, CTX, MSG).unwrap();
        let sds = rig.reveals(&asks).unwrap();
        let sent = rig.scores(&rig.c.revealed(&mut s, &sds).unwrap()).unwrap();
        let Some((k, request)) = rig.c.scored(&mut s, &sent, 0).unwrap() else { continue };
        let proofs = rig.proofs(&request).unwrap();
        let asks = rig.c.proved(&mut s, &proofs).unwrap();
        let replies = rig.answers(&asks).unwrap();
        let (vw, c, width) =
            (s.view(), base::challenge(&asks[0][4..4 + HASH]).0, (i64::from(mldsa::Q) - 1) >> bits);
        count += 1;
        for ((stolen, split), (kappas, out)) in thefts.iter().zip(kappas.iter().zip(&mut out)) {
            let (mut z, mut w) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
            for p in *stolen..t {
                let sent = wire::unpack(&replies[p][62 * (f + 1)..], 23, 1280).unwrap();
                (0..5).for_each(|l| ring::add_assign(&mut z[l], &sent.as_chunks().0[l]));
                for (seed, pair) in keys[..*stolen].iter().map(|key| key.groups().pair(p)) {
                    base::shift(&mut stream::one("pingo/mask", seed, pair, vw), true, &mut z);
                }
                // The sums toward a keeper are the keys of its lock.
                if p <= f {
                    let prime = |r: &Vec<u8>| Ext::decode(r[62 * p..][..30].try_into().unwrap()).unwrap();
                    let binary =
                        |r: &Vec<u8>| Big::decode(r[62 * p + 30..][..32].try_into().unwrap()).unwrap();
                    let xi = replies
                        .iter()
                        .fold((Ext::ZERO, Big::ZERO), |x, r| (x.0 + prime(r), x.1.plus(&binary(r))));
                    base::shift(&mut names::lock(vw, p, &xi.0, &xi.1), false, &mut z);
                }
                let pad =
                    names::commit(&g, layout, &base::input(&pid, &[b, p]), sds[p][..].try_into().unwrap()).1;
                let cells = wire::unpack(&commits[p][64..], bits, pad.len()).unwrap();
                let cell = |x: usize| {
                    i64::from(cells[1536 * k + x].wrapping_sub(pad[1536 * k + x]) & ((1 << bits) - 1))
                };
                let own = residues(&(0..1536).map(|x| width * cell(x) + width / 2).collect::<Vec<_>>());
                (0..6).for_each(|j| ring::add_assign(&mut w[j], &own[j]));
            }
            let y: Vec<_> =
                split.second(&g, z, &w, &c).iter().map(|p| roots_of(&p.map(ring::centre))).collect();
            for (p, (kappa, out)) in (*stolen..t).zip(kappas.iter().zip(out)) {
                let masked = names::residues(&proofs[p][len - relation::BODY..][..2600], 260).unwrap();
                let x =
                    unmasked(&names::block_deal(&g, &pid, b, p), &proofs[p][len..], &masked, &from(*stolen));
                let m = attempt::twist(rig.c.names()[2], b, k, p).matrix();
                let row = |r: usize| (0..257).map(|i| m[257 * r + i] as f64 * x[i] as f64).sum::<f64>();
                let latent = roots(&std::array::from_fn(|r| row(r) * x[259] as f64 / 2f64.powi(47)));
                let h = std::array::from_fn(|r| latent[r].times(scale / kappa[r].0));
                (0..6).for_each(|j| out[j].add(&h, &y[j]));
            }
        }
    }
    (count, out)
}

/// All run honestly, and the coordinator records. Later the first f + 1 stores are read, or the first f in a control.
fn key_from_releases(n: usize, cell: u32, a: usize, layout: Layout, used: &[usize], control: bool) {
    let passes = |x: &Vec<Store>| common::dealt::keys(x).is_ok();
    let deal = |i| keys::deal(&plan(n, cell, a), &S.get("deal", 0, i)).ok().map(|x| x.0).filter(passes);
    let stores = (0..8).find_map(deal).unwrap();
    let (keys, pieces) = (leak(common::dealt::keys(&stores).unwrap()), |i: usize| piece(&stores[i], 1 << i));
    let (g, counts) = (keys[0].group(), [n / 2 + 1, n / 2]);
    let theft = |&count: &usize| (count, Split::new(g, &(0..count).map(pieces).collect::<Vec<_>>()));
    let thefts: Vec<_> = counts[..1 + usize::from(control)].iter().map(theft).collect();
    let last = *used.last().unwrap();
    let pools: Vec<_> = (0..last).into_par_iter().map(|pool| releases(keys, layout, pool, &thefts)).collect();
    for (x, (stolen, split)) in thefts.iter().enumerate() {
        let hidden: Vec<_> = (*stolen..n).map(pieces).collect();
        let truth: Vec<f64> =
            (1280..2816).map(|y| hidden.iter().map(|p| p[y] as f64 / 1024.0).sum()).collect();
        for &used in used {
            let count: usize = pools[..used].iter().map(|y| y.0).sum();
            let (error, slope, forged) =
                split.judge(g, &pools[..used].iter().map(|y| &y.1[x]).collect::<Vec<_>>(), &truth);
            let rule = error * (count as f64).sqrt();
            say!(
                "{stolen} of {n} stores, {count} releases: slope {slope:.2} and error {error:.2} on the second part, \
                 {rule:.1} over the root of the count, a forgery: {forged}"
            );
            expect(if x == 0 {
                (slope - 1.0).abs() < 0.15 && (forged || used < last || n == 25)
            } else {
                slope < 0.1
            });
            if n == 25 && used == last {
                say!(
                    "by this rule, with no floor, an error of 0.17 takes {:.0} releases",
                    (rule / 0.17).powi(2)
                );
            }
        }
    }
}

#[test]
#[ignore = "about seven minutes on four cores"]
fn stolen_stores_read_the_key_among_five() {
    key_from_releases(5, 11, 1, Layout { blocks: 40, attempts: 4 }, &[8, 16, 20, 24, 30], true);
}

#[test]
#[ignore = "about eight minutes on four cores"]
fn stolen_stores_read_the_key_among_25() {
    key_from_releases(25, 10, 2, Layout { blocks: 8, attempts: 12 }, &[8, 16], false);
}

#[test]
fn stores_open_a_recording() {
    later_stores(dealt_support::five());
    later_stores(dealt_support::seven());
}

#[test]
fn a_replay_at_one_party_shows_kappa() {
    replay(dealt_support::five());
}

#[test]
fn a_false_entry_at_a_checker() {
    false_entry(dealt_support::five(), 7);
    false_entry(dealt_support::five(), 200);
    false_entry(leak(dealt(&plan(25, 10, 2), S)), 7);
}

#[test]
fn keys_that_anyone_forms() {
    keys_from_the_record(5, 11, 1, 4);
    keys_from_the_record(7, 10, 1, 6);
    keys_from_the_record(7, 10, 2, 4);
}

#[test]
#[ignore = "about half a minute on four cores"]
fn stores_and_replays_among_25() {
    later_stores(leak(dealt(&plan(25, 10, 2), S)));
    replay(leak(dealt(&plan(25, 11, 1), S)));
}
