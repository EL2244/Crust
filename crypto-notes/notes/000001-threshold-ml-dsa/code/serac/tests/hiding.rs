//! Pads, hand pads, wraps, blinds and the digest of the view hide what they cover, and each twin reads it without them.
mod common;

use common::World;
use common::hand::*;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::fq::{self, F};
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::prime::{self, P, Six};
use seed_engine::small::Small;
use seed_engine::{hash, wire};
use serac::answer::OPEN;
use serac::coordinator::{Turn, Want};
use serac::deposits::{Both, Places};
use serac::items::Kit;
use serac::profile::Profile;
use serac::view::FIRST;
use serac::{Approval, kits, rule};
use std::cell::RefCell;
use std::rc::Rc;

const SLOTS: (usize, usize, usize) = (3, 4, 1);
const ALONE: (usize, usize, usize) = (2, 3, 1);
/// On slots, with one cheater and with two.
const TWO_SIZES: [(usize, usize, usize); 2] = [SLOTS, (5, 7, 2)];

type Lie = fn(usize, &mut [u8]);

fn move_d(step: usize, reply: &mut [u8], by: u64) {
    if step == 2 {
        let (at, mut out) = (reply.len() - 7, Vec::new());
        wire::put_wide(&mut out, &[prime::add(prime::take(&reply[at..], 1).unwrap()[0], by)], 49);
        reply[at..].copy_from_slice(&out);
    }
}

const TOP: Lie = |step, reply| reply[100] ^= (step == 0) as u8;
const LOW: Lie = |step, reply| reply[0] ^= (step == 1) as u8;
const NEAR_D: Lie = |step, reply| move_d(step, reply, 1);
const FAR_D: Lie = |step, reply| move_d(step, reply, P / 2);

/// The messages of the last signer in each step, up to the end of the first release.
fn messages(cell: (usize, usize, usize), without: u64) -> Vec<(usize, Vec<u8>)> {
    let (mut w, mut out) = (world(cell, "bare", without), Vec::new());
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    while out.last().is_none_or(|x: &(usize, _)| x.0 < 3 + (cell == ALONE) as usize) {
        let Turn::Send(entries) = turn else {
            w.fill(&mut Meter::new(cell.1), Want::Attempts, SIZES).unwrap();
            turn = w.coordinator.resume().unwrap();
            continue;
        };
        let (step, sent) = (w.coordinator.current().unwrap().1, answers(&mut w, b"m", &entries).unwrap());
        turn = w.coordinator.round(&sent).unwrap();
        out.push((step, sent[cell.0 - 1].clone()));
    }
    out
}

fn apart(a: &[u8], b: &[u8], sizes: &[usize]) -> bool {
    let (mut at, mut good) = (0, a.len() == b.len() && sizes.iter().sum::<usize>() == a.len());
    for &len in sizes {
        good &= 2 * (at..at + len).filter(|&i| a[i] == b[i]).count() < len;
        at += len;
    }
    good
}

/// Pads change no sum, so both runs take one path.
#[test]
fn pads_cover_each_part_of_each_message() {
    for cell in [SLOTS, ALONE] {
        let (padded, bare) = (messages(cell, 0), messages(cell, rule::PADS));
        assert_eq!(padded.len(), bare.len());
        for ((step, a), (_, b)) in padded.iter().zip(&bare) {
            let sizes = match (cell, step) {
                (_, 0 | 1) => vec![a.len()],
                (SLOTS, 2) => vec![a.len() - 7, 7],
                (SLOTS, _) => vec![32, 32, 37, 32, 32, 37, 32, 32, 3680],
                (_, 2) => vec![a.len() - 71, 7, 32, 32],
                (_, 3) => vec![37, 32],
                _ => vec![37, 37, 32, 32, 3680],
            };
            assert!(apart(a, b, &sizes), "{cell:?}, step {step}");
        }
    }
}

#[test]
fn a_bare_top_shows_points_of_w() {
    for without in [0, rule::PADS] {
        let mut w = world(ALONE, "top", without);
        let entries = until(&mut w, b"m", 0).unwrap();
        let (e, j, of) = (w.terms.small(), w.signers[1], w.coordinator.current().unwrap().0);
        let (sent, mut want) = (answers(&mut w, b"m", &entries).unwrap(), Vec::new());
        for digit in &w.parties[j].attempt(of).unwrap().0.w {
            let mut term = vec![0; digit.len()];
            e.add_scaled(&mut term, digit, 24, e.lagrange(set(&w.signers), j));
            wire::put_bits(&mut want, &term[..24], 1536);
        }
        assert_eq!(sent[1] == want, without != 0);
    }
}

#[test]
fn bare_terms_of_two_among_three_signers_give_d() {
    for without in [0, rule::PADS] {
        let mut w = world(SLOTS, "mask", without);
        let entries = until(&mut w, b"m", 2).unwrap();
        let (sent, all) = (answers(&mut w, b"m", &entries).unwrap(), set(&w.signers));
        let term = |i: usize| prime::take(&sent[i][sent[i].len() - 7..], 1).unwrap()[0];
        let part = |i: usize| {
            let point = prime::mul(term(i), prime::inverse(prime::lagrange(all, w.signers[i])));
            prime::mul(point, prime::lagrange(set(&w.signers[..2]), w.signers[i]))
        };
        let d = prime::add(term(0), prime::add(term(1), term(2)));
        assert_eq!(prime::add(part(0), part(1)) == d, without != 0);
    }
}

#[test]
fn a_bare_response_shows_whatever_the_test_says() {
    for without in [0, rule::PADS] {
        let mut w = world(SLOTS, "response", without);
        w.coordinator.lie = Some(FAR_D);
        let entries = until(&mut w, b"m", 3).unwrap();
        let ((of, mut c), j) = (w.coordinator.current().map(|x| (x.0, x.3.c)).unwrap(), w.signers[2]);
        let (mut z, weight) =
            (w.parties[j].attempt(of).unwrap().0.y.clone(), fq::lagrange(set(&w.signers), j));
        ring::ntt(&mut c);
        let s1 = w.parties[j].secrets().0.points().0.iter().flat_map(|p| ring::multiply_out(&c, p));
        z.iter_mut().zip(s1).for_each(|(z, x)| *z = ring::add(*z, ring::mul(weight, x)));
        let sent = answers(&mut w, b"m", &entries).unwrap();
        let shown = wire::take_residues(&sent[2][2 * (FIRST + 32)..], 1280).unwrap();
        assert_eq!(shown == z, without != 0);
    }
}

/// The point of 1 + b(D).
fn refusal(kit: &Kit, d: u64) -> u8 {
    (0..64).filter(|a| (kits::verdict(d) ^ 1) >> a & 1 == 1).fold(0, |x, a| x ^ kit.products[a])
}

/// The weights at x of the points xs.
fn weights(e: Small, xs: [u8; 3], x: u8) -> [u8; 3] {
    let part = |i: usize, m: usize| e.mul(x ^ xs[m], e.inverse(xs[i] ^ xs[m]));
    [0, 1, 2].map(|i| e.mul(part(i, (i + 1) % 3), part(i, (i + 2) % 3)))
}

/// Keepers 2 and 3 cheat. The last values of signers 5 and 6 toward keeper 2 fit one blind for one verdict alone.
#[test]
fn bare_last_values_show_the_verdict_on_a_false_d() {
    for without in [0, rule::PADS] {
        let (mut w, mut seen) = (world((5, 7, 2), "last", without), [0; 2]);
        let (e, all, kid) = (w.terms.small(), set(&w.signers), w.parties[0].group().kid);
        for run in 0..8 {
            w.coordinator.lie = Some([NEAR_D, FAR_D][run % 2]);
            let entries = until(&mut w, b"m", 3).unwrap();
            let (of, view, d) = w.coordinator.current().map(|x| (x.0, x.2, x.3.d)).unwrap();
            let kit = |j: usize| w.parties[j].attempt(of).unwrap().1.unwrap().0;
            let (slot, points) = (kit(2).slot, [2, 3, 4].map(|j| refusal(kit(j), d)));
            let at = w.terms.slot(slot);
            let truth = (0..3).fold(0, |x, i| x ^ e.mul(weights(e, [3, 4, 5], at)[i], points[i]));
            let sent = answers(&mut w, b"m", &entries).unwrap();
            let product = |j: usize| {
                let mut x = K::decode(&sent[j - 2][3 * FIRST..]);
                for l in [2, 3].into_iter().filter(|_| without == 0) {
                    let mut key = [0; 32];
                    w.parties[l].secrets().1.pair(j, "serac/layer", &[&kid], &mut key);
                    let mut s = hash::prf(&key, "serac/release-pad", &[&kid, &view, &[0, l as u8, j as u8]]);
                    let _ = (K::draw(&mut s), F::draw(&mut s), Six::draw(&mut s));
                    x = x.plus(&K::draw(&mut s));
                }
                // Keeper 2 knows all pieces of its key, and so all points.
                let key = w.parties[j].release_points(all, &view, slot)[0].0;
                x = x.plus(&key.times(&K::embed(e, e.lagrange(all, j))));
                x.times(&K::embed(e, e.inverse(e.lagrange_at(all, j, at))))
            };
            let blind = [2, 3].map(|l| w.parties[l].release_points(all, &view, slot)[0].1);
            for guess in [0, 1] {
                let wire = |j: u8| {
                    let by = weights(e, [at, 3, 4], j + 1);
                    e.mul(by[0], guess) ^ e.mul(by[1], points[0]) ^ e.mul(by[2], points[1])
                };
                let over = |j: u8| product(j as usize).times(&K::embed(e, e.inverse(wire(j))));
                let by = weights(e, [3, 4, 6], 7).map(|x| K::embed(e, x));
                let fits = K::dot(&by, &[blind[0], blind[1], over(5)]) == over(6);
                seen[(guess == truth) as usize] += (fits && wire(5) != 0 && wire(6) != 0) as u32;
            }
        }
        assert!(seen[0] == 0 && if without == 0 { seen[1] == 0 } else { seen[1] > 4 }, "{seen:?}");
    }
}

/// What helper 0 deposits for a pool of two kits and for a nonce.
fn deposits(without: u64) -> (World, Vec<Vec<u8>>) {
    let mut w = World::dealt(&Profile::row(2, 3, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("hands"));
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    let made = [(Want::Kits, 2), (Want::Nonces, 1)].map(|(want, count)| {
        let (last, mut m) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3));
        let seen = last.clone();
        m.tamper(move |hop, bytes| {
            if hop.party == 0 && hop.from_party {
                seen.replace(bytes.clone());
            }
            Some(bytes)
        });
        w.batch(&mut m, want, count).unwrap();
        last.take()
    });
    (w, made.to_vec())
}

#[test]
fn the_quotient_of_two_bare_deposits_gives_gamma() {
    let ((w, padded), (_, bare)) = (deposits(0), deposits(rule::HANDS));
    assert!(apart(&padded[0], &bare[0], &[4741, 32, 37, 74, 2016, 64, 37, 74, 2016, 64]));
    assert!(apart(&padded[1], &bare[1], &[9408]));
    let gamma = key(&w).gamma;
    let (name, kid) = (w.coordinator.free(0).1[0].batch, w.parties[0].group().kid);
    for (sent, off, shows) in [(&padded[0], &[1][..], 0), (&padded[0], &[1, 2], 128), (&bare[0], &[], 128)] {
        // Signer 1 cheats, takes its own pad off, and joins its points to those of the helper.
        let mut pool = Both::zeros(Places::Pool.sizes(2));
        pool.add(&sent[..Places::Pool.bytes(2)]).unwrap();
        for &signer in off {
            let mut layer = [0; 32];
            w.parties[signer].secrets().1.pair(0, "serac/layer", &[&kid], &mut layer);
            let parts: [&[u8]; 3] = [&name, &[0; 64], &[0, signer as u8, 0, 0, 0]];
            let mut pads = hash::prf(&layer, "serac/hand-p", &parts);
            pool.p.iter_mut().for_each(|x| *x = x.minus(&Six::draw(&mut pads)));
        }
        let over = prime::mul(prime::inverse(pool.p[128].0[0]), prime::lagrange(3, 0));
        let own = |i: usize| prime::mul(w.parties[1].secrets().0.points().3[i], prime::lagrange(3, 1));
        let found = (0..128).filter(|&i| prime::add(prime::mul(pool.p[i].0[0], over), own(i)) == gamma[i]);
        assert_eq!(found.count(), shows);
    }
}

/// All signers but one cheat, and each is the honest one in turn. tests/once.rs shows which keys the wrap reads.
#[test]
fn with_no_wrap_answer_shows_the_verdict_on_a_false_d() {
    for (cell, count) in [(ALONE, 8), ((3, 5, 2), 6)] {
        let seen = [0, rule::WRAP].map(|without| {
            let (mut w, mut shown) = (world(cell, "answer", without), 0);
            let signers = w.signers.clone();
            w.coordinator.lie = Some(NEAR_D);
            for good in signers.iter().cycle().take(count) {
                for j in &signers {
                    w.parties[*j].leave_out(if j == good { without } else { rule::WRAP });
                }
                let entries = until(&mut w, b"m", 4).unwrap();
                let reply = &entries[0][entries[0].len() - 10 - OPEN..][..OPEN];
                let view = hash::digest("serac/opened", &[&w.coordinator.current().unwrap().2, reply]);
                let sent = answers(&mut w, b"m", &entries).unwrap();
                for (i, &j) in signers.iter().enumerate().filter(|x| x.1 != good) {
                    let (start, at) = (w.coordinator.kit_sums().unwrap().k[63 + i], 37 * cell.0 + 32 * i);
                    let sum = sent.iter().fold(start, |s, m| s.plus(&K::decode(&m[at..])));
                    let mut key = hash::prf(w.parties[j].own(), "serac/key-k", &[&view, &[j as u8]]);
                    shown += (sum == K::draw(&mut key)) as u32;
                }
            }
            shown
        });
        assert!(seen[0] == 0 && seen[1] > 4, "{cell:?}: {seen:?}");
    }
}

/// A keeper that cheats takes blind times wire off the sum toward it, and so off the sum toward another keeper.
#[test]
fn one_blind_for_two_keepers_gives_the_key_of_the_honest_one() {
    let gap = |part: usize, a: &[u8], b: &[u8]| {
        let mut out = Vec::new();
        match part {
            1 => wire::put_f(&mut out, &wire::take_f(a).unwrap().minus(&wire::take_f(b).unwrap())),
            2 => Six::decode(a).unwrap().minus(&Six::decode(b).unwrap()).encode(&mut out),
            _ => K::decode(a).plus(&K::decode(b)).encode(&mut out),
        }
        out
    };
    for (part, lie) in [TOP, LOW, NEAR_D, FAR_D].into_iter().enumerate() {
        for (cell, without) in TWO_SIZES.into_iter().flat_map(|c| [(c, 0), (c, rule::BLINDS)]) {
            let mut w = world(cell, "blinds", without | rule::WRAP);
            w.coordinator.lie = Some(lie);
            let entries = until(&mut w, b"m", 3).unwrap();
            let (of, view) = w.coordinator.current().map(|x| (x.0, x.2)).unwrap();
            let slot = w.parties[w.signers[0]].attempt(of).unwrap().1.unwrap().0.slot;
            let (sent, len) = (answers(&mut w, b"m", &entries).unwrap(), [32, 32, 37, 32][part]);
            // The key less the sum, toward keeper i.
            let rest = |i: usize| {
                let keys = w.parties[w.signers[i]].release_bytes(set(&w.signers), &view, slot);
                let at = if part < 3 { FIRST * i + 32 * part } else { (cell.2 + 1) * FIRST + 32 * i };
                let key = keys[[0, 32, 64, FIRST][part]..][..len].to_vec();
                sent.iter().fold(key, |x, m| gap(part, &x, &m[at..at + len]))
            };
            for (i, l) in (1..=cell.2).flat_map(|i| (0..i).map(move |l| (i, l))) {
                assert!(rest(l) != vec![0; len] && (rest(i) == rest(l)) == (without != 0), "wire {part}");
            }
        }
    }
}

#[test]
fn a_split_message_opens_no_top() {
    for cell in TWO_SIZES {
        let top = |without, other: &[u8]| {
            let mut w = world(cell, "messages", without);
            let (entries, signers) = (until(&mut w, b"m", 0).unwrap(), w.signers.clone());
            let under = |m| Approval::new(w.parties[0].group(), set(&signers), b"", m).unwrap();
            let approvals = [under(other), under(b"m")];
            let sign = |i: usize| w.parties[signers[i]].sign(&approvals[i.min(1)], &entries[i]).unwrap();
            let sent: Vec<_> = (0..cell.0).map(sign).collect();
            w.coordinator.leave_out(without | rule::CLOSE);
            w.coordinator.round(&sent).unwrap();
            w.coordinator.current().unwrap().3.top.clone()
        };
        let truth = top(0, b"m");
        assert!(top(rule::MESSAGE, b"n") == truth);
        assert!(top(0, b"n").iter().zip(&truth).filter(|(a, b)| a != b).count() > 60);
    }
}

#[test]
fn a_split_kit_opens_no_stage() {
    for cell in TWO_SIZES {
        let low = |without, split| {
            let mut w = world(cell, "kits", without);
            let (mut entries, spare) = (until(&mut w, b"m", 2).unwrap(), w.coordinator.free(0).1[0]);
            let at = entries[0].len() - 2;
            if split {
                entries[0][at..].copy_from_slice(&(spare.index as u16).to_le_bytes());
            }
            let sent = answers(&mut w, b"m", &entries).unwrap();
            w.coordinator.leave_out(without | rule::CLOSE);
            w.coordinator.round(&sent).unwrap();
            w.coordinator.current().map(|x| (x.3.low[768..].to_vec(), x.3.d)).unwrap()
        };
        let (truth, mixed) = (low(0, false), low(rule::KIT_NAME, true));
        assert!(mixed.0 == truth.0 && mixed.1 != truth.1);
        // The first signer opens f + 1 of the 2f + 1 blocks.
        let moved = low(0, true).0.iter().zip(&truth.0).filter(|(a, b)| a != b).count();
        assert!(moved > 768 * (cell.2 + 1) / cell.0 - 12);
    }
}
