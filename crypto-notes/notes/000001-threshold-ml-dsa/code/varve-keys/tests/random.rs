//! Random faults and delays on a log that is not timely: no honest party is named, and no batch shows both
//! seeds and digits.
mod common;
use common::*;
use harness::seed::Seeds;
use std::collections::BTreeMap;
use varve::{Plan, count, log};
use varve_keys::{End, Member, Step};

const OTHER: Plan = Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: false };

fn spoil(d: &mut Draft, how: usize, r: &mut Rng, n: usize) -> bool {
    let s = d.step;
    match how {
        0 => {
            d.body.clear();
            true
        }
        1 if !d.parts.is_empty() => {
            let k = r.below(n - 1);
            if d.parts[k].len() > 4 {
                let l = d.parts[k].len();
                d.parts[k][l - 2] ^= 1;
            }
            true
        }
        1 if s == Step::State as u8 => {
            let k = r.below(n);
            d.body[49 * k] = count::COMPLAINT;
            true
        }
        2 if s == Step::State as u8 => {
            let k = r.below(n);
            d.body[49 * k] = count::NOTHING;
            true
        }
        1 | 2 if s == Step::Gather as u8 && d.body.len() > 60 => {
            if how == 1 {
                bump(&mut d.body[48..], 0)
            } else {
                d.body.truncate(48)
            }
            true
        }
        1 | 2 if s == Step::Join as u8 => {
            d.body = varve::ext::kem_key(&[how as u8; 64]);
            true
        }
        1 | 2 if s == Step::Decide as u8 => {
            if d.body.is_empty() {
                d.body = vec![7; 48]
            } else {
                d.body.clear()
            }
            true
        }
        _ if !d.body.is_empty() => {
            let k = r.below(d.body.len());
            d.body[k] ^= 1;
            true
        }
        _ => false,
    }
}

fn one(n: usize, bad: &[u16], seed: u64, tally: &mut BTreeMap<String, usize>) {
    let world = World::new(n, OTHER, Seeds::Fixed("fuzz"));
    let (table, carries) = prepare(&world, &[]);
    let mut all: Vec<Member> = (1..)
        .zip(carries)
        .map(|(j, c)| Member::new(&world.setup, j, &table, c.unwrap()).ok().unwrap())
        .collect();
    let mut r = Rng(seed * 2654435761 + 88172645463325252);
    let target: Vec<(u8, usize, usize)> =
        bad.iter().map(|_| (17 + r.below(7) as u8, r.below(3), r.below(3))).collect();
    // Each post has its round, its sender, its bytes and a delay for each reader.
    let mut posts: Vec<(usize, u16, Vec<u8>, Vec<usize>)> = Vec::new();
    let mut ends: Vec<Option<End>> = (0..n).map(|_| None).collect();
    let (mut seeds, mut digits) = (false, false);
    for round in 0..60 {
        let mut new = Vec::new();
        for j in 1..=n as u16 {
            let i = j as usize - 1;
            if ends[i].is_some() {
                continue;
            }
            let mut vis: Vec<_> = posts.iter().filter(|p| round - p.0 >= p.3[i]).collect();
            vis.sort_by_key(|p| p.0 + p.3[i]);
            let mut seen = Vec::new();
            for p in vis {
                if let Some((s, part)) = log::cut(&p.2, j) {
                    log::entry(p.1, &p.2[s.from..s.to], &p.2[part.from..part.to], &mut seen);
                }
            }
            let m = &mut all[i];
            if matches!(m.posted().0, Some(Step::Show | Step::Reveal)) {
                ends[i] = m.finish(&world.setup, &seen).ok();
                continue;
            }
            let Ok(reply) = m.round(&world.setup, world.of(j), &seen) else { continue };
            let delay = |r: &mut Rng| {
                (1..=n as u16).map(|k| if k == j { 1 } else { 1 + r.below(5) }).collect::<Vec<_>>()
            };
            let step = reply[4];
            if let Some(b) = bad.iter().position(|&x| x == j) {
                let (ts, how, mode) = target[b];
                if step == ts {
                    let mut d = Draft::of(j, m.posted().1, &reply);
                    if spoil(&mut d, how, &mut r, n) {
                        let other = d.seal(&world);
                        match mode {
                            0 => {
                                let dl = delay(&mut r);
                                new.push((round, j, other, dl));
                                continue;
                            }
                            1 => {
                                let dl = delay(&mut r);
                                new.push((round, j, other, dl));
                            }
                            _ => {
                                // Each reader sees one version alone.
                                let side: Vec<bool> =
                                    (1..=n as u16).map(|k| k != j && r.below(2) == 0).collect();
                                let a = delay(&mut r)
                                    .into_iter()
                                    .zip(&side)
                                    .map(|(d, &s)| if s { d } else { 999 })
                                    .collect();
                                let b = delay(&mut r)
                                    .into_iter()
                                    .zip(&side)
                                    .map(|(d, &s)| if s { 999 } else { d })
                                    .collect();
                                new.push((round, j, other, a));
                                new.push((round, j, reply, b));
                                continue;
                            }
                        }
                    }
                }
            } else {
                seeds |= step == Step::Reveal as u8;
                digits |= step == Step::Digits as u8;
            }
            let dl = delay(&mut r);
            new.push((round, j, reply, dl));
        }
        posts.extend(new);
    }
    assert!(!(seeds && digits), "seeds and digits, seed {seed}");
    let mut xs = Vec::new();
    let mut kinds = Vec::new();
    for j in 1..=n as u16 {
        if bad.contains(&j) {
            continue;
        }
        match &ends[j as usize - 1] {
            Some(End::Void { named, carry, .. }) => {
                assert!(
                    named.iter().all(|x| bad.contains(x)) && carry.faulty().iter().all(|x| bad.contains(x)),
                    "honest named, seed {seed} {target:?} {named:?}"
                );
                let mut x = carry.faulty().to_vec();
                x.sort();
                xs.push(x);
                kinds.push("void");
            }
            Some(End::Keys(..)) => kinds.push("keys"),
            None => kinds.push("wait"),
        }
    }
    kinds.sort();
    kinds.dedup();
    xs.sort();
    xs.dedup();
    let key = format!("{kinds:?} X sets {} unnamed {}", xs.len(), xs.iter().any(|x| x.is_empty()));
    *tally.entry(key).or_default() += 1;
}

#[test]
fn four_parties_with_the_last_corrupt() {
    let mut t = BTreeMap::new();
    for s in 1..=120 {
        one(4, &[4], s, &mut t);
    }
    println!("{t:?}");
}

#[test]
fn four_parties_with_the_first_corrupt() {
    let mut t = BTreeMap::new();
    for s in 1001..=1120 {
        one(4, &[1], s, &mut t);
    }
    println!("{t:?}");
}

#[test]
fn seven_parties_with_two_corrupt() {
    let mut t = BTreeMap::new();
    for s in 1..=30 {
        one(7, &[2, 6], s, &mut t);
    }
    println!("{t:?}");
}
