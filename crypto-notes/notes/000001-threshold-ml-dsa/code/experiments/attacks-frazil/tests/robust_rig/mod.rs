//! Generated keys of robust Frazil, copies of holders and records of batches.
#![allow(dead_code)]
use crate::common::{self, World};
use frazil_robust::coordinator::{Answer, Turn};
use frazil_robust::{Party, Share};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::keys::{Keys, Long};
use seed_engine::program::members;
use seed_engine::{Set, fq};

/// A set-up with ML-KEM keys and a key generation among 3f + 1 holders. Batches have six attempts on short circuits, and
/// lists three positions.
pub fn made(f: usize) -> World {
    let mut w = World::made(&mut Meter::new(3 * f + 1), f, Long::Aes, Seeds::Fixed("robust")).small(6);
    w.short = true;
    w
}

pub fn gain(key: bool) -> &'static str {
    if key { "key" } else { "no key" }
}

/// A new process on the store of holder j. Its first process took the bytes number 0.
pub fn started(w: &mut World, j: usize, bytes: u64) -> Party {
    let (seeds, all, h) = (w.seeds, common::terms(w.p.f, Long::Aes, w.seeds).0, w.parties[j].inside().0);
    let (share, keys) = (Share::decode(&h.share.encode()).unwrap(), Keys::decode(&h.keys.encode()).unwrap());
    Party::new(share, keys, (&seeds.get("claims", j, 0), &all), &seeds.get("coins", j, bytes)).unwrap()
}

/// An honest batch. It gives the letters to each holder, and shows each holder to seen after its answer.
pub fn recorded(w: &mut World, mut seen: impl FnMut(usize, &mut Party, &[u8])) -> Vec<Vec<Vec<u8>>> {
    let (mut turn, mut all) = (w.coordinator.prepare(w.size, w.short).unwrap(), vec![Vec::new(); w.p.n]);
    loop {
        let (Turn::Send(x) | Turn::Deliver(x)) = &turn else { return all };
        let mut answers = Vec::new();
        for (from, letter) in &x.to {
            let bytes = w.parties[*from].answer(x.number, &mut None, letter).unwrap();
            seen(*from, &mut w.parties[*from], &bytes);
            answers.push(Answer { from: *from, number: x.number, bytes });
            all[*from].push(letter.clone());
        }
        if matches!(turn, Turn::Deliver(_)) {
            return all;
        }
        turn = w.coordinator.round(&answers).unwrap();
    }
}

/// The points of s_1 at holder j in lane s are the first value times s_1 plus the second, which the cheaters form.
pub fn lanes(w: &mut World, j: usize, cheaters: Set) -> Vec<(u32, Vec<u32>)> {
    let lane = |s: usize| {
        let weight = |l| fq::lagrange_at(cheaters | 1 << j, l, s + 1);
        let (over, mut known) = (fq::inverse(weight(j)), vec![0; 1280]);
        for l in members(cheaters) {
            let (by, points) = (ring::mul(over, weight(l)), &w.parties[l].inside().0.share.points().0[s]);
            (0..1280).for_each(|i| known[i] = ring::sub(known[i], ring::mul(by, points[i])));
        }
        (over, known)
    };
    (0..w.p.lanes()).map(lane).collect()
}
