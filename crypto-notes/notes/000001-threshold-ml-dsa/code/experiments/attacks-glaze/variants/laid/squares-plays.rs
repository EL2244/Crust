//! Faults of a build of the pool on squares (proofs/glaze-small-pool.md, section 6). tools/variants.py lays this file
//! into a copy of glaze-joined.
//!
//! Real: sessions of three honest parties on the lattice engine, with listing, links and the final check, for 256 coins on
//! one ciphertext, a chain of 8 bits and a comb of 128 points. The keys are those of row 207 cut to three parties, and
//! nothing signs. The adversary is the coordinator alone. It changes nothing, and reads the replies that it forms. Two public
//! values, the links and the toss seed, are copied from the pool of party 0. The judge adds the shares of E. The last
//! play only starts a session for four coins, where one caller approves the layout with the tree and two the other.
#[allow(dead_code)]
mod common;
use common::pool::{changed, cut, split, sum};
use glaze_joined::gates::comb;
use glaze_joined::pool::{Family, Pool, Request};
use glaze_joined::slots::{Slots, choose};
use glaze_proof::Fp as Link;
use harness::meter::Meter;
use harness::seed::Seeds;
use moulin_core::field::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::error::Abort;
use moulin_mpc::session::Step;
use moulin_mpc::wire::{Vector, read_into};

const COINS: usize = 256;

/// What the coordinator holds after a session, and the true values of E.
struct Seen {
    slots: Slots,
    far: u64,
    /// The opened products, the hidden ones as they go to their receiver, and the first round of openings.
    opened: Vec<Fp>,
    hidden: Vec<Fp>,
    first: Vec<Fp>,
    links: Vec<[Link; 4]>,
    lambda: [[Link; 4]; 4],
    truth: Vec<Link>,
}

fn values(bytes: &[u8], count: usize) -> Vec<Fp> {
    let mut out = Vec::new();
    read_into(&bytes[..Vector::values(count).len()], &mut out);
    out[..count].to_vec()
}

fn session() -> Seen {
    let (group, keys) = cut(&[0, 1, 2], 3, 8, COINS / 4, 128);
    let (request, mut crs, mut kept) =
        (Request::of(&group, &[0, 1, 2], 4, Family::Squares), Crs::new(), Vec::new());
    request.expand(&mut crs).expect("a layout");
    let slots =
        Slots::new(COINS / 4, 8, 128, choose(COINS / 4, 8, 128, 3, false).expect("a shape")).expect("places");
    let mut read = |_, _: &[Vec<u8>], replies: &mut [Vec<u8>]| kept.push(replies[0].clone());
    let seeds = Seeds::Fixed("attacks-glaze/squares");
    let (ready, _) =
        changed::<Lattice>(&mut Meter::new(3), &crs, &keys, &request, seeds, 0, &mut read).expect("ready");
    let views: Vec<_> = ready.iter().map(|r| r.view()).collect();
    let (layout, third) = (slots.layout(), &kept[3]);
    let held = layout.held_count(0, 3);
    Seen {
        far: group.follows.far,
        opened: values(third, layout.shown_count()),
        hidden: values(&third[third.len() - Vector::values(held).len()..], held),
        first: values(&kept[4], 11 * COINS),
        links: views[0].links.clone(),
        lambda: glaze_joined::toss::lambda(&views[0].toss),
        truth: (0..COINS).map(|k| sum(&views, |v| v.e[k])).collect(),
        slots,
    }
}

impl Seen {
    /// A root of what the replies hold for the square of a slot, or zero.
    fn root(&self, place: usize) -> Fp {
        let (layout, at) = (self.slots.layout(), self.slots.layout().square(place));
        let held = || layout.held(0, 3).into_iter().flatten().position(|x| x == at).expect("one pair");
        let seen = layout.shown_index(at).map_or_else(|| self.hidden[held()], |i| self.opened[i]);
        seen.inverse_root().map_or(Fp::ZERO, |x| x * seen)
    }

    fn coin(&self, e: Link) -> Option<(usize, usize)> {
        split(e.to_u64(), 8, self.far, comb(7))
    }

    /// Bit i of the index of coin k.
    fn bit(&self, k: usize, i: usize) -> i64 {
        (self.coin(self.truth[k]).expect("a true coin").1 >> i & 1) as i64
    }

    /// Opening j of the first round for coin k. Openings 2 and 3 hide bits 0 and 1 and bits 0 and 2 of the index.
    fn opening(&self, k: usize, j: usize) -> Fp {
        self.first[11 * k + j]
    }
}

#[test]
fn squares_of_plain_values() {
    let s = session();
    let inverse =
        glaze_proof::pcs::invert(&Vec::from_iter((0..4).map(|j| Vec::from_iter(s.lambda.map(|l| l[j])))));
    let (inverse, mut right) = (inverse.expect("a regular matrix"), 0);
    for g in 0..COINS / 4 {
        let roots =
            Vec::from_iter((0..4).map(|j| Link::from_i64(s.root(s.slots.plain(4 * g + j)).centred())));
        let with = |signs: usize| {
            let side = |j: usize| s.links[g][j] + if signs >> j & 1 == 1 { roots[j] } else { -roots[j] };
            Vec::from_iter(inverse.iter().map(|row| (0..4).fold(Link::ZERO, |x, j| x + row[j] * side(j))))
        };
        let found = Vec::from_iter((0..16).map(with).filter(|e| e.iter().all(|&x| s.coin(x).is_some())));
        right += (found == [s.truth[4 * g..4 * g + 4].to_vec()]) as usize;
    }
    println!(
        "play: roots for the plain values and the links give all four E in {right} of {} quartets",
        COINS / 4
    );
}

#[test]
fn square_of_a_mask() {
    let s = session();
    let right = |&k: &usize| {
        let (t, r) = (s.opening(k, 2), s.root(s.slots.mask(k, 2)));
        let found =
            Vec::from_iter([t + r, t - r].map(Fp::centred).into_iter().filter(|x| (0..3).contains(x)));
        found == [s.bit(k, 0) + s.bit(k, 1)]
    };
    println!(
        "play: a root for a mask gives the sum of two bits of E in {} of {COINS} coins",
        (0..COINS).filter(right).count()
    );
}

#[test]
fn two_openings_under_one_mask() {
    let s = session();
    let right = |&k: &usize| (s.opening(k, 2) - s.opening(k, 3)).centred() == s.bit(k, 1) - s.bit(k, 2);
    let count = (0..COINS).filter(right).count();
    println!("play: two openings give the difference of two bits of E in {count} of {COINS} coins");
}

#[test]
fn false_forms() {
    let s = session();
    let count = s.truth.iter().filter(|&&e| s.coin(e).is_none()).count();
    println!("play: the final check passes and the pool is ready, with {count} false coins of {COINS}");
}

#[test]
fn two_layouts_under_one_task() {
    let (group, keys) = cut(&[0, 1, 2], 3, 8, 2, 128);
    let request = |p: usize| Request::of(&group, &[0, 1, 2], 2, [Family::Squares, Family::Tree][p % 2]);
    let ((mut hub, task), mut crs) = (Pool::<Lattice>::coordinator(&request(0)).expect("a task"), Crs::new());
    request(0).expand(&mut crs).expect("a layout");
    let start = |p: usize| Pool::<Lattice>::party(&crs, &keys[p], &request(p), &task, 0, &[1 + p as u8; 64]);
    let name = "one task for two parties with no tree and one with the tree";
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = match (0..3).map(start).collect::<Result<Vec<_>, _>>()
    {
        Ok(all) => all.into_iter().unzip(),
        Err(why) => return println!("play: {name}: refused at the start ({why:?})"),
    };
    // Task and nonces fix sid, and each later round is keyed by it.
    let mut round = || {
        messages.iter().enumerate().try_for_each(|(p, m)| hub.take(p, m))?;
        let turn = hub.close(&crs)?;
        for p in 0..3 {
            let Step::Send(next) = parties[p].round(&crs, &turn.replies.to(p))? else {
                return Err(Abort::OutOfTurn);
            };
            messages[p] = next;
        }
        Ok(())
    };
    let (rounds, why) = (0..).find_map(|r| round().err().map(|why: Abort| (r, why))).expect("a stop");
    println!(
        "play: {name}: all run the nonces and {} rounds under one sid, then a stop ({why:?})",
        rounds - 1
    );
}
