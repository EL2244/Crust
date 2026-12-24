//! Copies of signers of Frazil on a covering: 7 of 9 at degree 3, with two cheaters. All runs are real. Holders 0, 1 and 2
//! lie on a line, so cheaters 0 and 1 hold all seeds of holder 2.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod covering;
#[path = "lists/rig.rs"]
mod rig;

use attacks_frazil::{each, inverse, outcome, solve};
use common::World;
use common::play::Play;
use covering::{Key, SEEDS, gain, rounds};
use frazil::coordinator::entry;
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::sources::{self, Want};
use frazil::{families, view};
use harness::seed::fixed;
use mldsa::Set::MlDsa65;
use mldsa::{Q, ring};
use rig::Event::Pass;
use rig::Gap;
use seed_engine::family::Family;
use seed_engine::keys::{Keys, sets};
use seed_engine::program::members;
use seed_engine::{Set, fq};

const ROW: &str = "7 of 9 at degree 3; where two cheat, they are holders 0 and 1";

fn world(form: Form) -> (Key, World) {
    let key = Key::new(Profile::row(form, 7, 9, 3).unwrap()).unwrap();
    let family = families::covering(&key.p).unwrap();
    let shares = key.shares.iter().map(|x| Share::decode(&x.encode()).unwrap()).collect();
    let keys = key.first.iter().map(|x| Keys::decode_on(&family, &x.encode()).unwrap()).collect();
    (key, World::of(shares, keys, SEEDS, (0, 0)))
}

/// Whether the gaps at holder j give the key, beside the points of three holders in each lane.
fn key_at(w: &World, j: usize, known: &[(usize, Vec<Vec<u32>>)], gaps: &[Gap]) -> bool {
    let lane = |s: usize| {
        let nodes: Vec<_> =
            [Q - 1 - s as u32].into_iter().chain(known.iter().map(|x| x.0 as u32 + 1)).collect();
        let by = |i| ring::mul(view::lane_weight(&w.p, s, j), rig::lagrange(&nodes, i, j as u32 + 1));
        let part = |a: usize| (0..3).fold(0, |v, i| ring::add(v, ring::mul(by(i + 1), known[i].1[s][a])));
        (by(0), (0..1280).map(part).collect::<Vec<_>>())
    };
    let (lanes, mut s): (Vec<_>, Vec<_>) = ((0..4).map(lane).collect(), Vec::new());
    for l in 0..5 {
        let row = |(t, (c, gap)): (usize, &Gap)| {
            let (mut row, mut sum) = (vec![0; 256], gap[64 * l + t]);
            for (lane, a) in (0..4).flat_map(|s| (0..256).map(move |a| (s, a))) {
                let y = rig::times(c, 4 * t + lane, a);
                row[a] = ring::add(row[a], ring::mul(lanes[lane].0, y));
                sum = ring::sub(sum, ring::mul(y, lanes[lane].1[256 * l + a]));
            }
            (row, sum)
        };
        let (m, b) = (0..64).flat_map(|t| gaps.iter().map(move |x| (t, x))).map(row).unzip();
        s.extend(solve(m, b).unwrap_or_default());
    }
    rig::signs(w, &s)
}

/// Whether the sums over the lanes at these holders, with the record of the key generation, fix s_1 at a root of
/// X^256 + 1. The unknowns are the pieces of the mask on the key, and their sum is asked for.
fn fixed_by(p: &Profile, family: &Family, holders: Set, root: u32) -> bool {
    let factor = |j, u: Set| {
        let term = |s| ring::mul(view::lane_weight(p, s, j), fq::phi_at(u, j, s + 1));
        (0..4).fold(0, |v, s| ring::add(ring::mul(v, root), term(s)))
    };
    let mut rows: Vec<Vec<_>> =
        members(holders).into_iter().map(|j| family.sets().iter().map(|u| factor(j, *u)).collect()).collect();
    let mut rest = vec![1; 12];
    while let Some(top) = rows.pop() {
        let Some(c) = top.iter().position(|x| *x != 0) else { continue };
        for row in rows.iter_mut().chain([&mut rest]) {
            let by = ring::mul(row[c], inverse(top[c]));
            (0..12).for_each(|i| row[i] = ring::sub(row[i], ring::mul(by, top[i])));
        }
    }
    rest == [0; 12]
}

/// After a release copies of a signer answer the list alone, on false coins. Each signer has a batch and a release of
/// its own. One resumption gives 64 equations for each polynomial of 256 unknowns, so these solvers need four. Each
/// copy needs the approval again.
#[test]
#[ignore = "over a minute of processor time"]
fn resumptions_read_the_degree() {
    let play = |&form: &Form| {
        let (key, mut w) = world(form);
        let mut gaps = |j| {
            let (r, seen) = rig::until(&mut w, 0b1111111, true);
            (1..=4).map(|n| rig::resume(&mut w, (&r, &seen), (j, &[]), (Pass, n), &mut 0)).collect()
        };
        let gaps: Vec<Vec<_>> = (3..7).map(&mut gaps).collect();
        let own = |j: usize| (j, key.shares[j].points().0.to_vec());
        let formed = |j: usize| (j, (0..4).map(|s| key.points(0b11, j, s)).collect::<Vec<_>>());
        let beside = |third| gain(key_at(&w, 3, &[own(0), own(1), formed(third)], &gaps[0]));
        let alone = |holders: &[usize]| {
            let sums: Vec<_> =
                holders.iter().map(|&j| (j, rig::own_sums(&w.p, &gaps[j - 3]).unwrap())).collect();
            gain(rig::joined(&w.p, &sums).is_some_and(|s| rig::signs(&w, &s)))
        };
        vec![
            format!("{}, four resumptions of each copied signer", rounds(form)),
            format!(
                "  signer 3 beside two cheaters, on the points that they form for holder 2: {}",
                beside(2)
            ),
            format!("  the same on the points that they form for holder 8, off their line: {}", beside(8)),
            format!("  no cheater, signers 3, 4, 5 and 6: {}", alone(&[3, 4, 5, 6])),
            format!("  no cheater, signers 3, 4 and 6, which are no line: {}", alone(&[3, 4, 6])),
        ]
    };
    let mut lines = [vec![ROW.into()], each(&[Form::Three, Form::Two], play).concat()].concat();
    let p = Profile::row(Form::Three, 7, 9, 3).unwrap();
    let family = families::covering(&p).unwrap();
    let count = |size, test: &dyn Fn(Set) -> bool| sets(9, size, 0).into_iter().filter(|s| test(*s)).count();
    let roots = || (0..256).map(|k| fq::power(1753, 2 * k + 1));
    let three = count(3, &|s| roots().any(|root| fixed_by(&p, &family, s, root)));
    let four = count(4, &|s| roots().all(|root| fixed_by(&p, &family, s, root)));
    lines.push(format!("by rank, with no cheater and the record: {three} of 84 triples fix s_1 at some root of X^256 + 1, and {four} of 126 sets of four at all roots"));
    outcome("coverings-resumptions", &lines);
}

/// Two sets of seven share the cheaters, two copied signers and one good signer. A list is refused at its first position
/// and passes at the second. The cheaters show the good signer an accept key for the first, from their seeds, so that it
/// frees the second attempt for a list of the other set. The lists take three rounds, and each needs approvals.
#[test]
#[ignore = "about two minutes"]
fn a_good_signer_on_the_line_of_the_cheaters_guards_nothing() {
    let play = |&(good, copies): &(usize, [usize; 2])| {
        let (key, mut w) = world(Form::Three);
        let shared = 0b11 | 1 << good | 1 << copies[0] | 1 << copies[1];
        let (rest, family) = (members(0b111111111 & !shared), families::covering(&w.p).unwrap());
        let (first, second) = (shared | 1 << rest[0] | 1 << rest[1], shared | 1 << rest[2] | 1 << rest[3]);
        let seeds = Keys::shadow(&family, &[&key.first[0], &key.first[1]], good);
        let mut tries = 0;
        for lists in 1..=40 {
            w.discard();
            let r =
                rig::batch(&mut w, &Order { attempts: 2, kits: 3, coins: 2, short: true, turn: 0 }, 0, None);
            let mut x = Play::fresh(&mut w, first, b"approved", 2);
            let (kit, attempt) = (x.positions[0].1, x.positions[1].0);
            let rid = w.parties[0].kit(&kit).unwrap().0;
            let end = x.round(&mut w).and_then(|_| x.go(&mut w, 2)).and_then(|_| x.go(&mut w, 0));
            let (Ok(()), Some(1)) = (end, x.passed()) else { continue };
            let named = w.coordinator.challenge((&x.mu, &x.shown, &x.first), 1, &attempt);
            let c = mldsa::sample::challenge(MlDsa65, &named[..48]);
            let want =
                |i: usize| Want { block: sources::seed(kit.index, good) + 2 * i, slot: 0, owner: 1 << good };
            let (got, mut accept) = (sources::expand(&seeds, &rid, &[want(0), want(1)], &[]), Vec::new());
            got.own_k[0].plus(&got.own_k[1]).encode(&mut accept);
            let shown = w.parties[good].sign(None, &entry(view::SHOW, &x.coin, &[&[0], &accept]));
            for j in [0, 1, copies[0], copies[1]] {
                w.parties[j] = rig::copy(&w, &r, j, &fixed("resumed", j as u64));
            }
            let (kit, coin) = (w.coordinator.draw(1), w.coordinator.draw(2));
            let again = Play::new(&w, second, b"approved too", coin, &[(attempt, kit)]);
            let shown = if shown.is_ok() { "taken" } else { "refused" };
            let head = format!("good signer {good}, copies of {copies:?}: the showing is {shown}");
            tries += 1;
            match rig::run(&mut w, again) {
                Err(why) => return format!("{head}, and the second list ends with {why:?}"),
                Ok(y) if y.response().is_some() => {
                    let key = rig::divides(
                        &w,
                        (x.opened[1].1.as_ref().unwrap(), &c),
                        (y.response().unwrap(), &y.c),
                    );
                    return format!(
                        "{head}; {} after {tries} second lists and {lists} first ones",
                        gain(key)
                    );
                }
                Ok(_) => {}
            }
        }
        "no list fits".into()
    };
    outcome("coverings-second-set", &[vec![ROW.into()], each(&[(2, [7, 8]), (5, [7, 8])], play)].concat());
}
