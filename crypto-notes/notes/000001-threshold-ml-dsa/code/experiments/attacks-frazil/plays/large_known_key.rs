//! A second committee of Frazil for large groups, 5 of 7 at f = 2, with f + 1 cheaters and the coordinator. They end the key
//! generation at rho and t of a key that exists already. Cheaters read and set their own points only. One of them must be
//! among the f + 1 holders that get no slice on the source of rho, which the plan fixes. The file runs under
//! tools/variants.py, which compares the printed lines with variants/large-known-key.out.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "large/plans.rs"]
mod plans;
#[path = "large/rows.rs"]
mod rows;

use common::World;
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::{Abort, dealer, view};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Bit, Data, Held, Planes, Q, Wide};
use large_engine::points;
use plans::at;
use rows::Shape;

const SEEDS: Seeds = Seeds::Fixed("large known key");

/// The values in slot 0 of single wires, from the points of these holders.
fn value<B: Held>(p: &Profile, who: &[usize], x: &[&Data]) -> Planes<B> {
    let all: Vec<_> = x.iter().map(|y| B::view(y).unwrap()).collect();
    let mut known = Planes::<B>::new(all.len() * B::RING.planes(), all[0].count);
    known.data = all.iter().flat_map(|y| y.data.clone()).collect();
    points::map::<B>(&view::nodes::<B>(p, who), &[p.terms.slot::<B>(0)]).times(&known)
}

/// The coordinator sets s_1 = 0, s_2 = t and Gamma = 0 by false slices, moves the source of rho through a cheater that gets
/// no slice for it, and answers Blind with minus the masks that the points of the cheaters give.
fn play(cheaters: &[usize], blind: bool, stored: bool) -> String {
    let p = Profile::row(5, 7, 2).unwrap();
    let target = World::ideal(&p, Seeds::Run(5), (0, 0)).parties[0].group().clone();
    let (keys, holders) = common::recorded(&mut Meter::new(7), &p, SEEDS);
    let new = |j: usize| Keygen::new(&p, &holders, &keys[j], &SEEDS.get("keygen", j, 0)).unwrap();
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..7).map(new).unzip();
    let [mut host, mut ahead] = [0, 1].map(|_| Host::new(&p, &keys[0].name()).unwrap());
    let (all, honest): (Vec<_>, Vec<_>) =
        ((0..7).collect(), (0..7).filter(|j| !cheaters.contains(j)).collect());
    let shape = Shape::of(&plans::first(&p));
    let find = |kind: &str| {
        (0..shape.steps.len())
            .filter(|&i| shape.steps[i].kind == kind && shape.steps[i].ring == 2)
            .map(|i| shape.place(i))
            .collect::<Vec<_>>()
    };
    let (lifts, gate, star) = (find("Lift")[..4].to_vec(), find("Gate")[0], find("Same")[0]);
    let t = seed_engine::wire::take_residues(&target.encode()[165..], 1536).unwrap();
    let s: Vec<_> = [0; 1280].into_iter().chain(t.iter().map(|x| *x as i64)).collect();
    let gamma = dealer::correlation(&s);
    let mut lie = Some(move |round, class, x: &mut Data| {
        let Data::Wide(x) = x else { return };
        let count = x.count;
        if round > 1 && lifts.contains(&(round, class)) {
            (0..x.planes).for_each(|v| x.plane_mut(v)[count / 2..].fill(0));
        } else if (round, class) == gate {
            (0..2816).for_each(|i| Wide::put(x.plane_mut(i / count), i % count, s[i] as u64 + 4));
        } else if (round, class) == star {
            (0..128).for_each(|i| Wide::put(x.plane_mut(0), i, gamma[i].wrapping_neg() as u64));
        }
    });
    for round in 0.. {
        let step = |x: &mut Vec<Keygen>, who: &[usize], replies: &Vec<Vec<u8>>| {
            at(x, who, |j, x| x.step(&keys[j], &replies[j], &SEEDS.get("keys", j, round)))
        };
        let mut first = Vec::new();
        if round < 2 {
            // The cheaters take true replies first, from a second copy of the coordinator's code.
            first = step(&mut parties, cheaters, &ahead.round(&sent).unwrap()).unwrap();
        }
        if round == 1 {
            let own = |&c: &usize| parties[c].first().map(|(run, seed)| run.peek(seed).clone()).unwrap();
            let own: Vec<_> = cheaters.iter().map(own).collect();
            let mut gap = value::<Bit>(&p, cheaters, &own.iter().collect::<Vec<_>>());
            gap.add_scaled(&Planes::decode(&target.pk()[..32], 8, 32, 1).unwrap(), 1);
            let relay = host.relay().unwrap();
            let idle: Vec<_> = (0..3).map(|i| (relay.first_idle() + i) % 7).collect();
            let Some(&c) = idle.iter().find(|j| cheaters.contains(j)) else {
                return "all holders with no slice on the source of rho are honest, and the move has no start".into();
            };
            let rest: Vec<_> = idle.into_iter().filter(|j| *j != c).collect();
            let nodes = [vec![p.terms.slot::<Bit>(0)], view::nodes::<Bit>(&p, &rest)].concat();
            let moved = |j| {
                points::expand::<Bit>(&points::lagrange::<Bit>(&nodes, &[p.terms.point::<Bit>(j)])[..1], 1)
                    .times(&gap)
            };
            cheaters
                .iter()
                .for_each(|&j| parties[j].first().map(|(run, seed)| run.add(seed, &moved(j))).unwrap());
            relay.moved = Some((c, moved(c)));
            relay.lie = Some(Box::new(lie.take().unwrap()));
        }
        if let Some(relay) = host.relay().filter(|_| blind && parties[cheaters[0]].first().is_some()) {
            let own: Vec<_> = cheaters.iter().map(|&c| parties[c].first().unwrap().0.last_masks()).collect();
            let part = |i: usize| own.iter().map(|x| &x[i]).collect::<Vec<_>>();
            let masks = [
                Data::Bit(value::<Bit>(&p, cheaters, &part(0))),
                Data::Wide(value::<Wide>(&p, cheaters, &part(1))),
                Data::Q(value::<Q>(&p, cheaters, &part(2))),
            ];
            relay.blind = parties[cheaters[0]].first().unwrap().0.cancel(&masks);
        }
        let replies = host.round(&sent).unwrap();
        if parties[0].waits_for_end() {
            let tr = [*target.tr()];
            let end =
                |(j, x): (usize, Keygen)| x.finish(&keys[j], &tr[..stored as usize], &replies[j], &[1; 32]);
            let ends: Vec<_> =
                parties.into_iter().enumerate().filter(|x| honest.contains(&x.0)).map(end).collect();
            let same = ends
                .iter()
                .flatten()
                .filter(|x| x.group().pk() == target.pk() && x.group().kid() != target.kid());
            let used = ends.iter().filter(|x| matches!(x, Err(Abort::Used))).count();
            return format!(
                "{} of 4 honest holders store this public key under a new kid, and {used} end with Used",
                same.count()
            );
        }
        match step(&mut parties, if round < 2 { &honest } else { &all }, &replies) {
            Ok(next) => next.into_iter().chain(first).for_each(|(j, x)| sent[j] = x),
            Err(why) => return format!("{why:?} in round {round}"),
        }
    }
    unreachable!()
}

#[test]
fn a_committee_ends_at_a_known_key() {
    for cheaters in [&[0, 1, 2], &[0, 3, 6], &[2, 4, 6], &[0, 1, 5]] {
        println!("play: 5 of 7, f = 2, cheaters {cheaters:?}: {}", play(cheaters, true, false));
    }
    println!("play: the honest holders have stored tr of this key: {}", play(&[0, 3, 6], true, true));
    println!("play: with the true reply to Blind: {}", play(&[0, 3, 6], false, false));
    println!("play: cheaters [0, 3]: {}", play(&[0, 3], true, false));
}
