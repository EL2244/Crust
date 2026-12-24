//! The gate of a resharing (specification, Algorithm 5, steps 3 and 4), with the layer off. All new parties are
//! cheaters, and each target has fewer approvals than a move needs. The coordinator has no key of a holder that did not
//! approve, so it fills this place with copies of another dealer's messages. It reads the term of round 4, and takes
//! off the masks and each pad whose key a cheater holds. variants/gate-*.toml drop the test of the echo, the pad or both.
#[path = "../../../moulin/helped/support/run.rs"]
mod run;

use attacks_moulin_helped::{at_zero, forges, report};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::Fp;
use moulin_core::pack::{Vector, read_values};
use moulin_helped::coordinator::Keying;
use moulin_helped::reshare::Reshare;
use moulin_helped::tags::HELD;
use moulin_majority::Step;
use moulin_majority::channel::{Channel, empty};
use moulin_majority::committee::{Committee, KEY, Shared, Task};
use moulin_majority::coordinator::Turn;
use moulin_majority::deal::Deal;
use moulin_majority::group::position;
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::placed;
use moulin_majority::suite::{D, DQ};
use run::World;

const MASKS: Deal = Deal { kept: true, counts: [HELD[0] + 8 * D, HELD[1] + 8 * DQ] };

type Guess = (u8, [Vec<Fp>; 2]);

/// One move from this set, in which holder absent takes no part. It gives two guesses of the share of each honest
/// dealer, from its term as it is and less the pads that the cheaters know.
fn moved(
    w: &World,
    (on, to): (&Shared, &Committee),
    set: &[u8],
    corrupt: &[u8],
    absent: Option<u8>,
) -> Result<Vec<Guess>, String> {
    let (task, (mut desk, bytes)) =
        (Task::reshare(on, set, to).unwrap(), Keying::reshare(on, set, to).unwrap());
    let (group, n) = (&task.group, on.committee.n());
    let machine = |p: usize| group.point(p) as usize - 1 + if p < set.len() { 0 } else { n };
    let kem = |p: usize| w.nodes[machine(p)].kem[..].try_into().unwrap();
    let seeds = |p: usize| [0, 1].map(|k| w.seeds.get("move", machine(p), 2 * u64::from(set[0]) + k));
    let honest = |p: usize| p < set.len() && !corrupt.contains(&set[p]);
    let gap = absent.map(|i| set.iter().position(|&j| j == i).unwrap());
    let (mut parties, mut wire, mut first) = (Vec::new(), vec![None; group.size()], None);
    for p in (0..group.size()).filter(|&p| Some(p) != gap) {
        let (party, message) = match &w.nodes[machine(p)].share {
            Some(share) => Reshare::give(share, to, kem(p), &bytes, &seeds(p)),
            None => Reshare::take(on, to, kem(p), &bytes, &seeds(p)),
        }
        .unwrap();
        parties.push((p, party));
        wire[p] = Some(message);
    }
    for r in 1..4 {
        if let Some(gap) = gap {
            wire[gap] = wire[0].clone().map(|m| [&[m[0] ^ 1], &m[1..]].concat());
        }
        let Ok(Turn::Reply(reply)) = desk.round(&wire) else { panic!("a reply") };
        for (p, party) in &mut parties {
            wire[*p] = match party.round(&reply.to(*p)) {
                Ok(Step::Send(message) | Step::Done(_, message)) => Some(message),
                Err(abort) if honest(*p) => {
                    return Err(format!("holder {} stops at reply {r} ({abort:?})", set[*p]));
                }
                Err(_) => None,
            };
        }
        first.get_or_insert(reply);
    }
    // The channel of a cheater after round 1.
    let inside = |p: usize| {
        let keys = w.nodes[machine(p)].share.as_ref().map_or(empty(), |share| placed(share, group));
        let [a, b] = seeds(p);
        let (mut ch, greeting, message) =
            Greeting::start(&task, &on.committee, to, p >= set.len(), kem(p), keys, [&a, &b]).unwrap();
        ch.send(message);
        let landed = ch.open(&task, &first.as_ref().unwrap().to(p)).unwrap();
        greeting.finish(&mut ch, &task, &landed).unwrap();
        ch
    };
    let cheats = Vec::from_iter((0..group.size()).filter(|&p| !honest(p)).map(inside));
    let share = |i: usize| {
        let key = |j: usize| match cheats.iter().find(|ch| ch.me == j) {
            Some(ch) => ch.session_keys()[KEY * position(&group.partners(j), i)..][..KEY].to_vec(),
            None => vec![0; KEY],
        };
        let keys = Vec::from_iter(group.partners(i).into_iter().flat_map(key));
        let dealer = Channel::replay(group.clone(), i, &keys);
        let term = read_values::<Fp>(&wire[i].as_ref().unwrap()[..Vector::values(HELD[0]).len()]);
        let mut bare = term.clone();
        cheats.iter().filter(|ch| ch.me < set.len()).for_each(|ch| ch.pad("", 0, &[i, ch.me], &mut bare));
        let (part, over) =
            (MASKS.part(&dealer, &MASKS.send(&dealer).0.0), group.weight::<Fp>(&group.olds(), i).inv());
        (set[i], [term, bare].map(|x| x.iter().zip(part.iter()).map(|(&x, &y)| (x + y) * over).collect()))
    };
    Ok((0..set.len()).filter(|&p| honest(p) && Some(p) != gap).map(share).collect())
}

/// Each set moves toward a target of its own on the last machines.
fn play([t, f, n]: [usize; 3], sets: &[&[u8]], corrupt: &[u8], absent: Option<u8>) -> String {
    let mut w = World::unsealed(n + 4, Seeds::Fixed("gate"));
    let on = w.keygen(&mut Meter::new(n + 4), &w.committee(t, f, 0, n), 0).ok().unwrap();
    let share = |i: u8| &w.nodes[i as usize - 1].share.as_ref().unwrap().mod_p;
    let mut found = Vec::new();
    for (k, set) in sets.iter().enumerate() {
        match moved(&w, (&on, &w.committee(2, 1, n, 3 + k)), set, corrupt, absent) {
            Ok(more) => found.extend(more),
            Err(why) => return why,
        }
    }
    let right = |k: usize| found.iter().filter(|(i, x)| x[k][..] == share(*i)[..]).count();
    let forged = |k: usize| {
        let held =
            corrupt.iter().map(|&c| (c, &share(c)[..])).chain(found.iter().map(|(i, x)| (*i, &x[k][..])));
        let (points, rows): (Vec<u8>, Vec<&[Fp]>) = held.map(|(i, x)| (i, &x[..1_280])).unzip();
        forges(&on, &at_zero(&points, &rows))
    };
    let gain = if forged(0) || forged(1) { "a forgery" } else { "no forgery" };
    format!("{} of {} shares show, {gain}", right(0).max(right(1)), found.len())
}

#[test]
fn a_dealer_is_absent() {
    for (name, shape, sets, corrupt) in [
        (
            "2 of 3, f = 1, holders 1 and 2 approve a target each",
            [2, 1, 3],
            &[&[1, 3][..], &[2, 3]][..],
            &[][..],
        ),
        (
            "3 of 5, f = 2, holder 5 is corrupt, 1 and 2 approve a target each",
            [3, 2, 5],
            &[&[1, 3, 5], &[2, 3, 5]],
            &[5],
        ),
        ("4 of 5, f = 1, holder 5 is corrupt, 1 and 2 approve one target", [4, 1, 5], &[&[1, 2, 3, 5]], &[5]),
    ] {
        let outcome = format!("{name}, 3 is absent: {}", play(shape, sets, corrupt, Some(3)));
        report(&outcome, &format!("{name}, 3 is absent: holder 1 stops at reply 3 (FalseTag)"));
    }
    let name = "an agreed move, 2 of 3, holder 1 beside the corrupt holder 3";
    report(
        &format!("{name}: {}", play([2, 1, 3], &[&[1, 3]], &[3], None)),
        &format!("{name}: 1 of 1 shares show, a forgery"),
    );
    let name = "an agreed move, 2 of 3, holders 1 and 2";
    report(
        &format!("{name}: {}", play([2, 1, 3], &[&[1, 2]], &[], None)),
        &format!("{name}: 0 of 2 shares show, a forgery"),
    );
}
