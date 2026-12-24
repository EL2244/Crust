//! The tests of prepare::tests on resharing: all opened values and the new shares against the dealt values.
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::weigh;

use super::*;
use crate::coordinator::{Keying, Turn};
use crate::deal::tests::{as_specified, through};
use crate::prepare::tests::*;
use crate::run::World;

/// The tests in one field, whose names end alike and whose vectors have the number v.
fn opens<F: Scalar, const N: usize>(
    log: &Log,
    group: [&[u8]; 2],
    f: [usize; 2],
    v: usize,
) -> Result<(), &'static str> {
    let (all, at) = (group.concat(), [F::ZERO]);
    let old = |name: &str| read(log, &format!("{name} {v}"), &all, f[0] + 1, &at);
    let new = |name: &str| read(log, &format!("{name} {v}"), &all, f[1] + 1, &at);
    let (plain, masks, key) = (old("plain"), new("kept"), old("share"));
    let (coin, blind) = plain.split_at(N);
    ensure(old("5 0") == coin, "another coin opens")?;
    ensure(
        sum::<F>(log, &format!("4 0 {v}")) == less(&[&key, blind].concat(), &masks),
        "the key opens under other masks",
    )?;
    let fit =
        |values: &[F], blind: &[F]| (Ext::<F, N>::at(blind, 0) + weigh(Ext::at(coin, 0), values, &[])).0;
    let row = |j: usize| Vec::from_iter(log[&(format!("6 0 {v}"), j)].iter().map(|&x| F::reduce(x)));
    let listed = |first: usize, side: usize| {
        through(&group[side][..f[side] + 1], &Vec::from_iter((first..first + f[side] + 1).map(row)), F::ZERO)
    };
    let (own, rest) = masks.split_at(key.len());
    ensure(
        listed(0, 0) == fit(&key, blind) && listed(group[0].len(), 1) == fit(own, rest),
        "a blind hides nothing",
    )?;
    // A new share is the party's point of the mask plus the opened sum.
    let point =
        |name: &str, j: usize| Vec::from_iter(log[&(format!("{name} {v}"), j)].iter().map(|&x| F::reduce(x)));
    let due = |j| less(&point("new", j), &point("kept", j)[..key.len()]) == less(&key, own);
    ensure((group[0].len()..all.len()).all(due), "a new share has another polynomial")
}

/// One run from this set to the committee of the last machines.
fn run(world: &World, on: &Shared, set: &[u8], new: &Committee) -> Log {
    let ((mut desk, task), n, m) = (Keying::reshare(on, set, new).unwrap(), on.committee.n(), new.n());
    RUN.take();
    let start = |(place, i): (usize, usize)| {
        let (kem, seeds) = (world.nodes[i].kem[..].try_into().unwrap(), [[i as u8; 64], [128 + i as u8; 64]]);
        let Some(share) = &world.nodes[i].share else { return Reshare::take(on, new, kem, &task, &seeds) };
        note("share 0", place, &share.mod_p);
        note("share 1", place, &share.mod_q);
        Reshare::give(share, new, kem, &task, &seeds)
    };
    let machines = set.iter().map(|&i| i as usize - 1).chain(n..n + m);
    let (mut parties, first): (Vec<_>, Vec<_>) = machines.enumerate().flat_map(start).unzip();
    let mut messages = Vec::from_iter(first.into_iter().map(Some));
    for round in 1..7 {
        note_sent(round, parties[set.len()].ch.fields(), &messages);
        let Ok(Turn::Reply(reply)) = desk.round(&messages) else { break };
        for (i, party) in parties.iter_mut().enumerate() {
            if round == 2 {
                let landed =
                    Landed::cut(party.ch.fields().to_vec(), &party.ch.group, i, &reply.to(i)).unwrap();
                let [a, b] = [0, 1].map(|n| as_specified(&party.ch, DEALS[n], &landed, n));
                note("plain 0", i, &a.0);
                note("plain 1", i, &a.1);
                note("kept 0", i, &b.0);
                note("kept 1", i, &b.1);
            }
            messages[i] = match party.round(&reply.to(i)) {
                Ok(Step::Send(message) | Step::Done(None, message)) => Some(message),
                Ok(Step::Done(Some(share), message)) => {
                    note("new 0", i, &share.mod_p);
                    note("new 1", i, &share.mod_q);
                    Some(message)
                }
                Err(_) => None,
            };
            // An old party holds no pair key after its last message, and a new one keeps its keys for confirm.
            assert_eq!(
                party.ch.pair_keys.capacity() == 0,
                round >= 5 && i < set.len(),
                "party {i}, reply {round}"
            );
        }
    }
    RUN.take().log
}

fn audit([t, n]: [usize; 2], s: usize, [u, m]: [usize; 2]) -> Result<(), &'static str> {
    let mut world = World::unsealed(n + m, Seeds::Fixed("audit"));
    let (old, new, set) = (world.committee(t, 0, n), world.committee(u, n, m), Vec::from_iter(1..=s as u8));
    let on = world.keygen(&mut Meter::new(n + m), &old, 0).ok().unwrap();
    let (log, turned) =
        (run(&world, &on, &set, &new), turning(0, move |_| s, || run(&world, &on, &set, &new)));
    ["4 0 0", "4 0 1"].into_iter().try_for_each(|name| padded([&log, &turned], name, 0, s))?;
    let (group, f) = ([&set[..], &Vec::from_iter(1..=m as u8)], [old.f(), new.f()]);
    let dealt = |name, f| read(&log, name, &group.concat(), f + 1, &[Fp::ZERO]);
    ensure(distinct(&[dealt("plain 0", f[0]), dealt("kept 0", f[1])].concat()), "a dealt value repeats")?;
    opens::<Fp, RESHARE_D>(&log, group, f, 0)?;
    opens::<Fq, RESHARE_DQ>(&log, group, f, 1)
}

#[test]
fn each_value_has_one_role_from_the_deal_to_the_new_shares() {
    assert_eq!([audit([3, 5], 4, [5, 5]), audit([5, 5], 5, [3, 4])], [Ok(()); 2]);
}
