//! The simulator must make each deviation exactly, and report what happened.

use tf_core::{Gf128, Prg};
use tf_net::adversary::{Attack, Damage, Fault, Log, Run, Sweep, draw, simulate};
use tf_net::{Error, cheat, ensure};

const LENGTHS: [usize; 4] = [16, 16, 40, 16];

fn message(party: usize, step: usize) -> Vec<u8> {
    vec![(16 * party + step + 1) as u8; LENGTHS[step]]
}

/// In each step, each of three parties sends one message to both peers. Returns what arrived, by step.
fn chat(corrupt: &[usize], fault: Fault) -> Run<Vec<Vec<Option<Vec<u8>>>>> {
    simulate(3, &Attack { corrupt: corrupt.to_vec(), fault }, |mut net, probe| {
        let round = |step| {
            probe.step(10 + step);
            let mut own = message(net.me(), step);
            cheat::point("other", &mut [0]);
            cheat::point("value", &mut own);
            net.peers().for_each(|peer| net.send(peer, &own).unwrap());
            net.peers().map(|peer| net.recv(peer, own.len()).ok()).collect()
        };
        (0..LENGTHS.len()).map(round).collect()
    })
}

/// The messages that differ from an honest run's, as receiver, sender, step and contents, and the logged step.
#[expect(clippy::type_complexity)]
fn effect(corrupt: &[usize], fault: Fault) -> (Vec<(usize, usize, usize, Option<Vec<u8>>)>, Option<usize>) {
    let (run, mut changed) = (chat(corrupt, fault), Vec::new());
    assert!(run.honest.iter().map(|entry| entry.0).eq((0..3).filter(|party| !corrupt.contains(party))));
    for (to, steps) in run.honest {
        for (step, received) in steps.into_iter().enumerate() {
            let received = (0..3).filter(|&from| from != to).zip(received);
            let wrong = received.filter(|(from, bytes)| *bytes != Some(message(*from, step)));
            changed.extend(wrong.map(|(from, bytes)| (to, from, step, bytes)));
        }
    }
    assert!(!run.log.deadlock);
    (changed, run.log.fault_step)
}

#[test]
fn an_honest_run_is_logged() {
    assert_eq!(effect(&[], Fault::None), (vec![], None));
    let log = chat(&[], Fault::None).log;
    let mut sent: Vec<_> = log
        .messages
        .iter()
        .map(|sent| (sent.from, sent.slot, sent.step, sent.length, &sent.prefix[..]))
        .collect();
    sent.sort();
    assert_eq!(sent.len(), 24);
    assert_eq!(sent[10], (1, (0, 2), 12, 40, &[19; 32][..]));
    assert_eq!(sent[23], (2, (1, 3), 13, 16, &[36; 16][..]));
    assert_eq!((log.visits.len(), &log.visits[&(2, "value")][..]), (6, &LENGTHS[..]));
}

#[test]
fn wire_faults_change_the_named_messages_only() {
    let damage = |slots: &[_], damage| effect(&[1], Fault::Wire(slots.to_vec(), damage));
    assert_eq!(damage(&[(2, 1)], Damage::Zero), (vec![(2, 1, 1, Some(vec![0; 16]))], Some(11)));
    let both = [0, 2].map(|to| (to, 1, 2, Some(vec![!19; 40])));
    assert_eq!(damage(&[(0, 2), (2, 2)], Damage::Invert), (both.into(), Some(12)));
    assert_eq!(effect(&[1], Fault::Truncate((0, 3))), (vec![(0, 1, 3, None)], Some(13)));
    // The log shows what the protocol meant to send.
    let log = chat(&[1], Fault::Truncate((0, 3))).log;
    assert!(log.messages.iter().all(|sent| sent.length == LENGTHS[sent.slot.1]));
}

#[test]
fn a_replay_repeats_the_latest_message_of_the_same_length() {
    assert_eq!(effect(&[1], Fault::Replay((2, 3))), (vec![(2, 1, 3, Some(message(1, 1)))], Some(13)));
    assert_eq!(effect(&[1], Fault::Replay((0, 1))), (vec![(0, 1, 1, Some(message(1, 0)))], Some(11)));
    assert_eq!(effect(&[1], Fault::Replay((0, 2))), (vec![], None));
}

#[test]
fn a_mirror_returns_the_victims_messages_from_some_point_on() {
    let mirrored = |first| (first..4).map(|step| (2, 1, step, Some(message(2, step)))).collect::<Vec<_>>();
    for first in 0..4 {
        assert_eq!(effect(&[1], Fault::Mirror((2, first))), (mirrored(first), Some(13)));
    }
    // A mirror that changes nothing is no fault.
    let attack = Attack { corrupt: vec![0], fault: Fault::Mirror((1, 0)) };
    assert_eq!(simulate(2, &attack, |mut net, _| net.exchange(&[7]).unwrap()).log.fault_step, None);
}

#[test]
fn a_record_holds_what_arrives() {
    let record = |fault, record| {
        simulate(2, &Attack { corrupt: vec![0], fault }, |mut net, probe| {
            if record {
                probe.record();
            }
            let mut own = [10 + net.me() as u8];
            cheat::point("value", &mut own);
            for message in [&[][..], &own, &own] {
                net.exchange(message).unwrap();
            }
        })
        .log
    };
    let heard = |first, second| {
        format!("msg 0 1 -\nmsg 0 1 {first}\nmsg 0 1 {second}\nmsg 1 0 -\nmsg 1 0 0b\nmsg 1 0 0b\n")
    };
    assert_eq!(record(Fault::Wire(vec![(1, 1)], Damage::Invert), true).transcript(), heard("f5", "0a"));
    assert_eq!(record(Fault::Mirror((1, 2)), true).transcript(), heard("0a", "0b"));
    assert_eq!(record(Fault::Hook("value", 0, Damage::Zero), true).values[&(0, "value")], [[0]]);
    let silent = record(Fault::Mirror((1, 2)), false);
    assert!(silent.wire.is_empty() && silent.values.is_empty());
}

#[test]
fn a_hook_changes_one_visit_of_the_first_corrupt_party() {
    let fault = Fault::Hook("value", 1, Damage::Invert);
    let both = [0, 2].map(|to| (to, 1, 1, Some(vec![!18; 16])));
    assert_eq!(effect(&[1], fault.clone()), (both.into(), Some(11)));
    assert_eq!(effect(&[1, 0], fault), (vec![(2, 1, 1, Some(vec![!18; 16]))], Some(11)));
    assert_eq!(effect(&[1], Fault::Hook("other", 1, Damage::Zero)), (vec![], None));
    assert_eq!(effect(&[1], Fault::Hook("other", 2, Damage::Invert)), (vec![], Some(12)));

    let attack = |site| Attack { corrupt: vec![0, 1], fault: Fault::Hook(site, 0, Damage::Flip(129)) };
    for site in ["words", "elements"] {
        let run = simulate(3, &attack(site), |mut net, _| {
            let (mut words, mut elements) = ([0; 3], [Gf128::ZERO; 2]);
            cheat::point_words("words", &mut words);
            cheat::point_elements("elements", &mut elements);
            net.exchange(&[words[2] as u8, elements[1].to_bytes()[0]]).unwrap()
        });
        let changed = if site == "words" { [2, 0] } else { [0, 2] };
        assert_eq!(run.honest[0].1, [changed, [0; 2], [0; 2]]);
    }
}

#[test]
fn only_corrupt_parties_ignore_their_checks() {
    let run = simulate(4, &Attack { corrupt: vec![3, 1], fault: Fault::None }, |mut net, _| {
        let verdicts = [ensure(true, "passes").is_ok(), ensure(false, "fails").is_ok()];
        net.exchange(&verdicts.map(u8::from)).unwrap()
    });
    assert!(run.honest.iter().all(|(_, all)| *all == [[1, 0], [1, 1], [1, 0], [1, 1]]));
    assert_eq!(Vec::from_iter(run.log.checks), [("fails", 2), ("passes", 0)]);
    assert!(matches!(ensure(false, "outside"), Err(Error::Abort("outside"))));
}

#[test]
fn waiting_parties_are_released() {
    // Everyone waits; a party has left; two wait for each other after the third has left.
    for (awaited, deadlock) in [([1, 2, 0], true), ([0, 0, 0], false), ([0, 2, 1], true)] {
        let run = simulate(3, &Attack::default(), |mut net, _| {
            let peer = awaited[net.me()];
            peer == net.me() || matches!(net.recv(peer, 1), Err(Error::Io(_)))
        });
        assert!(run.honest.iter().all(|entry| entry.1) && run.log.deadlock == deadlock);
    }
    // A chain of messages, in which all parties but one wait at any time.
    let run = simulate(3, &Attack::default(), |mut net, _| {
        let me = net.me();
        (0..300).try_for_each(|turn| match turn % 3 {
            speaker if speaker == me => net.send((me + 1) % 3, &[]),
            speaker if (speaker + 1) % 3 == me => net.recv(speaker, 0).map(drop),
            _ => Ok(()),
        })
    });
    assert!(run.honest.iter().all(|entry| entry.1.is_ok()) && !run.log.deadlock);
}

#[test]
fn only_an_honest_partys_panic_counts() {
    let run = |corrupt| {
        let attack = Attack { corrupt: vec![corrupt], fault: Fault::None };
        std::panic::catch_unwind(|| drop(simulate(2, &attack, |net, _| assert_eq!(net.me(), 0))))
    };
    assert!(run(0).is_err() && run(1).is_ok());
}

#[test]
fn each_damage_does_what_it_says() {
    let apply = |damage: Damage, mut bytes: Vec<u8>| (damage.apply(&mut bytes), bytes);
    assert_eq!(apply(Damage::Flip(10), vec![0xff, 0xff, 0xff]), (true, vec![0xff, 0xfb, 0xff]));
    assert_eq!(apply(Damage::Flip(8 * 7 + 7), vec![0, 0, 0]), (true, vec![0, 0x80, 0]));
    let pair = [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0];
    assert_eq!(apply(Damage::FlipPair(9), vec![0; 12]), (true, pair.into()));
    assert_eq!(apply(Damage::FlipPair(9), vec![5; 8]), (false, vec![5; 8]));
    assert_eq!(apply(Damage::Invert, vec![0x0f, 0xa5]), (true, vec![0xf0, 0x5a]));
    assert_eq!(apply(Damage::Zero, vec![0, 1]), (true, vec![0, 0]));
    assert_eq!(apply(Damage::Zero, vec![0, 0]), (false, vec![0, 0]));
    assert_ne!(apply(Damage::Garbage, vec![0; 16]), apply(Damage::Garbage, vec![0; 16]));
    assert_eq!(apply(Damage::Flip(0), vec![]), (false, vec![]));
}

/// The damages for a string of `length` bytes.
fn assortment(length: usize, coins: &mut Prg) -> [Damage; 7] {
    let (first, second) = (draw(coins), draw(coins));
    assert!(first != second && first.max(second) > 1 << 16);
    use Damage::*;
    [Flip(first), Flip(0), Invert, FlipPair(second), Flip(8 * length - 8), Zero, Garbage]
}

fn faults(corrupt: &[usize], groups: Vec<Vec<Attack>>) -> String {
    assert!(groups.iter().flatten().all(|attack| attack.corrupt == corrupt));
    let faults = groups.into_iter().map(|group| group.into_iter().map(|attack| attack.fault).collect());
    format!("{:?}", faults.collect::<Vec<Vec<_>>>())
}

#[test]
fn every_message_and_every_visit_is_attacked() {
    let (run, corrupt) = (chat(&[], Fault::None), [1, 2]);
    let (mut expected, coins) = (Vec::new(), &mut Prg::new([1; 32]));
    for (step, length) in LENGTHS.into_iter().enumerate() {
        let damages = assortment(length, coins);
        for slot in [(0, step), (2, step)] {
            let [first, rest @ ..] = damages.map(|damage| Fault::Wire(vec![slot], damage));
            let others = [first, Fault::Mirror(slot), Fault::Replay(slot), Fault::Truncate(slot)];
            expected.push([&others[..], &rest].concat());
        }
        expected.push(damages.map(|damage| Fault::Wire(vec![(0, step), (2, step)], damage)).into());
    }
    assert_eq!(faults(&corrupt, run.wire_attacks(&corrupt, &mut Prg::new([1; 32]))), format!("{expected:?}"));

    let visits = [("other", [1; 4]), ("value", LENGTHS)];
    let visits =
        visits.into_iter().flat_map(|(site, lengths)| (0..4).map(move |visit| (site, visit, lengths[visit])));
    let coins = &mut Prg::new([2; 32]);
    let expected = visits.map(|(site, visit, length)| {
        assortment(length, coins).map(|damage| Fault::Hook(site, visit, damage))
    });
    let expected = format!("{:?}", expected.collect::<Vec<_>>());
    assert_eq!(faults(&corrupt, run.hook_attacks(&corrupt, &mut Prg::new([2; 32]))), expected);
}

#[test]
fn only_equal_messages_to_different_peers_are_attacked_together() {
    let sent: [(usize, &[u8]); 5] = [(1, &[0]), (1, &[0]), (2, &[1]), (1, &[1; 33]), (2, &[1; 34])];
    let run = simulate(3, &Attack::default(), |mut net, _| {
        sent.iter()
            .filter(|_| net.me() == 0)
            .collect::<Vec<_>>()
            .iter()
            .try_for_each(|(to, bytes)| net.send(*to, bytes))
    });
    let groups = run.wire_attacks(&[0], &mut Prg::new([1; 32]));
    assert_eq!(groups.iter().map(Vec::len).collect::<Vec<_>>(), [10; 5]);
}

#[test]
fn a_sweep_goes_through_the_groups_pass_by_pass() {
    let mut order = Vec::new();
    let groups = (0..40).map(|group| (0..1 + group % 3).map(|pass| (pass, group)).collect()).collect();
    let sweep = Sweep::run("example", groups, |&(pass, group)| {
        order.push((pass, group));
        Log { checks: [("a", 2 * (pass % 2)), ("b", 0), ("c", pass / 2)].into(), ..Log::default() }
    });
    assert!(order.is_sorted_by_key(|entry| entry.0) && !order.is_sorted());
    assert_eq!((sweep.tried, sweep.caught), (40 + 26 + 13, 26 + 13));
    assert_eq!(Vec::from_iter(sweep.checks), [("a", 26), ("b", 0), ("c", 13)]);
}
