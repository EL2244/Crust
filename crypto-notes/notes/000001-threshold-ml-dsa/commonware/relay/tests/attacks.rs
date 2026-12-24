//! Scripted cheaters against true relays with a toy engine. Validator 0 is the one that lacks certificates.

mod net;

use bytes::Bytes;
use chain_relay::{
    Settings,
    core::Peer,
    wire::{Kind, Message, Slot},
};
use net::*;
use std::collections::BTreeMap;

fn split(n: usize) -> (usize, usize, Vec<Peer>, Vec<Peer>) {
    let f = (n - 1) / 3;
    (f, n - f, (0..(n - f) as Peer).collect(), ((n - f) as Peer..n as Peer).collect())
}

/// The wait that these schedules must stay under: one pull and f / 2 + 5 timeouts. No theorem gives it.
fn bound(f: usize) -> u64 {
    150 + 25 + 100 + (f as u64).div_ceil(2) * 200 + 5 * 200 + f as u64 * 5
}

/// Lists of all cheaters and f + 1 honest validators, another one at each holder.
fn signers(holder: Peer, f: usize, honest: &[Peer], cheaters: &[Peer]) -> Vec<u32> {
    let others = honest.len() as u32 - 1;
    let own = (0..(honest.len() - f) as u32).map(|k| 1 + (holder - 1 + k) % others);
    cheaters.iter().copied().chain(own).collect()
}

/// Honest holders have failed while links were bad. Then cheaters announce four slots falsely, and let each
/// finalization form just before the search for the slot below would have passed them.
fn late_finalizations(n: usize) -> u64 {
    let (f, t, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings { keep: ms(bound(f)), ..Settings::default() }, 1);
    net.free = true;
    let quorum: Vec<u32> = honest[1..].iter().chain(&cheaters[..1]).copied().collect();
    let hold = |net: &mut Net, kind, view, at: u64, lie: bool| {
        let true_subject = subject(kind, view, 7);
        for holder in &honest[1..] {
            net.at(at, Ev::Vote(0, *holder, vote(&true_subject, *holder, 0)));
            net.at(at, Ev::Engine(*holder, list(n, &true_subject, &quorum)));
        }
        let (other, all): (_, Vec<u32>) = (subject(kind, view, 8), (0..t as u32).collect());
        for cheater in cheaters.iter().filter(|_| lie) {
            net.at(at + 50, Ev::Cert(0, *cheater, false_announce(n, &other, &all, *cheater)));
        }
    };
    (1..=3).for_each(|view| hold(&mut net, Kind::Finalize, view, view * 3000, false));
    net.lossy_until = 12_000;
    net.at(12_000, Ev::Cert(0, cheaters[0], list(n, &subject(Kind::Finalize, 4, 7), &quorum)));
    let start = 12_100 + bound(f);
    let span = 15 + 200 * (f as u64 / 2);
    hold(&mut net, Kind::Notarize, 5, start, true);
    hold(&mut net, Kind::Finalize, 5, start + span - 50, true);
    hold(&mut net, Kind::Notarize, 6, start + span + 5, true);
    hold(&mut net, Kind::Finalize, 6, start + 2 * span - 150, true);
    while net.now < start + 4 * bound(f) {
        net.step();
        net.inbox.clear();
    }
    net.holds(0, Slot { view: 5, kind: Kind::Notarize }).expect("covered") - start
}

#[test]
fn a_newer_finalization_does_not_ask_the_same_cheaters_first_again() {
    for n in [10, 37, 64] {
        let took = late_finalizations(n);
        assert!(took <= bound((n - 1) / 3), "{took} ms at {n}");
    }
}

/// The chain moves a view in 110 ms without validator 0, and answers are lost at first. Then cheaters
/// announce each slot falsely and stay silent when asked. Gives the wait for a cover of one slot.
fn moving_chain(n: usize, all_cheaters: bool) -> Option<u64> {
    let (f, _, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    let (bad, views) = (55 + 3 * f as u64, 70);
    net.free = true;
    net.lossy_until = bad * 110;
    for view in 1..=bad + views {
        for (kind, at) in [(Kind::Notarize, view * 110), (Kind::Finalize, view * 110 + 55)] {
            let (true_subject, other) = (subject(kind, view, 7), subject(kind, view, 8));
            for holder in &honest[1..] {
                let signers = signers(*holder, f, &honest, &cheaters);
                net.at(at, Ev::Vote(0, *holder, vote(&true_subject, *holder, 0)));
                net.at(at, Ev::Engine(*holder, list(n, &true_subject, &signers)));
            }
            let first = if all_cheaters { f } else { 1 } as u32;
            let names: Vec<u32> = (first..first + (n - f) as u32).collect();
            for cheater in cheaters.iter().filter(|_| view + 25 > bad) {
                net.at(at, Ev::Vote(0, *cheater, vote(&other, *cheater, 0)));
                for _ in 0..3 {
                    net.at(at + 50, Ev::Cert(0, *cheater, false_announce(n, &other, &names, *cheater)));
                }
            }
        }
    }
    while net.now < (bad + views + 1) * 110 {
        net.step();
        net.inbox.clear();
    }
    assert!(net.sent.iter().any(|(_, from, to, tag, _)| *from == 0 && cheaters.contains(to) && *tag == 0x81));
    let (slot, from) = (Slot { view: bad + 21, kind: Kind::Notarize }, (bad + 21) * 110);
    net.holds(0, slot).map(|at| at.saturating_sub(from))
}

#[test]
fn a_validator_behind_a_moving_chain_reaches_an_honest_holder() {
    for n in [25, 37] {
        let f = (n - 1) / 3;
        for all_cheaters in [false, true] {
            let took = moving_chain(n, all_cheaters);
            assert!(took.is_some_and(|took| took <= bound(f)), "{took:?} at {n}, {all_cheaters}");
        }
    }
}

/// Cheaters run up a search, and give validator 0 other valid signatures than the holders' lists have.
/// Gives the lists that it draws.
fn other_bytes(n: usize) -> f64 {
    let (f, t, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    let (true_subject, other) = (subject(Kind::Notarize, 3, 7), subject(Kind::Notarize, 3, 8));
    let all: Vec<u32> = (0..t as u32).collect();
    let mut primed: BTreeMap<Bytes, Bytes> = BTreeMap::new();
    for cheater in &cheaters {
        let announced = false_announce(n, &other, &all, *cheater);
        primed.insert(announced.slice(1..33), announced.clone());
        net.at(0, Ev::Cert(0, *cheater, announced));
    }
    for cheater in &cheaters[..f - 1] {
        net.at(2940, Ev::Vote(0, *cheater, vote(&true_subject, *cheater, 9)));
    }
    for holder in &honest[1..] {
        let signers = signers(*holder, f, &honest, &cheaters);
        net.at(3000, Ev::Vote(0, *holder, vote(&true_subject, *holder, 0)));
        net.at(3000, Ev::Engine(*holder, list(n, &true_subject, &signers)));
    }
    while net.now < 4500 {
        net.step();
        for (to, from, bytes) in std::mem::take(&mut net.inbox) {
            if let Some(Message::Ask { digest, .. }) = Message::decode(&bytes, 32, 32)
                && let Some(again) = primed.get(&digest)
            {
                let at = net.now + net.lat;
                net.at(at, Ev::Cert(from, to, again.clone()));
                net.at(at, Ev::Cert(from, to, Message::Refuse { digest }.encode()));
            }
        }
    }
    assert!(net.holds(0, Slot { view: 3, kind: Kind::Notarize }).is_some());
    let drawn: usize = net.sent.iter().filter(|sent| sent.2 == 0 && sent.3 == 0x82).map(|sent| sent.4).sum();
    drawn as f64 / list(n, &true_subject, &all).len() as f64
}

#[test]
fn claimed_votes_with_other_bytes_do_not_widen_what_a_round_draws() {
    for n in [25, 64] {
        let lists = other_bytes(n);
        // Two lists in the round, and at most one in a turn.
        assert!(lists <= 3.0, "{lists} lists at {n}");
    }
}

/// f + 1 marked holders run two views with the cheaters. Two lower slots, 100 ms out of step, cut the rounds
/// of the finalization short, and two cheaters announce it again after each ask.
fn cut_rounds(n: usize) -> Option<u64> {
    let (f, t, honest, cheaters) = split(n);
    let (lagging, holders) = honest.split_at(f);
    let mut net = Net::new(n, &honest, Settings { keep: ms(bound(f)), ..Settings::default() }, 1);
    let quorum: Vec<u32> = holders.iter().chain(&cheaters).copied().collect();
    let names: Vec<u32> = (0..t as u32).collect();
    let lie = |kind, view, cheater| false_announce(n, &subject(kind, view, 8), &names, cheater);
    net.lossy_until = 1000 + 200 * n as u64;
    let start = net.lossy_until + bound(f) + 100;
    let slots = [(Kind::Notarize, 5, 0), (Kind::Notarize, 6, 100), (Kind::Finalize, 6, 400)];
    for holder in holders {
        net.at(100, Ev::Engine(*holder, list(n, &subject(Kind::Finalize, 3, 7), &quorum)));
        for (kind, view, at) in slots {
            net.at(start + at, Ev::Engine(*holder, list(n, &subject(kind, view, 7), &quorum)));
        }
    }
    for peer in &honest {
        net.at(net.lossy_until - 100, Ev::Engine(*peer, list(n, &subject(Kind::Finalize, 4, 7), &quorum)));
    }
    for peer in lagging {
        for (holder, (kind, view, _)) in holders.iter().flat_map(|holder| slots.map(|slot| (holder, slot))) {
            net.at(start - 60, Ev::Vote(*peer, *holder, vote(&subject(kind, view, 7), *holder, 0)));
        }
        for (place, cheater) in cheaters[..3].iter().enumerate() {
            let at = start + if place == 0 { 50 } else { 270 };
            net.at(at, Ev::Cert(*peer, *cheater, lie(Kind::Notarize, 5, *cheater)));
            net.at(at + 100, Ev::Cert(*peer, *cheater, lie(Kind::Notarize, 6, *cheater)));
        }
        for (cheater, at) in [(cheaters[0], 175), (cheaters[3], 390), (cheaters[4], 390)] {
            net.at(start + at, Ev::Cert(*peer, cheater, lie(Kind::Finalize, 6, cheater)));
        }
    }
    while net.now < start + 2 * bound(f) {
        net.step();
        for (to, from, _) in std::mem::take(&mut net.inbox) {
            if net.now > start && cheaters[3..5].contains(&to) {
                net.at(net.now, Ev::Cert(from, to, lie(Kind::Finalize, 6, to)));
            }
        }
    }
    net.holds(0, Slot { view: 6, kind: Kind::Notarize }).map(|at| at - start - 100)
}

#[test]
fn rounds_that_are_cut_short_do_not_keep_cheaters_ahead() {
    for n in [16, 37] {
        let took = cut_rounds(n);
        assert!(took.is_some_and(|took| took <= bound((n - 1) / 3)), "{took:?} at {n}");
    }
}
