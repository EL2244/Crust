//! Cheaters against true relays while the chain moves on without validator 0, on the toy engine and net of the
//! relay's own tests. The engine of validator 0 forms no list, and takes up a valid one after 5 ms. Holders announce
//! to validator 0 alone, so each answer is free. The f cheaters have the highest numbers, they see an ask as it
//! leaves, and their messages arrive when they choose. No honest validator has a mark.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/net/mod.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_relay::{
    Settings,
    core::Peer,
    wire::{Kind, Message},
};
use net::*;
use std::collections::BTreeMap;

const ASK: u8 = 0x81;

fn split(n: usize) -> (usize, Vec<Peer>, Vec<Peer>) {
    let f = (n - 1) / 3;
    (f, (0..(n - f) as Peer).collect(), ((n - f) as Peer..n as Peer).collect())
}

fn lie(n: usize, kind: Kind, view: u64, cheater: Peer) -> Bytes {
    let names: Vec<u32> = (0..(n - (n - 1) / 3) as u32).collect();
    false_announce(n, &subject(kind, view, 8), &names, cheater)
}

/// These cheaters keep a false offer of a finalization far ahead of the chain fresh.
fn far_ahead(net: &mut Net, cheaters: &[Peer], from: u64, to: u64) {
    for (at, cheater) in (from..to).step_by(100).flat_map(|at| cheaters.iter().map(move |c| (at, *c))) {
        net.at(at, Ev::Cert(0, cheater, lie(net.n, Kind::Finalize, 9100, cheater)));
    }
}

/// How long after the first announcement validator 0 first holds a list.
fn first_list(net: &Net, from: u64, views: u64) -> String {
    match net.held.get(&0).and_then(|held| held.values().min()) {
        Some(at) => format!("{}.{} s", (at - from + 50) / 1000, (at - from + 50) % 1000 / 100),
        None => format!("none in {views} views"),
    }
}

/// A view takes so many ms and passes on the votes of one cheater and all honest validators but 0. Just before each
/// list is announced, cheaters offer its slot falsely: one for the notarization and reach(view) for the finalization.
/// All but the last that is asked refuse at once.
fn ahead_of_time(n: usize, lat: u64, period: u64, announced: usize, reach: &dyn Fn(u64) -> usize) -> String {
    let (_, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings { announced, ..Settings::default() }, 1);
    (net.lat, net.free) = (lat, true);
    let signers: Vec<u32> = honest[1..].iter().chain(&cheaters[..1]).copied().collect();
    let (start, views) = (1000, 8000 / period);
    let (mut slots, mut left) = (BTreeMap::new(), BTreeMap::new());
    far_ahead(&mut net, &cheaters, start, start + 8000);
    for view in 1..=views {
        for (kind, after) in [(Kind::Notarize, 0), (Kind::Finalize, lat + 1)] {
            let (at, real) = (start + view * period + after, subject(kind, view, 7));
            for holder in &honest[1..] {
                net.at(at, Ev::Vote(0, *holder, vote(&real, *holder, 0)));
                net.at(at, Ev::Engine(*holder, list(n, &real, &signers)));
            }
            let liars = if kind == Kind::Finalize { reach(view) } else { reach(view).min(1) };
            left.insert((view, kind), liars);
            for cheater in &cheaters[..liars] {
                let lie = lie(n, kind, view, *cheater);
                slots.insert(lie.slice(1..33), (view, kind));
                net.at(at + lat - 27 - liars as u64 / 2, Ev::Cert(0, *cheater, lie));
            }
        }
    }
    while net.now < start + (views + 1) * period && !net.held.contains_key(&0) {
        net.step();
        let seen = |ev: &Ev| matches!(ev, Ev::Cert(to, 0, bytes) if cheaters.contains(to) && bytes[0] == ASK);
        let asks: Vec<_> = net.queue.iter().filter(|(_, ev)| seen(ev)).map(|(key, _)| *key).collect();
        for key in asks {
            let Some(Ev::Cert(to, _, bytes)) = net.queue.remove(&key) else { unreachable!() };
            let digest = bytes.slice(1..33);
            if let Some(rest) = slots.get(&digest).and_then(|slot| left.get_mut(slot)) {
                *rest -= 1;
                if *rest > 0 {
                    net.at(net.now, Ev::Cert(0, to, Message::Refuse { digest }.encode()));
                }
            }
        }
        net.inbox.clear();
    }
    first_list(&net, start + period, views)
}

/// f + 1 holders and the cheaters pass a view in so many ms. One holder announces each notarization 30 ms after the
/// others. One holder forms each finalization, and all cheaters offer it falsely until the next one comes.
fn put_off(n: usize, period: u64, announced: usize) -> String {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest[..f + 2], Settings { announced, ..Settings::default() }, 1);
    (net.lat, net.free) = (10, true);
    let holders = &honest[1..f + 2];
    let signers: Vec<u32> = holders.iter().chain(&cheaters).copied().collect();
    for (cheater, far) in cheaters.iter().flat_map(|c| (2..announced as u64).map(move |k| (*c, k))) {
        net.at(0, Ev::Cert(0, cheater, lie(n, Kind::Notarize, 9000 + far, cheater)));
    }
    let (start, views) = (6000, 8000 / period);
    far_ahead(&mut net, &cheaters, start, start + 8000);
    for view in 1..=views {
        let at = start + view * period;
        for holder in holders {
            let late = if *holder == holders[f] { 30 } else { 0 };
            net.at(at + late, Ev::Engine(*holder, list(n, &subject(Kind::Notarize, view, 7), &signers)));
        }
        net.at(at + 11, Ev::Engine(holders[0], list(n, &subject(Kind::Finalize, view, 7), &signers)));
        for cheater in &cheaters {
            net.at(at + 21, Ev::Cert(0, *cheater, lie(n, Kind::Finalize, view, *cheater)));
        }
    }
    while net.now < start + (views + 1) * period && !net.held.contains_key(&0) {
        net.step();
        net.inbox.clear();
    }
    first_list(&net, start + period, views)
}

#[test]
fn a_false_offer_ahead_of_time_on_a_fast_chain() {
    for (n, wait) in [(4, "0.7 s"), (25, "1.3 s"), (100, "6.9 s")] {
        let name = |how| format!("first list at N = {n}, links of 10 ms, {how}");
        let one = |period, announced| ahead_of_time(n, 10, period, announced, &|_| 1);
        played(&name("one liar, views of 24 ms"), &one(24, 16), wait);
        played(&name("one liar, views of 25 ms"), &one(25, 16), "0.3 s");
        played(&name("one liar, views of 24 ms, 32 offers kept"), &one(24, 32), "0.3 s");
        played(&name("no liar, views of 24 ms"), &ahead_of_time(n, 10, 24, 16, &|_| 0), "0.1 s");
    }
}

#[test]
fn each_slot_waits_for_a_newer_finalization() {
    for (n, wait) in [(4, "0.5 s"), (25, "1.5 s"), (100, "4.1 s")] {
        let name =
            |how| format!("first list at N = {n}, a finalization with one holder in each view of {how}");
        played(&name("24 ms"), &put_off(n, 24, 16), wait);
        played(&name("26 ms"), &put_off(n, 26, 16), "0.1 s");
        played(&name("24 ms, 32 offers kept"), &put_off(n, 24, 32), "0.3 s");
    }
}

#[test]
fn each_finalization_has_a_greater_reach() {
    for (n, slow, quick) in
        [(25, "0.7 s", "0.8 s"), (37, "1.7 s", "1.5 s"), (64, "3.3 s", "2.5 s"), (100, "5.9 s", "3.8 s")]
    {
        let f = (n - 1) / 3;
        let name = |how| format!("first list at N = {n}, links of 50 ms, {how}");
        let rising = |period| ahead_of_time(n, 50, period, 16, &|view| f.min(view as usize + 1));
        played(&name("rising reach, views of 190 ms"), &rising(190), slow);
        played(&name("rising reach, views of 110 ms"), &rising(110), quick);
        played(&name("one liar, views of 110 ms"), &ahead_of_time(n, 50, 110, 16, &|_| 1), "0.4 s");
    }
}

/// T - f holders and the cheaters pass a view in each period. One cheater offers each slot falsely G before the
/// holders' offers arrive and refuses each ask at once, so validator 0 asks the holders for each slot in turn.
fn places(n: usize, lat: u64, period: u64, waiting: usize) -> String {
    let (f, honest, cheaters) = split(n);
    let honest = &honest[..n - 2 * f + 1];
    let mut net = Net::new(n, honest, Settings { waiting, ..Settings::default() }, 1);
    (net.lat, net.free) = (lat, true);
    let signers: Vec<u32> = honest[1..].iter().chain(&cheaters).copied().collect();
    let (start, views) = (3000, 8000 / period);
    for view in 1..=views {
        for (kind, after) in [(Kind::Notarize, 0), (Kind::Finalize, lat + 1)] {
            let (at, real) = (start + view * period + after, subject(kind, view, 7));
            for holder in &honest[1..] {
                net.at(at - after.min(1), Ev::Vote(0, *holder, vote(&real, *holder, 0)));
                net.at(at, Ev::Engine(*holder, list(n, &real, &signers)));
            }
            net.at(at + lat - 25, Ev::Cert(0, cheaters[0], lie(n, kind, view, cheaters[0])));
        }
    }
    while net.now < start + (views + 1) * period && !net.held.contains_key(&0) {
        net.step();
        let seen = |ev: &Ev| matches!(ev, Ev::Cert(to, 0, bytes) if cheaters.contains(to) && bytes[0] == ASK);
        let sent = net.queue.range(..(net.now + lat + 1, 0));
        for key in sent.filter(|(_, ev)| seen(ev)).map(|(key, _)| *key).collect::<Vec<_>>() {
            let Some(Ev::Cert(to, _, bytes)) = net.queue.remove(&key) else { unreachable!() };
            net.at(net.now, Ev::Cert(0, to, Message::Refuse { digest: bytes.slice(1..33) }.encode()));
        }
        net.inbox.clear();
    }
    first_list(&net, start + period, views)
}

#[test]
fn later_asks_push_at_the_places_of_a_holder() {
    for (n, lat, period) in [(4, 10, 24), (4, 10, 30), (10, 5, 12)] {
        let name = |places| {
            format!("first list at N = {n}, links of {lat} ms, views of {period} ms, {places} places")
        };
        played(&name(4), &places(n, lat, period, 4), "0.1 s");
        played(&name(8), &places(n, lat, period, 8), "0.1 s");
    }
}
