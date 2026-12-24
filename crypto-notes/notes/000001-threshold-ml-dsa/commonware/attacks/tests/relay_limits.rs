//! Limits of the relay under all its rules (sections 5 to 7 of specs/certificate-relay.md), on single relays and on the
//! toy net of the relay's own tests. The f cheaters have the highest numbers, and their messages arrive when they
//! choose.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/net/mod.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_relay::{
    Settings,
    core::{Action, Peer, Relay},
    wire::{Kind, Message, Slot},
};
use net::*;
use std::num::NonZeroU64;

const ASK: u8 = 0x81;
const FILL: u8 = 0x82;

fn node(n: usize, me: Peer, settings: Settings, seed: u64) -> Node {
    let mut bytes = [me as u8; 32];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    Relay::new(settings, LAYOUT, 5, n, Some(me), 32, bytes)
}

/// The engine sends a list to all, and the relay announces it.
fn announce(relay: &mut Node, now: u64, list: &Bytes) -> Bytes {
    assert!(relay.broadcast(ms(now), list.clone()));
    let [Action::Broadcast(bytes)] = &relay.take()[..] else { panic!("one announcement") };
    bytes.clone()
}

fn ask_all(n: usize, announcement: &Bytes) -> Bytes {
    let held = vec![0; (n - (n - 1) / 3).div_ceil(8)];
    Message::Ask { digest: announcement.slice(1..33), salt: vec![0; 16].into(), held: held.into() }.encode()
}

/// The peers to which the relay sends a message of this kind at this time.
fn sent(relay: &mut Node, now: u64, kind: u8) -> Vec<Peer> {
    relay.tick(ms(now));
    let to = |action| match action {
        Action::Send(peer, bytes) if bytes[0] == kind => Some(peer),
        _ => None,
    };
    relay.take().into_iter().filter_map(to).collect()
}

/// How a holder comes to announce a list once more, or late.
#[derive(Clone, Copy, PartialEq)]
enum Again {
    Kept,
    Expired,
    OtherBytes,
    /// A restart fills all credit, which the cheaters spend on three new lists first.
    Restarted,
    /// It gets the list of a slot whose announcements it never heard.
    Late,
}

/// Validator 0 of 25 announces 40 to 43 nullifications beside all other honest validators, and the cheaters spend
/// their credit on them. Then it announces one list in the given way, the others do not, and each cheater asks for all of
/// it. Gives the mean of the answers over 200 seeds, in tenths. At a kept list the credit covers it again in one seed
/// of four, and the lot decides in the others.
fn drawn_again(how: Again) -> usize {
    let (n, t) = (25, 17);
    let of = |view, first: u32| list(n, &subject(Kind::Nullify, view, 0), &Vec::from_iter(first..first + t));
    let once = |seed| {
        let mut holder = node(n, 0, Settings::default(), seed);
        let serve = |holder: &mut Node, now: u64, list: &Bytes, others: bool| {
            let announced = announce(holder, now, list);
            (1..t).filter(|_| others).for_each(|peer| holder.receive(ms(now + 50), peer, announced.clone()));
            (t..n as Peer).for_each(|cheater| holder.receive(ms(now + 60), cheater, ask_all(n, &announced)));
            sent(holder, now + 100, FILL).len()
        };
        let top = 40 + seed % 4;
        (1..=top).for_each(|view| _ = serve(&mut holder, 200 * view, &of(view, 0), true));
        if how == Again::Restarted {
            holder = node(n, 0, Settings::default(), seed + 1000);
            (1..=3).for_each(|k| _ = serve(&mut holder, 200 * (top + k), &of(top + k, 0), true));
        }
        let last = match how {
            Again::Kept | Again::Restarted => of(top, 0),
            Again::Expired => of(20, 0),
            Again::OtherBytes => of(top, 1),
            Again::Late => of(top + 1, 0),
        };
        serve(&mut holder, 200 * top + if how == Again::Restarted { 800 } else { 200 }, &last, false)
    };
    ((0..200).map(once).sum::<usize>() + 10) / 20
}

#[test]
fn a_holder_that_counts_no_announcers_serves_free() {
    for (how, name, wanted) in [
        (Again::Kept, "a repeat of a list that it keeps", "3.5 lists"),
        (Again::Expired, "a repeat after expiry", "8.0 lists"),
        (Again::OtherBytes, "other bytes for the slot", "8.0 lists"),
        (Again::Restarted, "a repeat after a restart", "8.0 lists"),
        (Again::Late, "a list that comes late", "8.0 lists"),
    ] {
        let tenths = drawn_again(how);
        let gave = format!("{}.{} lists", tenths / 10, tenths % 10);
        played(&format!("8 cheaters with spent credit draw from {name}"), &gave, wanted);
    }
}

/// A lone holder answers at a rate at which a whole list takes 10 ms. With saved credit, the cheaters ask for an
/// older list, which all have announced, just before the ask of validator 1 for a new one falls due. Gives the mean and the longest wait of this ask over 500 seeds.
fn queue(n: usize, cheat: bool) -> String {
    let t = (n - (n - 1) / 3) as u32;
    let of = |view| list(n, &subject(Kind::Notarize, view, 7), &Vec::from_iter(0..t));
    let rate = NonZeroU64::new(100 * of(1).len() as u64);
    let wait = |seed| {
        let mut holder = node(n, 0, Settings { rate, ..Settings::default() }, seed);
        let old = announce(&mut holder, 0, &of(1));
        (1..t).for_each(|peer| holder.receive(ms(50), peer, old.clone()));
        holder.take();
        let new = announce(&mut holder, 500, &of(2));
        (t..n as Peer).filter(|_| cheat).for_each(|peer| holder.receive(ms(624), peer, ask_all(n, &old)));
        sent(&mut holder, 624, FILL);
        holder.receive(ms(625), 1, ask_all(n, &new));
        (625..).find(|now| sent(&mut holder, *now, FILL).contains(&1)).unwrap() - 625
    };
    let waits: Vec<u64> = (0..500).map(wait).collect();
    format!(
        "{} ms in the mean, {} ms at most",
        (waits.iter().sum::<u64>() + 250) / 500,
        waits.iter().max().unwrap()
    )
}

#[test]
fn cheaters_stand_in_the_queue_of_a_paced_holder() {
    for (n, wanted) in [(25, "38 ms in the mean, 77 ms at most"), (100, "167 ms in the mean, 327 ms at most")]
    {
        played(
            &format!("an honest ask waits beside f asks for an older list at N = {n}"),
            &queue(n, true),
            wanted,
        );
        played(
            &format!("the same with no such ask at N = {n}"),
            &queue(n, false),
            "0 ms in the mean, 0 ms at most",
        );
    }
}

/// A lone holder among 100 answers at a rate at which a whole list takes 3.55 ms, as a true one does at half of
/// 1 Gbit/s. All other honest validators lack the f votes of the cheaters, who ask for the whole list. Gives the
/// honest validators that have neither the answer nor the list one timeout after their ask, and so mark the holder.
/// One seed. The honest asks alone take 116 ms, and rule 9 clears a mark if the late answer is still taken up.
fn late_answers(cheat: bool) -> usize {
    let (n, f) = (100, 33);
    let (honest, signers): (Vec<Peer>, Vec<u32>) = ((0..67).collect(), (0..34).chain(67..100).collect());
    let subject = subject(Kind::Notarize, 3, 7);
    let list = list(n, &subject, &signers);
    let rate = NonZeroU64::new(list.len() as u64 * 100_000 / 355);
    let mut net = Net::new(n, &honest, Settings { rate, ..Settings::default() }, 1);
    for (peer, signer) in honest[1..].iter().flat_map(|peer| (0..=f).map(move |signer| (*peer, signer))) {
        net.at(0, Ev::Vote(peer, signer, vote(&subject, signer, 0)));
    }
    net.at(0, Ev::Engine(0, list.clone()));
    let announced = announce(&mut node(n, 0, Settings::default(), 0), 0, &list);
    (67..100).filter(|_| cheat).for_each(|peer| net.at(124, Ev::Cert(0, peer, ask_all(n, &announced))));
    while net.now < 1000 {
        net.step();
    }
    let held = |peer: &Peer| net.holds(*peer, Slot { view: 3, kind: Kind::Notarize }).unwrap();
    let asked = |peer: &Peer| net.sent.iter().find(|s| (s.1, s.2, s.3) == (*peer, 0, ASK)).unwrap().0;
    honest[1..].iter().filter(|peer| held(peer) > asked(peer) + 200 + net.e).count()
}

#[test]
fn a_holder_whose_queue_is_full_answers_late() {
    played(
        "honest askers of 66 that mark a lone holder, f cheaters ask too",
        &late_answers(true).to_string(),
        "35",
    );
    played("the same with no ask of a cheater", &late_answers(false).to_string(), "7");
}

/// So many false announcements of higher slots by validator 6.
fn higher(relay: &mut Node, now: u64, count: u64) {
    for view in 100..100 + count {
        relay.receive(ms(now), 6, false_announce(7, &subject(Kind::Nullify, view, 0), &[0, 1, 2, 3, 4], 6));
    }
}

/// The engine of validator 4 of 7 judges nothing, as with a full queue. Cheater 6 offers a slot, sends a false list
/// whole, which stops the rounds once, and then announces higher slots. Later holder 0 announces the slot, and the
/// cheater sends its list again. Gives the time until the holder is asked.
fn second_stop(announced: u64) -> u64 {
    let mut relay = node(7, 4, Settings::default(), 0);
    let (real, junk) = (subject(Kind::Notarize, 3, 7), subject(Kind::Notarize, 3, 8));
    let mut whole = list(7, &junk, &[0, 1, 2, 3, 6]).to_vec();
    let parts = whole.len() - 5 * PART;
    whole[parts..parts + 4 * PART].fill(0);
    let whole = Bytes::from(whole);
    relay.receive(ms(0), 6, false_announce(7, &junk, &[0, 1, 2, 3, 6], 6));
    relay.receive(ms(1), 6, whole.clone());
    (1..1000).for_each(|now| _ = sent(&mut relay, now, ASK));
    higher(&mut relay, 1000, announced);
    (1000..2000).for_each(|now| _ = sent(&mut relay, now, ASK));
    let offer = announce(&mut node(7, 0, Settings::default(), 0), 0, &list(7, &real, &[0, 1, 2, 3, 5]));
    relay.receive(ms(2000), 0, offer);
    relay.receive(ms(2001), 6, whole);
    (2001..).find(|now| sent(&mut relay, *now, ASK).contains(&0)).unwrap() - 2000
}

/// Cheater 6 has the one offer for a slot. Honest validator 0 sends its list whole, and before the engine takes it up
/// the cheater announces higher slots. Then validator 0, whose vote is held, and validator 1, whose vote is not, offer
/// a new list. Gives who is asked first.
fn marked_for_a_whole_list(announced: u64) -> Peer {
    let mut relay = node(7, 4, Settings::default(), 0);
    let whole = list(7, &subject(Kind::Notarize, 3, 7), &[0, 1, 2, 3, 5]);
    relay.receive(ms(0), 6, false_announce(7, &subject(Kind::Notarize, 3, 8), &[0, 1, 2, 3, 6], 6));
    relay.receive(ms(1), 0, whole.clone());
    higher(&mut relay, 2, announced);
    relay.take();
    announce(&mut relay, 6, &whole);
    let new = subject(Kind::Notarize, 4, 7);
    relay.vote(ms(10), 0, &vote(&new, 0, 0));
    let offer = announce(&mut node(7, 0, Settings::default(), 0), 0, &list(7, &new, &[0, 1, 2, 3, 5]));
    [0, 1].into_iter().for_each(|holder| relay.receive(ms(10), holder, offer.clone()));
    *sent(&mut relay, 35, ASK).iter().find(|peer| **peer != 6).unwrap()
}

#[test]
fn a_cheater_pushes_out_the_last_offer_for_a_slot() {
    played("ms until the holder is asked, after 16 higher slots", &second_stop(16).to_string(), "201");
    played("ms until the holder is asked, after 15", &second_stop(15).to_string(), "25");
    played("asked first after 16 higher slots", &marked_for_a_whole_list(16).to_string(), "1");
    played("asked first after 15", &marked_for_a_whole_list(15).to_string(), "0");
}

/// Validator 1 has pulled one list from holder 0. Then the holder alone has a list that lacks one vote at validator 1.
/// All cheaters but one show their votes and offer false lists that lack one vote too, once in the epoch. They have
/// never been asked, so they go first. Gives the rounds that pass before the holder is asked.
fn rounds_at_the_start(n: usize, lie: bool) -> u64 {
    let f = (n - 1) / 3;
    let (first, last) = ((n - f) as u32, n as u32);
    let mut net = Net::new(n, &[0, 1], Settings::default(), 1);
    let signers: Vec<u32> = (0..=f as u32).chain(first..last).collect();
    let named: Vec<u32> = (0..=f as u32 + 1).chain(first + 1..last).collect();
    for view in [1, 2] {
        let subject = subject(Kind::Notarize, view, 7);
        for signer in (0..=f as u32).chain(first + 1..last) {
            net.at(1000 * view, Ev::Vote(1, signer, vote(&subject, signer, 0)));
        }
        net.at(1000 * view, Ev::Engine(0, list(n, &subject, &signers)));
        for cheater in (first + 1..last).filter(|_| lie && view == 2) {
            net.at(2050, Ev::Cert(1, cheater, false_announce(n, &subject, &named, cheater)));
        }
    }
    while net.now < 6000 {
        net.step();
    }
    (net.sent.iter().find(|s| s.0 > 2000 && (s.1, s.2, s.3) == (1, 0, ASK)).unwrap().0 - 2075) / 200
}

#[test]
fn false_offers_at_the_start_of_an_epoch() {
    // A round holds 2 * share = 4 asks, a turn adds one, and f - 1 cheaters offer.
    for (n, wanted) in [(25, "1"), (37, "2"), (100, "6")] {
        let name = |how| format!("rounds before an unmarked holder is asked at N = {n}, {how}");
        played(&name("false offers"), &rounds_at_the_start(n, true).to_string(), wanted);
        played(&name("none"), &rounds_at_the_start(n, false).to_string(), "0");
    }
}
