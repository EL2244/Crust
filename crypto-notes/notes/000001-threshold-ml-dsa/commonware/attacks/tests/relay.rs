//! Cheaters against true relays, on the toy engine and net of the relay's own tests. The engine checks no vote, forms
//! a list only where a play says so, and never times out or repeats. It takes up a valid list after 5 ms and blocks
//! the sender of a false one. Links take 50 ms unless a play says otherwise.
//! The f cheaters have the highest numbers, and their messages arrive when they choose.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/net/mod.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_relay::{
    Settings,
    core::{Action, Peer, Relay},
    wire::{self, Kind, Message, Slot},
};
use commonware_cryptography::{Hasher, Sha256};
use net::*;
use std::collections::BTreeMap;

const ASK: u8 = 0x81;
const FILL: u8 = 0x82;
const REFUSE: u8 = 0x83;

fn split(n: usize) -> (usize, Vec<Peer>, Vec<Peer>) {
    let f = (n - 1) / 3;
    (f, (0..(n - f) as Peer).collect(), ((n - f) as Peer..n as Peer).collect())
}

/// The true announcement of a list.
fn announce(n: usize, list: &Bytes) -> Bytes {
    let mut relay: Node = Relay::new(Settings::default(), LAYOUT, 5, n, Some(0), 32, [0; 32]);
    assert!(relay.broadcast(ms(0), list.clone()));
    let [Action::Broadcast(bytes)] = &relay.take()[..] else { panic!("one announcement") };
    bytes.clone()
}

/// An answer with all parts of a list, which its sender can make before it sees the ask.
fn fill(n: usize, list: &Bytes) -> Bytes {
    let t = n - (n - 1) / 3;
    let mut parts = Vec::new();
    wire::write_bits(&mut parts, &vec![true; t]);
    parts.extend(&list[list.len() - t * PART..]);
    Message::Fill { digest: announce(n, list).slice(1..33), parts: parts.into() }.encode()
}

/// An ask that claims no part.
fn ask_all(n: usize, announcement: &Bytes) -> Bytes {
    let held = vec![0; (n - (n - 1) / 3).div_ceil(8)];
    Message::Ask { digest: announcement.slice(1..33), salt: vec![0; 16].into(), held: held.into() }.encode()
}

fn run(net: &mut Net, until: u64) {
    while net.now < until {
        net.step();
        net.inbox.clear();
    }
}

fn seconds(ms: u64) -> String {
    format!("{}.{} s", (ms + 50) / 1000, (ms + 50) % 1000 / 100)
}

/// How the cheaters spend lists of lower views that only they could form.
#[derive(Clone, Copy, PartialEq)]
enum Spend {
    /// One list keeps the holder busy in one round, and the cheater that serves it loses its mark.
    One,
    /// Five lists at once make the holder refuse an ask, which gives it a new mark.
    Five,
    /// One or two lists keep the holder busy in each round, so that cheaters with no mark pass it though it has none.
    Each,
}

/// What may give the holder a mark before it announces.
#[derive(Clone, Copy, PartialEq)]
enum Mark {
    /// An answer of it was lost on bad links.
    Lost,
    /// The cheaters hand it so many of the spare lists at once, and no message is lost. At a fifth ask it refuses one.
    Asked(u64),
}

/// Validator 0 alone holds a notarization, and all other honest validators lack it. Cheaters with false offers
/// stand ahead of the holder, one in the first round and two in each later one.
/// No finalization covers the views of the spare lists. Where these are over 15, lists are kept for 60 s.
/// Gives the longest wait from the announcement.
fn held_back(n: usize, lat: u64, mark: Mark, spares: u64, spend: Spend) -> u64 {
    let (f, honest, cheaters) = split(n);
    let keep = if spares > 15 { ms(60_000) } else { Settings::default().keep };
    let mut net = Net::new(n, &honest, Settings { keep, ..Settings::default() }, 1);
    net.lat = lat;
    let signers: Vec<u32> = honest[..f + 1].iter().chain(&cheaters).copied().collect();
    let of = |view| list(n, &subject(Kind::Notarize, view, 7), &signers);
    let (top, victims) = (60, &honest[1..]);
    let to_all = |net: &mut Net, at, from, bytes: Bytes| {
        victims.iter().for_each(|victim| net.at(at, Ev::Cert(*victim, from, bytes.clone())));
    };
    // The holder gets lists whole, and their servers offer them and answer ahead of it. Among four or five, the
    // answer for the lowest comes after the time of a refusal by the holder.
    let hand = |net: &mut Net, round: u64, first: u64, servers: &[Peer]| {
        let asked = round - 30;
        for (k, server) in servers.iter().enumerate() {
            let spare = of(first + k as u64);
            net.at(asked - lat - 5, Ev::Cert(0, *server, spare.clone()));
            to_all(net, asked - 25, *server, announce(n, &spare));
            let lowest = servers.len() >= 4 && k == 0;
            to_all(net, if lowest { asked + 2 * lat + 5 } else { round + 1 }, *server, fill(n, &spare));
        }
    };
    if mark == Mark::Lost {
        net.lossy_until = 1000;
        net.at(0, Ev::Engine(0, of(5)));
        to_all(&mut net, 1000, cheaters[0], of(5));
    }
    for view in (10..10 + spares).chain([top]) {
        for (victim, signer) in victims.iter().flat_map(|v| honest[..f + 1].iter().map(move |s| (*v, *s))) {
            net.at(1500, Ev::Vote(victim, signer, vote(&subject(Kind::Notarize, view, 7), signer, 0)));
        }
    }
    let start = 2000;
    net.at(start, Ev::Engine(0, of(top)));
    let (other, names): (_, Vec<u32>) = (subject(Kind::Notarize, top, 8), (0..(n - f) as u32).collect());
    // The cheaters that rank before an idle holder, and the spare lists that are left.
    let (mut ahead, mut left): (Vec<Peer>, u64) = (cheaters.clone(), spares);
    if let Mark::Asked(count) = mark {
        left -= count;
        hand(&mut net, start - 200, 10 + left, &vec![cheaters[0]; count as usize]);
    }
    let mut round = start + lat + 25;
    for j in 0.. {
        let need = if j == 0 { 1 } else { 2 };
        let cost = if spend == Spend::Five { 5 } else { 1 };
        let behind: Vec<Peer> = cheaters.iter().filter(|c| !ahead.contains(c)).copied().collect();
        let liars: Vec<Peer> = if spend == Spend::Each {
            if ahead.len() < need || left == 0 {
                break;
            }
            let liars = ahead.drain(..need).collect();
            let servers = match behind.len() {
                0 => vec![ahead.pop().unwrap()],
                _ => behind[..if ahead.is_empty() && left > 2 { 2 } else { 1 }].to_vec(),
            };
            left -= servers.len() as u64;
            hand(&mut net, round, 10 + left, &servers);
            ahead.extend(servers);
            liars
        } else if ahead.len() >= need {
            ahead.drain(..need).collect()
        } else if left >= cost {
            let (server, liars) = (behind[j % (behind.len() - 2)], &behind[behind.len() - 2..]);
            left -= cost;
            hand(&mut net, round, 10 + left, &vec![server; cost as usize]);
            match spend {
                Spend::Five => ahead = cheaters.iter().filter(|c| !liars.contains(c)).copied().collect(),
                _ => ahead.push(server),
            }
            liars.to_vec()
        } else {
            break;
        };
        for liar in liars {
            to_all(&mut net, round - 1, liar, false_announce(n, &other, &names, liar));
        }
        round += 200;
    }
    run(&mut net, round + 1000);
    assert!(net.blocked.is_empty());
    let got = |victim, view| net.holds(victim, Slot { view, kind: Kind::Notarize });
    victims.iter().map(|victim| got(*victim, top).expect("held")).max().unwrap() - start
}

#[test]
fn spare_lists_keep_cheaters_ahead_of_a_lone_holder() {
    // A turn reaches the holder. variants/relay-turns-spare.out has the waits with no turns.
    let waits = ["0.6", "0.5", "0.6", "0.2", "0.2", "0.2", "0.2", "0.5", "0.2"];
    let plays = [
        ("a lost answer, 31 spare lists one by one", 50, Mark::Lost, 31, Spend::One),
        ("a lost answer, 30 spare lists in fives, links of 40 ms", 40, Mark::Lost, 30, Spend::Five),
        ("a lost answer, no spare list", 50, Mark::Lost, 0, Spend::One),
        ("no loss, 5 spare lists at once, links of 40 ms", 40, Mark::Asked(5), 5, Spend::One),
        ("no loss, 4 spare lists at once, links of 40 ms", 40, Mark::Asked(4), 4, Spend::One),
        ("no loss, 5 at once and 26 one by one, links of 40 ms", 40, Mark::Asked(5), 31, Spend::One),
        ("no loss, 30 in fives, links of 40 ms", 40, Mark::Asked(5), 30, Spend::Five),
        (
            "no loss and no mark, 31 spare lists, one or two in each round",
            50,
            Mark::Asked(0),
            31,
            Spend::Each,
        ),
        ("no loss and no spare list", 50, Mark::Asked(0), 0, Spend::One),
    ];
    for n in [25, 37, 64, 100] {
        for ((how, lat, mark, spares, spend), wait) in plays.into_iter().zip(waits) {
            let gave = held_back(n, lat, mark, spares, spend);
            let name = format!("a lone holder's list is held back at N = {n}, {how}");
            played(&name, &seconds(gave), &format!("{wait} s"));
        }
    }
}

/// Who holds a list first.
#[derive(Clone, Copy)]
enum First {
    /// All honest validators form a finalization from their own votes.
    All,
    /// A notarization needs the votes of the cheaters, who let so many validators have it. The others pull it.
    /// Only views of corrupt leaders are played, and validator 0 announces nothing between them.
    Only(usize),
}

/// In each view the cheaters and so many outsiders ask validator 0 for its whole list, from nearby. Gives the lists
/// that cheaters and outsiders draw from it for each announcement, in tenths, once the first credit is spent. An
/// answer is charged for its parts, which are shorter than the list, so counts pass share * f / price by up to 3 percent.
fn drawn(n: usize, lat: u64, first: First, outsiders: usize) -> (usize, usize) {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    net.lat = lat;
    let (views, warm) = (300, 100);
    let (kind, holders, signers): (_, _, Vec<u32>) = match first {
        First::All => (Kind::Finalize, n - f, honest.clone()),
        First::Only(count) => {
            (Kind::Notarize, count, honest[..f + 1].iter().chain(&cheaters).copied().collect())
        }
    };
    for view in 1..=views {
        let subject = subject(kind, view, 7);
        let list = list(n, &subject, &signers);
        honest[..holders].iter().for_each(|holder| net.at(400 * view, Ev::Engine(*holder, list.clone())));
        for (late, signer) in
            honest[holders..].iter().flat_map(|late| honest[..f + 1].iter().map(move |s| (late, s)))
        {
            net.at(400 * view, Ev::Vote(*late, *signer, vote(&subject, *signer, 0)));
        }
        for asker in cheaters.iter().copied().chain(n as Peer..(n + outsiders) as Peer) {
            net.at(400 * view + 20, Ev::Cert(0, asker, ask_all(n, &announce(n, &list))));
        }
    }
    run(&mut net, 400 * (views + 1));
    let to = |inside: bool| {
        let counts = |s: &&(u64, Peer, Peer, u8, usize)| {
            s.0 > 400 * (warm + 1)
                && s.1 == 0
                && s.3 == FILL
                && s.2 >= cheaters[0]
                && inside == ((s.2 as usize) < n)
        };
        (10 * net.sent.iter().filter(counts).count() + 100) / (views - warm) as usize
    };
    (to(true), to(false))
}

/// One view in three has a corrupt leader, who lets so many validators form its notarization. All honest validators
/// form the other five lists of the three views. The cheaters save their credit, and ask validator 0 for the one list
/// alone. Gives the lists that they draw for each of its announcements, in tenths.
fn saved(n: usize, group: usize) -> usize {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    let (turns, warm) = (86, 20);
    let signers: Vec<u32> = honest[..f + 1].iter().chain(&cheaters).copied().collect();
    for turn in 1..=turns {
        let first = subject(Kind::Notarize, 3 * turn, 7);
        let scarce = list(n, &first, &signers);
        honest[..group].iter().for_each(|holder| net.at(500 * turn, Ev::Engine(*holder, scarce.clone())));
        for (late, signer) in
            honest[group..].iter().flat_map(|late| honest[..f + 1].iter().map(move |s| (late, s)))
        {
            net.at(500 * turn, Ev::Vote(*late, *signer, vote(&first, *signer, 0)));
        }
        for asker in &cheaters {
            net.at(500 * turn + 20, Ev::Cert(0, *asker, ask_all(n, &announce(n, &scarce))));
        }
        for k in 1..6 {
            let kind = if k % 2 == 1 { Kind::Finalize } else { Kind::Notarize };
            let calm = list(n, &subject(kind, 3 * turn + k / 2, 7), &honest);
            honest.iter().for_each(|holder| net.at(500 * turn + 350 + k, Ev::Engine(*holder, calm.clone())));
        }
    }
    run(&mut net, 500 * (turns + 1));
    let drawn =
        net.sent.iter().filter(|s| s.0 > 500 * (warm + 1) && s.1 == 0 && s.3 == FILL && s.2 >= cheaters[0]);
    let announced = 6 * (turns - warm) as usize;
    (10 * drawn.count() + announced / 2) / announced
}

#[test]
fn saved_credit_buys_whole_lists_at_a_lower_price() {
    for (group, wanted) in [(46, "5.5 lists"), (58, "2.8 lists"), (67, "2.1 lists")] {
        let tenths = saved(100, group);
        let name =
            format!("33 cheaters draw for each announcement at N = 100, one list in six forms at {group}");
        played(&name, &format!("{}.{} lists", tenths / 10, tenths % 10), wanted);
    }
}

#[test]
fn cheaters_draw_by_the_announcers_that_a_holder_counts() {
    for (n, f, half) in [(25, 8, "4.1 lists"), (100, 33, "16.7 lists")] {
        let lists = |tenths: usize| format!("{}.{} lists", tenths / 10, tenths % 10);
        let name = |how| format!("f cheaters draw for each announcement at N = {n}, {how}");
        let all = format!("{f}.0 lists");
        played(&name("all honest validators announce"), &lists(drawn(n, 50, First::All, 0).0), "2.0 lists");
        played(
            &name("a corrupt leader lets f + 1 form the list"),
            &lists(drawn(n, 50, First::Only(f + 1), 0).0),
            &all,
        );
        played(&name("a first group of f + 3"), &lists(drawn(n, 50, First::Only(f + 3), 0).0), &all);
        let wider = lists(drawn(n, 50, First::Only(f + 5), 0).0);
        played(&name("a first group of f + 5"), &wider, half);
        played(&name("links of 150 ms, above the hold"), &lists(drawn(n, 150, First::All, 0).0), &all);
        let outside = lists(drawn(n, 50, First::All, f).1);
        played(&format!("f peers outside the committee draw at N = {n}"), &outside, "2.0 lists");
    }
}

/// Validator 1 lacks one vote of the holder's list. Before, one cheater has made false offers on so many lower slots,
/// on whose subjects validator 1 holds votes. Gives the parts that the holder sends.
fn parts_sent(n: usize, offers: u64) -> usize {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest[..2], Settings::default(), 1);
    let signers: Vec<u32> = honest[..n - f - 1].iter().chain(&cheaters[..1]).copied().collect();
    for view in 1..=offers + 1 {
        let subject = subject(Kind::Notarize, view, 7);
        for signer in &honest[..n - f - 1] {
            net.at(0, Ev::Vote(1, *signer, vote(&subject, *signer, 0)));
        }
        if view <= offers {
            net.at(10, Ev::Cert(1, cheaters[0], false_announce(n, &subject, &signers, 0)));
        } else {
            net.at(100, Ev::Engine(0, list(n, &subject, &signers)));
        }
    }
    run(&mut net, 600);
    net.sent.iter().filter(|s| s.1 == 0 && s.2 == 1 && s.3 == FILL).map(|s| s.4 / PART).sum()
}

/// The other honest validators of 25 finalize a view in 110 ms, with one vote of a cheater that validator 0 never
/// sees. It hears their votes, but for so many views none of their announcements, and then those of validator 1. A
/// cheater may offer each slot falsely when its votes arrive. Gives the parts in the first answer to validator 0.
fn parts_after_a_lag(views: u64, lie: bool) -> usize {
    let (n, (_, honest, cheaters)) = (25, split(25));
    let mut net = Net::new(n, &honest[..2], Settings::default(), 1);
    let signers: Vec<u32> = honest[1..].iter().chain(&cheaters[..1]).copied().collect();
    for view in 1..=views + 1 {
        for (kind, at) in [(Kind::Notarize, 110 * view), (Kind::Finalize, 110 * view + 55)] {
            let subject = subject(kind, view, 7);
            for signer in &honest[1..] {
                net.at(at, Ev::Vote(0, *signer, vote(&subject, *signer, 0)));
            }
            if view <= views && lie {
                net.at(at, Ev::Cert(0, cheaters[0], false_announce(n, &subject, &signers, 0)));
            }
            if view > views {
                net.at(at, Ev::Engine(1, list(n, &subject, &signers)));
            }
        }
    }
    run(&mut net, 110 * views + 600);
    net.sent.iter().find(|s| s.2 == 0 && s.3 == FILL).expect("an answer").4 / PART
}

#[test]
fn false_offers_use_up_the_pins_of_a_validator_that_lags() {
    for (views, lie, wanted) in [(8, true, "17"), (7, true, "1"), (8, false, "1")] {
        let name = format!("parts for one lacking vote after a lag of {views} views, false offers: {lie}");
        played(&name, &parts_after_a_lag(views, lie).to_string(), wanted);
    }
}

#[test]
fn false_offers_use_up_the_pins_while_no_view_is_finalized() {
    played(
        "parts that travel for one lacking vote, after 16 false offers",
        &parts_sent(25, 16).to_string(),
        "17",
    );
    played(
        "parts that travel for one lacking vote, after 15 false offers",
        &parts_sent(25, 15).to_string(),
        "1",
    );
}

/// Validator 0 of 100 has votes of these signers on a slot that its engine lacks, and those of cheaters to nullify
/// are false. A cheater's false announcement names all validators. Block digests have 48 bytes, and epoch and views
/// two each. Gives the bytes of the ask and of the announcement.
fn ask_drawn(kind: Kind, signers: impl Iterator<Item = u32>) -> String {
    let mut relay: Node = Relay::new(Settings::default(), LAYOUT, 200, 100, Some(0), 48, [1; 32]);
    let mut subject = vec![kind as u8];
    [200, 300].iter().for_each(|number| wire::write_varint(&mut subject, *number));
    if kind != Kind::Nullify {
        wire::write_varint(&mut subject, 299);
        subject.extend([7; 48]);
    }
    for signer in signers {
        let mut shown = vote(&subject, signer, 0).to_vec();
        let at = shown.len() - PART;
        shown[at] ^= u8::from(kind == Kind::Nullify && signer >= 67);
        relay.vote(ms(0), signer, &shown);
    }
    let lie = false_announce(100, &subject, &(0..100).collect::<Vec<u32>>(), 0);
    relay.receive(ms(0), 99, lie.clone());
    relay.tick(ms(25));
    let [Action::Send(99, ask)] = &relay.take()[..] else { panic!("one ask") };
    format!("{} bytes for {}", ask.len(), lie.len())
}

/// With no proposal an engine forms no notarization, and it forms a nullification from 67 valid votes. False votes
/// count in the relay until the engine has blocked their signers.
#[test]
fn a_false_announcement_draws_a_longer_ask() {
    let name = |how| format!("the ask that a false announcement draws, {how}");
    played(
        &name("all votes but the leader's and its own"),
        &ask_drawn(Kind::Notarize, 1..99),
        "846 bytes for 103",
    );
    played(&name("66 votes to nullify"), &ask_drawn(Kind::Nullify, 0..66), "590 bytes for 53");
    let more = ask_drawn(Kind::Nullify, (0..66).chain(67..100));
    played(&name("these and 33 false ones"), &more, "854 bytes for 53");
    played(&name("no vote"), &ask_drawn(Kind::Notarize, 0..0), "62 bytes for 103");
}

/// Four honest holders repeat a list that the engine of validator 4 holds. If its relay has restarted, it does not
/// know this. Then holder 0 and a cheater that shows no vote offer a new list. Gives who is asked first.
fn asked_first(restarted: bool) -> &'static str {
    let (n, signers) = (7, [0, 1, 2, 3, 5]);
    let mut net = Net::new(n, &[0, 1, 2, 3, 4], Settings::default(), 1);
    let old = list(n, &subject(Kind::Nullify, 3, 0), &signers);
    if restarted {
        net.held.entry(4).or_default().insert(Slot { view: 3, kind: Kind::Nullify }, 0);
    } else {
        net.at(0, Ev::Engine(4, old.clone()));
    }
    (0..4).for_each(|holder| net.at(0, Ev::Engine(holder, old.clone())));
    let new = subject(Kind::Notarize, 4, 7);
    (0..3).for_each(|signer| net.at(1900, Ev::Vote(4, signer, vote(&new, signer, 0))));
    net.at(2000, Ev::Engine(0, list(n, &new, &[0, 1, 2, 5, 6])));
    net.at(2050, Ev::Cert(4, 6, false_announce(n, &subject(Kind::Notarize, 4, 8), &signers, 6)));
    run(&mut net, 2100);
    let first = net.sent.iter().find(|s| s.0 > 2000 && s.1 == 4 && s.3 == ASK).expect("an ask");
    if first.2 == 0 { "the holder" } else { "the cheater" }
}

#[test]
fn a_restart_marks_honest_holders() {
    played("asked first after a restart of the relay", asked_first(true), "the cheater");
    played("asked first with no restart", asked_first(false), "the holder");
}

/// A corrupt leader keeps its proposal from validator 1, whose engine so tests no vote. Another cheater shows it a
/// false vote, and the cheaters hand the holder a whole list, with that cheater's valid vote and none of the leader.
/// Validator 1 holds all other votes of the list.
#[test]
fn a_false_vote_under_an_honest_announcement() {
    let (n, signers) = (10, [0, 2, 3, 4, 5, 6, 9]);
    let mut net = Net::new(n, &[0, 1], Settings::default(), 1);
    let subject = subject(Kind::Notarize, 3, 7);
    for signer in signers {
        let mut shown = vote(&subject, signer, 0).to_vec();
        if signer == 9 {
            let at = shown.len() - PART;
            shown[at] ^= 1;
        }
        net.at(0, Ev::Vote(1, signer, shown.into()));
    }
    net.at(10, Ev::Engine(0, list(n, &subject, &signers)));
    run(&mut net, 1000);
    let held = net.holds(1, Slot { view: 3, kind: Kind::Notarize }).is_some();
    let blocked: Vec<Peer> = net.blocked.iter().map(|pair| pair.1).collect();
    let gave = format!("blocked {blocked:?}, the list is {}", if held { "held" } else { "not held" });
    played(
        "a false vote under the announcement of honest validator 0",
        &gave,
        "blocked [], the list is held",
    );
}

/// Validator 0 alone holds a list and repeats it each second. Validator 1 lacks the vote of the corrupt leader 8,
/// and cheater 9 may give it another valid vote than the list has. Gives when validator 1 holds the list.
fn other_vote(listed: &[u8], shown: &[u8]) -> String {
    let (n, signers) = (10, [0, 2, 3, 4, 5, 8, 9]);
    let mut net = Net::new(n, &[0, 1], Settings::default(), 1);
    let subject = subject(Kind::Notarize, 3, 7);
    let with = |bytes: Bytes, part: &[u8]| Bytes::from([&bytes[..bytes.len() - PART], part].concat());
    for signer in [0, 2, 3, 4, 5] {
        net.at(0, Ev::Vote(1, signer, vote(&subject, signer, 0)));
    }
    net.at(0, Ev::Vote(1, 9, with(vote(&subject, 9, 0), shown)));
    let list = with(list(n, &subject, &signers), listed);
    assert!(valid(n, &list) && valid(n, &with(list.clone(), shown)));
    (0..5).for_each(|second| net.at(10 + 1000 * second, Ev::Engine(0, list.clone())));
    run(&mut net, 5000);
    assert!(net.blocked.is_empty());
    match net.holds(1, Slot { view: 3, kind: Kind::Notarize }) {
        Some(at) => format!("held after {}", seconds(at - 10)),
        None => "not held after 5 announcements".into(),
    }
}

/// A valid vote of cheater 9, one for each number.
fn signed(number: u32) -> Vec<u8> {
    let mut out = part(&subject(Kind::Notarize, 3, 7), 9, 0);
    out[8..12].copy_from_slice(&number.to_be_bytes());
    out
}

#[test]
fn another_valid_vote_under_a_claim() {
    let gave = other_vote(&signed(0), &signed(1));
    played(
        "the list of a lone holder, at a peer with another valid vote of a cheater",
        &gave,
        "held after 0.2 s",
    );
    played("at a peer with the vote of the list", &other_vote(&signed(0), &signed(0)), "held after 0.2 s");
}

/// The cheater signs its vote 2^14 times, and takes the two signatures whose prints under a salt of zeros share
/// the most bytes from the start.
#[test]
fn two_valid_votes_with_one_print() {
    let print = |number: u32| {
        let digest = Sha256::hash(&[b"certificate-relay/part", &signed(number)]);
        let all = Sha256::hash(&[b"certificate-relay/fingerprint", &[0; wire::SALT], digest.as_ref()]);
        (all.as_ref()[..8].to_vec(), number)
    };
    let mut prints: Vec<(Vec<u8>, u32)> = (0..1 << 14).map(print).collect();
    prints.sort();
    let shared =
        |pair: &[(Vec<u8>, u32)]| pair[0].0.iter().zip(&pair[1].0).take_while(|(a, b)| a == b).count();
    let pair = prints.windows(2).max_by_key(|pair| shared(pair)).unwrap();
    let gave = other_vote(&signed(pair[0].1), &signed(pair[1].1));
    let name = format!("two votes whose prints share {} bytes under a salt of zeros", shared(pair));
    played(&name, &gave, "held after 0.2 s");
    played("two votes with no search", &other_vote(&signed(0), &signed(1)), "held after 0.2 s");
}

/// The cheaters run up the search of validator 0 for a slot before its list exists, by false offers and refusals.
/// Then all other honest validators hold lists with the votes of all cheaters. Validator 0 is shown none of
/// these, or all but the leader's with other bytes, so that its engine forms nothing. So many cheaters do so,
/// in so many views of corrupt leaders in a row. After 1.4 s all honest validators get the finalization of the view
/// at no charge. Gives the lists that validator 0 draws in a view, in whole tenths, the refusals of honest holders,
/// and the views in which it lacks the list until then.
fn primed(n: usize, liars: usize, other_bytes: bool, views: u64) -> (usize, usize, usize) {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    let names: Vec<u32> = (0..(n - f) as u32).collect();
    let mut lies = BTreeMap::new();
    for view in 1..=views {
        let (real, other) = (subject(Kind::Notarize, view, 7), subject(Kind::Notarize, view, 8));
        let start = 4500 * (view - 1);
        for cheater in &cheaters[..liars] {
            let lie = false_announce(n, &other, &names, *cheater);
            net.at(start, Ev::Cert(0, *cheater, lie.clone()));
            lies.insert(lie.slice(1..33), lie);
        }
        for cheater in cheaters[1..].iter().filter(|_| other_bytes) {
            net.at(start + 2940, Ev::Vote(0, *cheater, vote(&real, *cheater, 9)));
        }
        for holder in &honest[1..] {
            let own = (0..f as u32 + 1).map(|k| 1 + (holder - 1 + k) % (honest.len() as u32 - 1));
            let signers: Vec<u32> = cheaters.iter().copied().chain(own).collect();
            net.at(start + 3000, Ev::Vote(0, *holder, vote(&real, *holder, 0)));
            net.at(start + 3000, Ev::Engine(*holder, list(n, &real, &signers)));
        }
        let last = list(n, &subject(Kind::Finalize, view, 7), &honest);
        honest.iter().for_each(|peer| net.at(start + 4400, Ev::Engine(*peer, last.clone())));
    }
    while net.now < 4500 * views {
        net.step();
        for (to, from, bytes) in std::mem::take(&mut net.inbox) {
            if bytes[0] == ASK {
                let (at, digest) = (net.now + net.lat, bytes.slice(1..33));
                net.at(at, Ev::Cert(from, to, lies[&digest].clone()));
                net.at(at, Ev::Cert(from, to, Message::Refuse { digest }.encode()));
            }
        }
    }
    let to_asker = |tag| net.sent.iter().filter(move |s| s.2 == 0 && s.3 == tag);
    let bytes: usize = to_asker(FILL).map(|s| s.4).sum();
    let late = |view: &u64| !net.held[&0].contains_key(&Slot { view: *view, kind: Kind::Notarize });
    (
        10 * bytes / ((n - f) * PART * views as usize),
        to_asker(REFUSE).count(),
        (1..=views).filter(late).count(),
    )
}

#[test]
fn a_search_that_was_run_up_ahead_of_time() {
    for n in [25, 100] {
        for (other_bytes, how) in [(false, "votes withheld"), (true, "votes with other bytes")] {
            let f = (n - 1) / 3;
            let (tenths, _, late) = primed(n, f, other_bytes, 1);
            assert_eq!(late, 0);
            let gave = format!("{}.{} lists", tenths / 10, tenths % 10);
            played(&format!("an asker draws at N = {n}, {how}"), &gave, "1.9 lists");
            let (_, refused, late) = primed(n, f, other_bytes, f as u64);
            let gave = format!("{refused} refusals, {late} lists lacking");
            played(&format!("the same in {f} views in a row"), &gave, "0 refusals, 0 lists lacking");
        }
    }
}

#[test]
fn one_cheater_that_fails_again_and_again() {
    for n in [25, 100] {
        for (liars, wanted) in [(0, "0.9 lists"), (1, "1.4 lists")] {
            let tenths = primed(n, liars, false, 1).0;
            let gave = format!("{}.{} lists", tenths / 10, tenths % 10);
            played(
                &format!("an asker draws at N = {n}, after the failures of {liars} cheaters"),
                &gave,
                wanted,
            );
        }
    }
}

/// In each of 20 views validator 0 alone holds the list, which lacks one vote at validator 1. All cheaters but one
/// show their votes. All of these, or four of them in turn, offer false lists that lack one vote too. Gives the views
/// in which a timeout passes before the list comes, and the timeouts.
fn fronted(n: usize, fours: bool, seed: u8) -> (u64, u64) {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest[..2], Settings::default(), seed);
    let signers: Vec<u32> = honest[..f + 1].iter().chain(&cheaters).copied().collect();
    let named: Vec<u32> = honest[..f + 2].iter().chain(&cheaters[1..]).copied().collect();
    let mut turn = cheaters[1..].iter().cycle();
    for view in 1..=20 {
        let subject = subject(Kind::Notarize, view, 7);
        for signer in honest[..f + 1].iter().chain(&cheaters[1..]) {
            net.at(3000 * view, Ev::Vote(1, *signer, vote(&subject, *signer, 0)));
        }
        net.at(3000 * view, Ev::Engine(0, list(n, &subject, &signers)));
        for cheater in turn.by_ref().take(if fours { 4 } else { f - 1 }) {
            net.at(3000 * view + 50, Ev::Cert(1, *cheater, false_announce(n, &subject, &named, *cheater)));
        }
    }
    run(&mut net, 63_000);
    let late = |view| (net.holds(1, Slot { view, kind: Kind::Notarize }).unwrap() - 3000 * view) / 200;
    ((1..=20).filter(|view| late(*view) > 0).count() as u64, (1..=20).map(late).sum())
}

#[test]
fn marks_outlast_a_search() {
    for (n, fours, wanted) in [
        (25, false, "1 to 1 views, 1 to 1 timeouts"),
        (25, true, "1 to 1 views, 1 to 1 timeouts"),
        (100, false, "2 to 3 views, 7 to 7 timeouts"),
        (100, true, "8 to 8 views, 8 to 8 timeouts"),
    ] {
        let runs: Vec<(u64, u64)> = (1..=10).map(|seed| fronted(n, fours, seed)).collect();
        let span = |pick: fn(&(u64, u64)) -> u64| {
            format!("{} to {}", runs.iter().map(pick).min().unwrap(), runs.iter().map(pick).max().unwrap())
        };
        let gave = format!("{} views, {} timeouts", span(|run| run.0), span(|run| run.1));
        let how = if fours { "four in turn" } else { "all" };
        played(&format!("false offers by {how} delay 20 lists at N = {n}, 10 seeds"), &gave, wanted);
    }
}
