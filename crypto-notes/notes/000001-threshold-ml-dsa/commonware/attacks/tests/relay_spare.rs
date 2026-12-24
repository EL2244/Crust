//! False offers and spare lists against true relays, on the toy engine and net of the relay's own tests, as in
//! relay.rs. A spare list is a true notarization of a lower view that only the cheaters could form, with no
//! finalization above it. Links take 50 ms, and cheaters choose when their messages arrive.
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
use net::*;

const TOP: u64 = 300;
const START: u64 = 70_000;

/// Validator 1 alone holds the notarization of view TOP from START on. The other honest validators have the honest
/// votes of this list. If marked, answers of the holder were lost on bad links before. relay.rs has other ways to
/// mark it.
struct Play {
    n: usize,
    net: Net,
    cheaters: Vec<Peer>,
    victims: Vec<Peer>,
    signers: Vec<u32>,
}

impl Play {
    fn new(n: usize, marked: bool, keep: u64) -> Play {
        let f = (n - 1) / 3;
        let (honest, cheaters): (Vec<Peer>, Vec<Peer>) = (0..n as Peer).partition(|i| (*i as usize) < n - f);
        let net = Net::new(n, &honest, Settings { keep: ms(keep), ..Settings::default() }, 1);
        let signers = honest[1..=f + 1].iter().chain(&cheaters).copied().collect();
        let victims = honest.iter().copied().filter(|i| *i != 1).collect();
        let mut play = Play { n, net, cheaters, victims, signers };
        if marked {
            play.net.lossy_until = 2000;
            play.net.at(0, Ev::Engine(1, play.list(200)));
        }
        for (victim, signer) in
            play.victims.iter().flat_map(|v| honest[1..=f + 1].iter().map(move |s| (*v, *s)))
        {
            play.net.at(
                START - 2000,
                Ev::Vote(victim, signer, vote(&subject(Kind::Notarize, TOP, 7), signer, 0)),
            );
        }
        play.net.at(START, Ev::Engine(1, play.list(TOP)));
        play
    }

    fn list(&self, view: u64) -> Bytes {
        list(self.n, &subject(Kind::Notarize, view, 7), &self.signers)
    }

    fn lie(&self, cheater: Peer) -> Bytes {
        let names: Vec<u32> = (0..self.signers.len() as u32).collect();
        false_announce(self.n, &subject(Kind::Notarize, TOP, 8), &names, cheater)
    }

    fn send_all(&mut self, at: u64, from: Peer, bytes: Bytes) {
        self.victims.iter().for_each(|victim| self.net.at(at, Ev::Cert(*victim, from, bytes.clone())));
    }

    /// The true announcement of a spare list, and the answer with all its parts.
    fn offer(&self, view: u64) -> (Bytes, Bytes) {
        let (list, t) = (self.list(view), self.signers.len());
        let mut relay: Node = Relay::new(Settings::default(), LAYOUT, 5, self.n, Some(0), 32, [0; 32]);
        assert!(relay.broadcast(ms(0), list.clone()));
        let [Action::Broadcast(announced)] = &relay.take()[..] else { panic!("one announcement") };
        let mut parts = Vec::new();
        wire::write_bits(&mut parts, &vec![true; t]);
        parts.extend(&list[list.len() - t * PART..]);
        (announced.clone(), Message::Fill { digest: announced.slice(1..33), parts: parts.into() }.encode())
    }

    /// The other honest validators hold a nullification of the view, on their votes and that of one cheater. The
    /// holder pulls it too.
    fn nullified(mut self) -> Play {
        let voters: Vec<u32> = self.victims.iter().chain(&self.cheaters[..1]).copied().collect();
        let certificate = list(self.n, &subject(Kind::Nullify, TOP, 0), &voters);
        self.victims
            .iter()
            .for_each(|victim| self.net.at(START - 1000, Ev::Engine(*victim, certificate.clone())));
        self
    }

    /// One cheater starts the search just before the holder's offer comes. Gives the time of the second round.
    fn begin(&mut self) -> u64 {
        self.send_all(START + 24, self.cheaters[0], self.lie(self.cheaters[0]));
        START + 249
    }

    /// Two cheaters with no mark are asked in this round. Gives the time of the next one.
    fn pass(&mut self, round: u64, ahead: &mut Vec<Peer>) -> u64 {
        ahead.drain(..2).for_each(|liar| self.send_all(round - 1, liar, self.lie(liar)));
        round + 200
    }

    /// A spare list is spent. The server offers it and stays silent, so the holder is asked for it just before the
    /// round, which then asks two marked liars. These may refuse just before the holder is free, so that the next
    /// round starts at once and asks them again. The server then answers ahead of the holder, and loses its mark.
    fn spend(&mut self, round: u64, view: u64, server: Peer, liars: [Peer; 2], refuse: bool) -> u64 {
        let (announced, filled) = self.offer(view);
        self.send_all(round - 226, server, announced);
        self.net.at(round - 52, Ev::Engine(1, self.list(view)));
        self.send_all(round + 98, server, filled);
        for liar in liars {
            self.send_all(round - 1, liar, self.lie(liar));
            if refuse {
                let digest = self.lie(liar).slice(1..33);
                self.send_all(round + 97, liar, Message::Refuse { digest }.encode());
                self.send_all(round + 97, liar, self.lie(liar));
            }
        }
        round + if refuse { 297 } else { 200 }
    }

    /// The longest wait in ms from START, and the other lists that validator 0 fetched before.
    fn end(mut self, until: u64) -> String {
        while self.net.now < until {
            self.net.step();
            self.net.inbox.clear();
        }
        assert!(self.net.blocked.iter().all(|(_, blocked)| self.cheaters.contains(blocked)));
        let got = |victim| self.net.holds(victim, Slot { view: TOP, kind: Kind::Notarize });
        let all: Option<Vec<u64>> = self.victims.iter().map(|victim| got(*victim)).collect();
        let before = got(0).unwrap_or(until);
        let others = self.net.held[&0].values().filter(|at| (START..before).contains(at)).count();
        let wait = all.map_or("not held".into(), |all| format!("{} ms", all.iter().max().unwrap() - START));
        format!("{wait} after {others} other lists")
    }
}

/// Cheaters with no mark stand ahead of the holder, one in the first round and two in each later one. When fewer
/// than two are left, a spare list is spent.
fn held_back(mut play: Play, spares: u64, refuse: bool) -> String {
    let cheaters = play.cheaters.clone();
    let (mut round, mut ahead, mut spent) = (play.begin(), cheaters[1..].to_vec(), 0);
    while ahead.len() >= 2 || spent < spares {
        if ahead.len() >= 2 {
            round = play.pass(round, &mut ahead);
        } else {
            let server = cheaters[2 + spent as usize % 4];
            round = play.spend(round, 10 + spent, server, [cheaters[0], cheaters[1]], refuse);
            ahead.push(server);
            spent += 1;
        }
    }
    play.end(round + 2000)
}

/// The same, and each cheater takes a turn ahead of the holder: once it has been asked in a round, it offers a
/// higher slot just before each of two turns. After that, so many cheaters each send a false finalization just before
/// a turn, which then leaves the holder out, and are blocked. Spare lists keep the rounds from the holder meanwhile.
fn in_turns(n: usize, blocks: usize) -> String {
    let mut play = Play::new(n, true, 60_000);
    let (cheaters, names): (_, Vec<u32>) = (play.cheaters.clone(), (0..play.signers.len() as u32).collect());
    let f = cheaters.len();
    // From its first such offer until its turn has timed out.
    let duty = |j: usize| (START + 223 + 200 * j as u64, START + 624 + 200 * j as u64);
    for (j, k) in (0..f).flat_map(|j| [(j, 0), (j, 1)]) {
        let higher = subject(Kind::Notarize, TOP + 1 + 2 * j as u64 + k, 8);
        play.send_all(duty(j).0 + 200 * k, cheaters[j], false_announce(n, &higher, &names, cheaters[j]));
    }
    let stop = |j: usize| if (4..4 + blocks).contains(&j) { duty(f + j - 3).0 - 3 } else { u64::MAX };
    for j in 4..4 + blocks {
        let closing = subject(Kind::Finalize, 2 * TOP + j as u64, 8);
        let mut forged = list(n, &closing, &names).to_vec();
        let last = forged.len() - PART;
        forged[last] ^= 1;
        play.send_all(stop(j), cheaters[j], false_announce(n, &closing, &names, cheaters[j]));
        play.send_all(stop(j), cheaters[j], forged.into());
    }
    let (mut round, mut ahead, mut spent) = (play.begin(), cheaters[1..].to_vec(), 0);
    while round < duty(f + blocks).0 + 200 {
        if ahead.len() >= 2 {
            round = play.pass(round, &mut ahead);
        } else {
            let idle = |j: &usize| (duty(*j).1 < round || duty(*j).0 > round + 297) && stop(*j) > round + 900;
            let free: Vec<Peer> =
                (0..f).filter(idle).map(|j| cheaters[j]).filter(|c| !ahead.contains(c)).collect();
            let server = free[if free.len() >= 4 { spent % 2 } else { 0 }];
            round = play.spend(
                round,
                10 + spent as u64,
                server,
                [free[free.len() - 2], free[free.len() - 1]],
                true,
            );
            ahead.push(server);
            spent += 1;
        }
    }
    play.end(round + 2000)
}

/// These cheaters do not aim at the turns, and a turn reaches the holder. variants/relay-turns-stretch.out shows
/// what the spare lists buy with no turns: the holder keeps a list for the time keep, but always the newest 16 and never more than 64, and a list that
/// it has dropped comes only with a repeat, which the toy engine does not make.
#[test]
fn refusals_stretch_what_a_spare_list_buys() {
    for n in [25, 37, 64, 100] {
        for (marked, spares, refuse, keep) in [
            (true, 0, true, 60),
            (true, 1, true, 60),
            (true, 31, true, 60),
            (true, 31, false, 60),
            (true, 63, true, 60),
            (true, 64, true, 60),
            (true, 15, true, 2),
            (true, 16, true, 2),
            (false, 31, true, 60),
        ] {
            let how = format!("marked: {marked}, {spares} spare lists, refusals: {refuse}, keep {keep} s");
            played(
                &format!("a list is held back at N = {n}, {how}"),
                &held_back(Play::new(n, marked, 1000 * keep), spares, refuse),
                &format!("{} ms after 0 other lists", if marked { 529 } else { 354 }),
            );
        }
    }
}

#[test]
fn each_cheater_takes_a_turn_ahead_of_the_holder() {
    let waits = [
        (25, [2129, 3, 2929, 5]),
        (37, [2929, 4, 4529, 8]),
        (64, [4729, 6, 8129, 15]),
        (100, [7129, 10, 12_929, 24]),
    ];
    for (n, [wait, spares, longer, more]) in waits {
        for (blocks, wait, spares) in [(0, wait, spares), ((n - 1) / 3 - 4, longer, more)] {
            let name =
                format!("a list is held back at N = {n} by cheaters that take the turns, {blocks} blocked");
            played(&name, &in_turns(n, blocks), &format!("{wait} ms after {spares} other lists"));
        }
    }
}

#[test]
fn turns_do_not_reach_a_list_below_a_held_slot() {
    let waits = [
        (25, [954, 1_451, 13_361, 10_354, 26_065, 7_009]),
        (37, [1_354, 1_851, 13_761, 10_754, 26_465, 7_409]),
        (64, [2_354, 2_651, 14_561, 11_554, 27_265, 8_209]),
        (100, [3_554, 3_851, 15_761, 12_754, 28_465, 9_409]),
    ];
    for (n, [none, one, with, without, longest, short]) in waits {
        for (spares, refuse, keep, wanted) in [
            (0, true, 60, Some(none)),
            (1, true, 60, Some(one)),
            (31, true, 60, Some(with)),
            (31, false, 60, Some(without)),
            (63, true, 60, Some(longest)),
            (64, true, 60, None),
            (15, true, 2, Some(short)),
            (16, true, 2, None),
        ] {
            let how = format!("{spares} spare lists, refusals: {refuse}, keep {keep} s");
            let wait = wanted.map_or("not held".into(), |wait| format!("{wait} ms"));
            played(
                &format!("a list of a nullified view is held back at N = {n}, {how}"),
                &held_back(Play::new(n, true, 1000 * keep).nullified(), spares, refuse),
                &format!("{wait} after {spares} other lists"),
            );
        }
    }
}
