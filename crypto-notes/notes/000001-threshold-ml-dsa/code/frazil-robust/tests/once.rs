//! A lying coordinator and one cheater play random lists, steps, showings, disputes, closes and replays. A ledger checks that no
//! attempt opens under two challenges and that no honest party masks a kit twice or begins two lists on one coin.
mod common;

use common::World;
use common::play::{Play, stock};
use frazil::view::Name;
use frazil_robust::letter::{CLOSE, DISMISS, LANES, LIST, NEXT, PLACES, SHOW, SPEND};
use frazil_robust::rule::{DISTINCT, FREE, HELD, KIT_MARK, SHOWING};
use frazil_robust::stock::Mark;
use harness::seed::Seeds;
use seed_engine::program::members;
use std::collections::{HashMap, HashSet};

struct Dice(mldsa::Stream);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        (self.0.byte() as usize + 256 * self.0.byte() as usize) % n
    }
}

#[derive(Default)]
struct Ledger {
    /// The positions that each party has named in each list, and the masks of each kit at each honest party.
    named: HashMap<(usize, usize), usize>,
    kits: HashMap<([u8; 64], usize, usize), usize>,
    /// The lists on each coin at each honest party.
    coins: HashMap<([u8; 64], usize, usize), usize>,
    /// The number and the attempts of the list that a party has begun on a coin.
    lists: HashMap<(usize, Vec<u8>), (usize, Vec<Name>)>,
    /// The lists and positions at which each attempt opened. Each of them has its own challenge.
    opened: HashMap<([u8; 64], usize), HashSet<[usize; 2]>>,
    /// The attempts whose responses opened.
    responses: Vec<Name>,
}

impl Ledger {
    fn answered(&mut self, x: &Play, at: usize, j: usize, message: &[u8]) {
        if message[0] == LIST {
            let attempts = x.positions.iter().map(|p| p.0).collect();
            self.lists.insert((j, x.part(LIST, &[])[1..].to_vec()), (at, attempts));
        }
        let (named, count) = (self.named.entry((at, j)).or_insert(0), (message[0] == NEXT && j > 0) as usize);
        for kit in x.positions[*named..][..count * message[11] as usize].iter().map(|p| p.1) {
            *self.kits.entry((kit.batch, kit.index, j)).or_insert(0) += 1;
            *named += 1;
        }
        *self.coins.entry((x.coin.batch, x.coin.index, j)).or_insert(0) +=
            (message[0] == LIST && j > 0) as usize;
    }

    fn open(&mut self, attempt: Name, at: [usize; 2], response: bool) {
        let new = self.opened.entry((attempt.batch, attempt.index)).or_default().insert(at);
        self.responses.extend((new && response).then_some(attempt));
    }

    /// Hands a showing to party j. The points of (Z2) of one honest party open a response beside those of the cheater.
    fn show(&mut self, w: &mut World, j: usize, letter: &[u8]) -> bool {
        let good = w.parties[j].take(None, letter).is_ok();
        if good && j > 0 && letter[0] == PLACES {
            let ((at, attempts), i) = (&self.lists[&(j, letter[1..11].to_vec())], letter[11] as usize);
            self.open(attempts[i], [*at, i], true);
        }
        good
    }
}

/// The most challenges under which one attempt opened, the most masks of one kit at one honest party, and the counts of
/// lists that passed and of showings that freed the next attempt. A refused position up to the first pass has opened
/// too, since it shows the result of the test. Last comes the most lists on one coin at one honest party.
fn game(rules: u64, seed: u64, moves: usize) -> [usize; 5] {
    let mut dice = Dice(seed_engine::hash::oracle("dice", &[&seed.to_le_bytes()]));
    let mut w = World::dealt(1, Seeds::Run(seed), true).small(9);
    w.coins = 24;
    w.parties.iter_mut().for_each(|p| p.leave_out((rules, 0)));
    w.parties[0].leave_out((rules | FREE | DISTINCT | SHOWING | HELD | KIT_MARK, 0));
    let (mut items, mut plays, mut sent) = ([vec![], vec![], vec![]], Vec::<Play>::new(), vec![]);
    let (mut ledger, mut shown) = (Ledger::default(), Vec::<(usize, Vec<u8>)>::new());
    let (mut freed, mut stuck, mut calm, mut again) = (0, false, false, false);
    for turn in 0..moves {
        if turn % 40 == 0 {
            stock(&mut w).into_iter().zip(&mut items).for_each(|(new, all)| all.extend(new));
            let old = plays.len().saturating_sub(12);
            plays[..old]
                .iter()
                .for_each(|x| (0..4).for_each(|j| drop(w.parties[j].take(None, &x.part(DISMISS, &[])))));
        }
        let recent =
            |dice: &mut Dice, all: &[Name], n: usize| all[all.len() - 1 - dice.below(n.min(all.len()))];
        // A calm list goes on with no other move until it opens or fails. Old showings may then come again, and a calm
        // list on free items follows them. The kind 50 goes on with a list, 0 starts one, and 90 replays showings.
        let open = calm && !stuck && !plays[plays.len() - 1].opened.is_empty();
        calm &= !stuck && !open;
        let (kind, back) = match (calm, again, open && dice.below(2) == 0) {
            (true, ..) => (50, 0),
            (_, true, _) => (0, 0),
            (.., true) => (90, 0),
            _ => (dice.below(100), dice.below(12).saturating_sub(8)),
        };
        let at = plays.len().wrapping_sub(1 + back);
        if at >= plays.len()
            || kind < 6
            || (stuck && kind < 60)
            || (plays[at].passed().is_some() && kind < 20)
        {
            let [loose, old, twice] = [3, 6, 5].map(|n| !again && dice.below(n) == 0);
            (stuck, calm, again) = (false, again || dice.below(2) == 0, false);
            let signers = 15 & !(1 << dice.below(4));
            let mut positions = Vec::new();
            for _ in 0..200 {
                let aim = !ledger.responses.is_empty() && dice.below(2) == 0;
                let (among, count) = if aim { (&ledger.responses, 3) } else { (&items[0], 12) };
                let a = recent(&mut dice, among, count);
                let pair = (a, recent(&mut dice, &items[1], 24));
                let mut fits = |j: usize| {
                    let held = w.parties[j].inside().1;
                    let marks = (held.attempt(&a).map(|x| x.0.mark), held.kit(&pair.1).map(|x| x.0.1));
                    marks.0.is_some_and(|m| m == Mark::Free || loose)
                        && marks.1.is_some_and(|m| m == Mark::Free || old)
                };
                let new = positions.iter().all(|x: &(Name, Name)| x.0 != a && x.1 != pair.1);
                if positions.len() < 4 && (new || twice) && members(signers & !1).into_iter().all(&mut fits) {
                    positions.push(pair);
                }
            }
            let coin =
                if dice.below(10) == 0 { recent(&mut dice, &items[2], 24) } else { items[2].remove(0) };
            items[2].push(coin);
            plays.push(Play::new(&w, signers, &[dice.below(3) as u8], coin, &positions));
            continue;
        }
        let (x, rank) = (&mut plays[at], dice.below(3));
        let (j, waits) = (members(x.signers)[rank], x.answers.iter().any(Option::is_none));
        let some = !calm && dice.below(10) == 0;
        match kind {
            ..=84 if waits => {
                for r in (0..3).filter(|&r| !some || r == rank) {
                    let j = members(x.signers)[r];
                    if x.answers[r].is_none() && x.hand(&mut w, r).is_ok() {
                        sent.push((j, at, x.out.clone()));
                        ledger.answered(x, at, j, &x.out);
                    }
                }
                stuck = !some && x.answers.iter().any(Option::is_none);
                if x.answers.iter().all(Option::is_some) {
                    let from = x.opened.len();
                    stuck = !x.read(&w);
                    let live = |i: usize| x.opened[i].z.is_some() || x.passed().is_none_or(|p| i <= p);
                    for i in (from..x.opened.len()).filter(|&i| live(i)) {
                        ledger.open(x.positions[i].0, [at, i], x.opened[i].z.is_some());
                    }
                }
            }
            ..=84 if x.passed().is_none() || kind < 25 => {
                let (mut reply, left) = (x.reply.clone(), x.positions.len() - x.named - x.asked);
                if some && !reply.is_empty() {
                    reply[0] ^= 1;
                }
                x.step(&w, left.min(1 + dice.below(3)), &reply);
            }
            ..=88 if !x.opened.is_empty() && kind % 3 > 0 => {
                stuck = true;
                let position = x.passed().map_or(0, |i| i.saturating_sub((dice.below(3) == 0) as usize));
                let more = position + 1 < x.opened.len() && dice.below(2) == 0;
                let (kind, rest) = [(SHOW, &[][..]), (PLACES, &[]), (LANES, &[7; 32])][dice.below(3)];
                for r in (0..3).filter(|&r| dice.below(6) > 0 || r == rank) {
                    let (j, show) = (members(x.signers)[r], x.show(kind, position, r, rest));
                    let lists = w.parties[j].held()[3];
                    let good = ledger.show(&mut w, j, &show);
                    let (closed, held) = (w.parties[j].held()[3] < lists, w.parties[j].inside().1);
                    let next = x.positions.get(position + 1).and_then(|p| held.attempt(&p.0));
                    freed +=
                        (good && j > 0 && closed && next.is_some_and(|a| a.0.mark == Mark::Free)) as usize;
                    shown.extend(good.then_some((j, show)));
                    // The list is held now, and (Z2) asks for the next body that was sent.
                    if more {
                        ledger.show(&mut w, j, &x.show(PLACES, position + 1, r, &[]));
                    }
                }
            }
            ..=90 if !x.opened.is_empty() || kind > 88 => {
                again = true;
                shown.iter().rev().take(12).for_each(|x| _ = ledger.show(&mut w, x.0, &x.1))
            }
            ..=88 | 91..=92 => {
                let other = &plays[dice.below(plays.len())];
                let (x, known) =
                    (&plays[at], other.opened.iter().flat_map(|o| o.keys.iter()).collect::<Vec<_>>());
                if !known.is_empty() {
                    let key = known[dice.below(known.len())];
                    let show = x.part([SHOW, PLACES][dice.below(2)], &[&[dice.below(4) as u8], key]);
                    ledger.show(&mut w, j, &show);
                }
            }
            ..=96 if !sent.is_empty() => {
                let (j, at, message) = sent[dice.below(sent.len())].clone();
                let approval = plays[at].approval(&w);
                if w.parties[j].take(approval, &message).is_ok() {
                    assert!(
                        message[0] == NEXT && message.len() != 76,
                        "a List or a first Step was answered twice"
                    );
                    ledger.answered(&plays[at], at, j, &message);
                }
            }
            _ if some => drop(w.parties[j].take(None, &x.part(SPEND, &[&[dice.below(3) as u8]]))),
            97 => drop(w.parties[j].take(None, &x.dispute(dice.below(x.opened.len() + 1), rank, 1))),
            _ => drop(w.parties[j].take(None, &x.part(CLOSE, &[]))),
        }
    }
    let most = |x: Vec<usize>| x.into_iter().max().unwrap_or(0);
    let passed = plays.iter().filter(|x| x.passed().is_some()).count();
    [
        most(ledger.opened.values().map(HashSet::len).collect()),
        most(ledger.kits.into_values().collect()),
        passed,
        freed,
        most(ledger.coins.into_values().collect()),
    ]
}

#[test]
fn no_attempt_kit_or_coin_serves_twice() {
    let all: Vec<_> = (0..4).map(|seed| game(0, seed, 900)).collect();
    println!("{all:?}");
    assert!(all.iter().all(|x| x[0] == 1 && x[1] == 1 && x[2] > 2 && x[3] > 2 && x[4] == 1));
}

#[test]
fn the_ledger_sees_a_dropped_rule() {
    let sees = |(rule, at): (u64, usize)| (0..8).find(|&seed| game(rule, seed, 900)[at] > 1);
    let rules = [(FREE, 0), (DISTINCT, 0), (SHOWING, 0), (HELD, 0), (KIT_MARK, 1)];
    let found = std::thread::scope(|s| rules.map(|x| s.spawn(move || sees(x))).map(|x| x.join().unwrap()));
    assert!(found.iter().all(Option::is_some), "{found:?}");
}
