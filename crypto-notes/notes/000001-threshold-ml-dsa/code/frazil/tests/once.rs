//! A lying coordinator and one cheater play random lists, steps, showings, closes and replays, while applications
//! approve early, late or never and take approvals back. A ledger checks that no attempt opens under two challenges,
//! that no honest party masks a kit twice, and that it sends no body and no term for a key with no approval.
mod common;

use common::World;
use common::play::Play;
use frazil::Approval;
use frazil::coordinator::entry;
use frazil::items::Order;
use frazil::profile::{Form, Profile};
use frazil::rule::{APPROVAL, APPROVED_LIST, APPROVED_MESSAGE, DISTINCT, FORGET, FREE, KIT_MARK, SHOWING};
use frazil::view::{CLOSE, COMMITMENT, LIST, Name, SPEND, STEP};
use harness::{Meter, seed::Seeds};
use seed_engine::program::members;
use seed_engine::wire;
use std::collections::{HashMap, HashSet};

struct Dice(mldsa::Stream);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        (self.0.byte() as usize + 256 * self.0.byte() as usize) % n
    }
}

/// The positions that each party has named in each list, and the masks of each kit at each honest party.
#[derive(Default)]
struct Masks {
    named: HashMap<(usize, usize), usize>,
    kits: HashMap<([u8; 64], usize, usize), usize>,
}

impl Masks {
    fn answered(&mut self, x: &Play, at: usize, j: usize, message: &[u8]) {
        let (named, count) = (self.named.entry((at, j)).or_insert(0), (message[0] == STEP && j > 0) as usize);
        for kit in x.positions[*named..][..count * message[11] as usize].iter().map(|p| p.1) {
            *self.kits.entry((kit.batch, kit.index, j)).or_insert(0) += 1;
            *named += 1;
        }
    }
}

/// Whether an answer to a message holds more than the terms of List or Mask.
fn releases(three: bool, message: &[u8], answer: &[u8]) -> bool {
    message[0] == STEP && answer.len() > three as usize * wire::bytes(message[11] as usize, 49)
}

/// Hands a showing to party j. An honest party sends one rest at most for a coin.
fn show_to(w: &mut World, j: usize, show: &[u8], rests: &mut HashMap<(usize, Vec<u8>), Vec<u8>>) -> bool {
    let answer = w.parties[j].sign(None, show);
    let sent = j > 0 && w.rules == 0 && answer.as_ref().is_ok_and(|x| !x.is_empty());
    assert!(!sent || rests.insert((j, show[1..11].to_vec()), show[12..].to_vec()).is_none(), "a second rest");
    answer.is_ok()
}

/// The most challenges under which one attempt opened, the most masks of one kit at one honest party, and the counts of
/// opened attempts, of showings that freed an attempt and of releases by an honest party whose approval did not stand.
fn game((form, late): (Form, bool), rules: u64, seed: u64, moves: usize) -> [usize; 5] {
    game_on(Profile::row(form, 3, 4, 1).unwrap().with_late_approval(late), rules, seed, moves)
}

fn game_on(p: Profile, rules: u64, seed: u64, moves: usize) -> [usize; 5] {
    let (form, late) = (p.form, p.late);
    let three = form == Form::Three;
    // The top bit of the profile admits lists with the index first.
    let forms = p.encode()[4] >= 128;
    let (mut approved, mut early) = (HashSet::new(), 0);
    let mut dice = Dice(seed_engine::hash::oracle("dice", &[&seed.to_le_bytes()]));
    let mut w = World::ideal(&p, Seeds::Run(seed), rules);
    w.parties[0].leave_out((rules | FREE | DISTINCT | SHOWING | FORGET | KIT_MARK | APPROVAL, 0));
    let (mut items, mut plays, mut sent) = ([vec![], vec![], vec![]], Vec::<Play>::new(), vec![]);
    let (mut opened, mut ledger, mut shown) =
        (HashMap::new(), Masks::default(), Vec::<(usize, Vec<u8>)>::new());
    let (mut freed, mut stuck, mut answered, mut rests) = (0, false, Vec::new(), HashMap::new());
    for turn in 0..moves {
        if turn % 40 == 0 {
            let order = Order { attempts: 8, kits: 16 * three as usize, coins: 24, short: false, turn: 0 };
            w.batch(&mut Meter::new(4), &order).unwrap();
            (0..3).for_each(|k| {
                (0..w.coordinator.free()[k]).for_each(|_| items[k].push(w.coordinator.draw(k)))
            });
        }
        // The commitments of a held batch come again, with other values.
        if turn % 7 == 3 {
            let batch = items[0][items[0].len() - 1 - dice.below(16.min(items[0].len()))].batch;
            let again = [&batch[..8], &[turn as u8 & 63; 8 * COMMITMENT]].concat();
            w.parties.iter_mut().for_each(|p| _ = p.take(&again));
        }
        let recent =
            |dice: &mut Dice, all: &[Name], n: usize| all[all.len() - 1 - dice.below(n.min(all.len()))];
        let (kind, back) = (dice.below(100), dice.below(12).saturating_sub(8));
        let at = plays.len().wrapping_sub(1 + back);
        if at >= plays.len()
            || kind < 6
            || (stuck && kind < 60)
            || (plays[at].passed().is_some() && kind < 20)
        {
            let (loose, old, twice) = (dice.below(3) == 0, dice.below(6) == 0, dice.below(10) == 0);
            stuck = false;
            let signers = 15 & !(1 << dice.below(4));
            let mut positions = Vec::new();
            for _ in 0..200 {
                let aim = !answered.is_empty() && dice.below(2) == 0;
                let a = recent(&mut dice, if aim { &answered } else { &items[0] }, if aim { 3 } else { 12 });
                let pair = (a, if three { recent(&mut dice, &items[1], 24) } else { a });
                let free = |j: usize| w.parties[j].free(&a, &pair.1);
                let held = |j: usize| {
                    (loose && w.parties[j].attempt(&a).is_some(), old && w.parties[j].kit(&pair.1).is_some())
                };
                let fits = |j| (free(j)[0] || held(j).0) && (free(j)[1] || held(j).1 || !three);
                let new = positions.iter().all(|x: &(Name, Name)| x.0 != a && (!three || x.1 != pair.1));
                if positions.len() < 4 && (new || twice) && members(signers & !1).into_iter().all(fits) {
                    positions.push(pair);
                }
            }
            let coin =
                if dice.below(10) == 0 { recent(&mut dice, &items[2], 24) } else { items[2].remove(0) };
            items[2].push(coin);
            let play = Play::new(&w, signers, &[dice.below(3) as u8], coin, &positions);
            plays.push(if forms { play.formed(dice.below(3) > 0) } else { play });
            continue;
        }
        let other = plays.len() - 1 - dice.below(4.min(plays.len()));
        let (another, x, rank) = (plays[other].first, &mut plays[at], dice.below(3));
        let (j, waits) = (members(x.signers)[rank], x.answers.iter().any(Option::is_none));
        let some = dice.below(10) == 0;
        match kind {
            ..=84 if waits => {
                for r in (0..3).filter(|&r| !some || r == rank) {
                    let j = members(x.signers)[r];
                    // When bodies are due, the application approves this list, or its message for a recent list, or
                    // this list for another message, or nothing.
                    if late && x.out[0] == STEP && (!three || x.named > x.sent) {
                        let (how, group) = (dice.below(12).saturating_sub(8), w.parties[j].group().clone());
                        let message = if how == 2 { &b"other"[..] } else { &x.message };
                        let approval = Approval::new(&group, x.signers, b"", message).unwrap();
                        let list = if how == 1 { (other, another) } else { (at, x.first) };
                        if how < 3 && w.parties[j].approve(approval, &list.1).is_ok() && how < 2 {
                            approved.insert((list.0, j));
                        }
                    }
                    // A List comes with an announcement or with an approval.
                    x.announced = late && dice.below(5) > 0;
                    if x.answers[r].is_none() && x.hand(&mut w, r).is_ok() {
                        if x.out[0] % 5 == LIST && !x.announced {
                            approved.insert((at, j));
                        }
                        let released = releases(three, &x.out, x.answers[r].as_ref().unwrap());
                        early += (j > 0 && released && !approved.contains(&(at, j))) as usize;
                        sent.push((j, at, x.out.clone()));
                        ledger.answered(x, at, j, &x.out);
                    }
                }
                stuck = !some && x.answers.iter().any(Option::is_none);
                if x.answers.iter().all(Option::is_some) {
                    let from = x.opened.len();
                    stuck = !x.read(&w);
                    let live = |i: usize| x.opened[i].1.is_some() || x.passed().is_none_or(|p| i <= p);
                    for i in (from..x.opened.len()).filter(|&i| live(i)) {
                        let name = (x.positions[i].0.batch, x.positions[i].0.index);
                        *opened.entry(name).or_insert(0) += 1;
                        answered.extend(x.opened[i].1.is_some().then_some(x.positions[i].0));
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
            ..=88 if !x.opened.is_empty() => {
                stuck = true;
                let position = x.passed().map_or(0, |i| i.saturating_sub((dice.below(3) == 0) as usize));
                for r in (0..3).filter(|&r| dice.below(6) > 0 || r == rank) {
                    let (j, show) = (members(x.signers)[r], x.show(position, r));
                    let lists = w.parties[j].held()[3];
                    let good = show_to(&mut w, j, &show, &mut rests);
                    let any = x.positions[position + 1..].iter().any(|p| w.parties[j].free(&p.0, &p.1)[0]);
                    freed += (good && any && j > 0 && w.parties[j].held()[3] < lists) as usize;
                    shown.push((j, show));
                }
            }
            89..=90 => shown.iter().rev().take(12).for_each(|x| _ = show_to(&mut w, x.0, &x.1, &mut rests)),
            ..=88 | 91..=92 => {
                let other = &plays[dice.below(plays.len())];
                let (x, known) =
                    (&plays[at], other.opened.iter().flat_map(|o| o.0.iter().flatten()).collect::<Vec<_>>());
                if !known.is_empty() {
                    let key = known[dice.below(known.len())];
                    let show = entry(x.shows(), &x.coin, &[&[dice.below(4) as u8], key]);
                    show_to(&mut w, j, &show, &mut rests);
                }
            }
            ..=96 if !sent.is_empty() => {
                let (j, at, message) = sent[dice.below(sent.len())].clone();
                let approval = plays[at].approval(&w);
                if let Ok(answer) = w.parties[j].sign(approval, &message) {
                    assert!(
                        message[0] == STEP && message.len() != 76,
                        "a List or a first Step was answered twice"
                    );
                    early += (j > 0 && releases(three, &message, &answer) && !approved.contains(&(at, j)))
                        as usize;
                    ledger.answered(&plays[at], at, j, &message);
                }
            }
            97 if some => {
                w.parties[j].withdraw();
                approved.retain(|x| x.1 != j);
            }
            97 => {
                w.parties[j].decline(&x.first);
                approved.remove(&(at, j));
            }
            _ if some => drop(w.parties[j].sign(None, &entry(SPEND, &x.coin, &[&[dice.below(3) as u8]]))),
            _ => drop(w.parties[j].sign(None, &entry(CLOSE, &x.coin, &[]))),
        }
    }
    // Each rest left under a key that a pass has shown.
    let passed = |key| plays.iter().flat_map(|x| &x.opened).any(|o| o.1.is_some() && o.0[1].contains(key));
    assert!(rests.values().all(passed) && (rules != 0 || rests.is_empty() != forms));
    let most = |x: Vec<usize>| x.into_iter().max().unwrap_or(0);
    [
        most(opened.values().copied().collect()),
        three as usize * most(ledger.kits.into_values().collect()),
        opened.len(),
        freed,
        early,
    ]
}

#[test]
fn no_attempt_opens_twice_and_no_kit_masks_twice() {
    for (form, late) in [(Form::Three, false), (Form::Two, false), (Form::Three, true), (Form::Two, true)] {
        let all: Vec<_> = (0..4).map(|seed| game((form, late), 0, seed, 900)).collect();
        assert!(all.iter().all(|x| x[4] == 0));
        println!("{form:?} {all:?}");
        assert!(
            all.iter().all(|x| x[0] == 1 && x[1] == (form == Form::Three) as usize && x[2] > 2 && x[3] > 2)
        );
    }
}

#[test]
#[cfg(feature = "sealed")]
fn the_same_holds_on_sealed_keys() {
    for (form, late) in [(Form::Three, false), (Form::Two, false), (Form::Three, true), (Form::Two, true)] {
        let p = Profile::row(form, 3, 4, 1).unwrap().with_guards(frazil::sealed::Guards::All);
        let p = p.with_late_approval(late);
        let all: Vec<_> = (0..4).map(|seed| game_on(p, 0, seed, 900)).collect();
        assert!(all.iter().all(|x| x[4] == 0));
        assert!(
            all.iter().all(|x| x[0] == 1 && x[1] == (form == Form::Three) as usize && x[2] > 2 && x[3] > 2)
        );
        let (rule, at) = if late { (APPROVAL, 4) } else { (FREE, 0) };
        assert!((0..8).any(|seed| game_on(p, rule, seed, 900)[at] > 1));
    }
}

#[test]
fn the_ledger_sees_a_dropped_rule() {
    for (form, rule, at) in [
        (Form::Three, FREE, 0),
        (Form::Two, FREE, 0),
        (Form::Two, SHOWING, 0),
        (Form::Two, FORGET, 0),
        (Form::Three, KIT_MARK, 1),
        (Form::Three, APPROVAL, 4),
        (Form::Three, APPROVED_LIST, 4),
        (Form::Three, APPROVED_MESSAGE, 4),
        (Form::Two, APPROVAL, 4),
        (Form::Two, APPROVED_LIST, 4),
        (Form::Two, APPROVED_MESSAGE, 4),
    ] {
        let found = (0..8).find(|&seed| game((form, at == 4), rule, seed, 900)[at] > 1);
        println!("{form:?} {rule} {found:?}");
        assert!(found.is_some());
    }
}

#[test]
#[cfg(feature = "levers")]
fn so_it_is_with_the_index_first() {
    for form in [Form::Three, Form::Two] {
        let p = Profile::row(form, 3, 4, 1).unwrap().with_levers(frazil::levers::INDEX);
        let pick = |seed: u64| if seed < 2 { p } else { p.with_all_levers() };
        let all: Vec<_> = (0..4).map(|seed| game_on(pick(seed), 0, seed, 900)).collect();
        let masks = (form == Form::Three) as usize;
        assert!(
            all.iter().all(|x| x[0] == 1 && x[1] == masks && x[2] > 2 && x[3] > 1 && x[4] == 0),
            "{all:?}"
        );
        for rule in [FREE, SHOWING, FORGET].into_iter().take(3 - 2 * masks) {
            assert!((0..8).any(|seed| game_on(p, rule, seed, 900)[0] > 1), "{rule}");
        }
    }
}
