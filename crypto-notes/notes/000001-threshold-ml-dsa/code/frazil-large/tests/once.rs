//! A lying coordinator and two cheaters play random lists, steps, showings, closes and replays. A ledger checks that no
//! attempt is tested twice, that no refused response opens and that no honest party shows a number on a kit twice or
//! lists a coin twice. With absent holders the preparers and slots change from batch to batch, loads are dropped, and
//! signers are shown false keys and polynomials.
mod common;
#[path = "support/forms.rs"]
mod forms;

use common::hand::Hand;
use forms::moved;
use frazil_large::coordinator::{Kept, entry, number, polynomial, response, xor};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::rule::*;
use frazil_large::view::{self, *};
use frazil_large::{Approval, ideal};
use harness::Meter;
use large_engine::hash::{self, Digest};
use std::collections::HashMap;

struct Dice(mldsa::Stream);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        (self.0.byte() as usize + 256 * self.0.byte() as usize) % n
    }
}

/// An attempt and a kit, with the number of their batches.
struct Pair(Name, Kept, Name, usize);

/// The coordinator's side of one list. Positions name an attempt and a kit among the pairs.
struct Play {
    signers: Vec<usize>,
    message: u8,
    coin: Name,
    at: Vec<[usize; 2]>,
    /// The newest digest of each signer, which may differ from Release on. A false coin is not followed.
    d: [Digest; 5],
    picks: Vec<Picked>,
    chains: Vec<Digest>,
    out: Vec<Vec<u8>>,
    answers: Vec<Option<Vec<u8>>>,
    /// Whether all replies so far were true, the keys for the locks of opened bodies, and the first pass.
    fair: bool,
    keys: Vec<Vec<u8>>,
    passed: Option<usize>,
}

#[derive(Default)]
struct Ledger {
    tested: HashMap<usize, usize>,
    shown: HashMap<(usize, usize), usize>,
    coins: HashMap<(Vec<u8>, usize), usize>,
    refused: usize,
    freed: usize,
}

impl Play {
    fn hand(&mut self, h: &mut Hand, ledger: &mut Ledger, rank: usize, message: &[u8]) -> Option<Vec<u8>> {
        let (j, group) = (self.signers[rank], h.w.parties[0].group().clone());
        let approval = Approval::new(&group, &self.signers, b"", &[self.message]);
        let out = h.w.parties[j].sign(approval, message).ok()?;
        for x in self.at.iter().filter(|_| message[0] == NUMBER && j > 1) {
            *ledger.shown.entry((x[1], j)).or_default() += 1;
        }
        if message[0] == LIST && j > 1 {
            *ledger.coins.entry((self.coin.bytes(8), j)).or_default() += 1;
        }
        Some(out)
    }

    /// Reads all answers and puts out the next step. lie changes it for the signers with these bits. With absent holders
    /// a false Release moves the last polynomial in slot 0 alone (how 0), or through the point of its signer (1), or
    /// brings another key (2).
    fn next(
        &mut self,
        h: &Hand,
        pairs: &[Pair],
        ledger: &mut Ledger,
        (lie, how, width): (usize, usize, usize),
    ) -> Option<()> {
        let (p, group, n) = (h.w.p, h.w.parties[0].group(), self.at.len());
        let mut sent: Vec<Vec<u8>> = self.answers.iter_mut().map(|x| x.take().unwrap()).collect();
        let (kind, s) = (self.out[0][0], self.signers.clone());
        let count = |left: usize| if p.chain { vec![left.min(width) as u8] } else { Vec::new() };
        if kind == LIST {
            let (coin, table) = (xor(&sent, 0, 32), view::offsets(group));
            let mu = mldsa::hash::mu(&mldsa::hash::tr(group.pk()), b"", &[self.message]).unwrap();
            let pick = |i: usize| {
                view::picked((group, &table), (&mu, &coin, &self.d[0]), i, &pairs[self.at[i][0]].1.w)
            };
            self.picks = (0..n).map(pick).collect::<Option<_>>()?;
            self.d = [view::number(&self.d[0], &coin, &self.picks); 5];
            self.out = vec![entry(NUMBER, &self.coin, &[&coin]); 5];
        } else if kind == NUMBER {
            let (keys, d) = (xor(&sent, 0, 160), self.d[0]);
            (0..5).for_each(|j| view::wrap(&d, s[j], &keys[32 * j..][..32], &mut sent[j][160..]));
            self.chains = (0..5).map(|j| view::chain(&d, s[j], &keys[32 * j..][..32])).collect();
            let points =
                |i: usize| sent.iter().map(|x| take_point(&x[160 + POINT * i..])).collect::<Vec<_>>();
            let told = |g: usize, i: usize| {
                let by = if lie >> g & 1 == 1 && i == n - 1 && how < 2 { 176 << 56 } else { 0 };
                if !p.absent {
                    return number(&p, &s, &points(i)).wrapping_add(by).to_le_bytes().to_vec();
                }
                let fixed = if how == 0 { [0, 1] } else { [g, (g + 1) % 5] };
                polynomial(&p, &s, &moved(&p, &s, &points(i), fixed, by))
            };
            let told: Vec<Vec<u8>> = (0..5).map(|g| (0..n).flat_map(|i| told(g, i)).collect()).collect();
            let mac =
                |j: usize, g: usize| sent[j][160 + POINT * n + 32 * (g - (j < g) as usize)..][..32].to_vec();
            let tail = |g: usize| {
                let given =
                    view::given(&p, g).into_iter().flat_map(|j| sent[j][160..160 + POINT * n].to_vec());
                given
                    .chain(xor(&(0..5).filter(|j| *j != g).map(|j| mac(j, g)).collect::<Vec<_>>(), 0, 32))
                    .collect()
            };
            let one = |g: usize| {
                let (key, tail) = (&keys[32 * g..][..32 * p.absent as usize], || tail(g));
                let tail = if g < 3 && !p.absent { tail() } else { Vec::new() };
                entry(RELEASE, &self.coin, &[&count(n), key, &told[g], &tail])
            };
            self.out = (0..5).map(one).collect();
            let read = |g: usize| if h.rules & TOLD == 0 { &told[g][..] } else { &[] };
            self.d = core::array::from_fn(|g| view::release(&d, n.min(width), read(g)));
        } else {
            let (mut from, cut) = (0, 160 << p.chain as usize);
            while from < sent[0].len() {
                let to = from + body_bytes(&p.on(pairs[self.at.get(self.keys.len())?[0]].1.slots));
                let parts = sent.iter().map(|x| Some(x.get(from..to)?.to_vec())).collect::<Option<_>>()?;
                self.open(h, pairs, ledger, parts, cut);
                from = to;
            }
            let left = count(n - self.keys.len());
            let more = *left.first().filter(|x| **x > 0)? as usize;
            self.d = self.d.map(|d| view::release(&d, more, &[]));
            self.out = vec![entry(NEXT, &self.coin, &[&left]); 5];
        }
        let at = 11 + (kind == NUMBER && p.chain) as usize;
        let byte = |j: &usize| lie >> j & 1 == 1 && (kind != NUMBER || how == 2);
        (0..5).filter(byte).for_each(|j| self.out[j][at] = self.out[j][at].wrapping_sub(80));
        self.fair &= lie == 0;
        Some(())
    }

    fn open(&mut self, h: &Hand, pairs: &[Pair], ledger: &mut Ledger, mut parts: Vec<Vec<u8>>, cut: usize) {
        let (i, s) = (self.keys.len(), &self.signers);
        let (a, k) = (&pairs[self.at[i][0]], &pairs[self.at[i][1]]);
        (0..5)
            .filter(|_| h.w.p.chain)
            .for_each(|j| view::hide(&self.d[j], i, s[j], &self.chains[j], &mut parts[j]));
        let (sums, mut points) =
            (xor(&parts, 0, cut), parts.iter().map(|x| x[cut..].to_vec()).collect::<Vec<_>>());
        (0..5).for_each(|j| view::lock(&self.d[j], i, s[j], &sums[32 * j..][..32], &mut points[j]));
        (0..5).for_each(|j| self.chains[j] = view::next(&self.chains[j], &sums[cut - 160 + 32 * j..][..32]));
        let z = response(&h.w.p.on(a.1.slots), s, &points, &a.1.e);
        let (pick, (mask, bits)) = (&self.picks[i].pick, &h.w.clear[k.3 + 1].kits[k.2.index]);
        let u = &h.w.clear[a.3].u[a.0.index];
        let truth = ideal::number(&pick.c, &pick.cc, u, h.w.secret.as_ref().unwrap()).wrapping_add(*mask);
        ledger.refused += (z.is_some() && bits[first_cell(truth)] == 0) as usize;
        if z.is_some() || (self.fair && self.passed.is_none()) {
            *ledger.tested.entry(self.at[i][0]).or_default() += 1;
        }
        self.passed = self.passed.or(z.map(|_| i));
        self.keys.push(sums[..160].to_vec());
    }
}

/// The next batch runs without some of two holders, and among all seven on one slot or two.
fn seat(h: &mut Hand, dice: &mut Dice, away: [usize; 2]) {
    let (gone, p) = (dice.below(4), h.w.p);
    let members: Vec<_> = (0..7).filter(|j| (0..2).all(|i| gone >> i & 1 == 0 || *j != away[i])).collect();
    h.w.seat(&members);
    if dice.below(2) == 0 {
        h.w.coordinator.seat(&members, 1).unwrap();
        h.w.here = p.among(&members, 1).unwrap();
    }
}

/// The most tests of one attempt, the most numbers of one honest party on one kit, the refused responses that opened,
/// the counts of tested attempts and of showings that freed one, and the most lists of one honest party on one coin.
fn game([chain, absent]: [bool; 2], rules: u64, seed: u64, moves: usize) -> [usize; 6] {
    let mut h = Hand::on(&Profile { chain, absent, ..Profile::row(5, 7, 2).unwrap() }, rules, seed, 16);
    (0..2).for_each(|j| h.w.parties[j].leave_out((rules | TRUE | ATTEMPT_ONCE | KIT_ONCE | SHOWING, 0)));
    let mut dice = Dice(hash::oracle("dice", &[&seed.to_le_bytes()]));
    let (mut pairs, mut plays, mut ledger) = (Vec::new(), Vec::<Play>::new(), Ledger::default());
    let (mut sent, mut shown, mut stuck) =
        (Vec::<(usize, usize, Vec<u8>)>::new(), Vec::<(usize, Vec<u8>)>::new(), true);
    let (mut away, mut loads, mut dropped) =
        ([5, 6], vec![h.w.coordinator.load().unwrap()], Vec::<Digest>::new());
    for turn in 0..moves {
        if turn % 30 == 0 {
            dropped.drain(..).for_each(|load| h.w.coordinator.unload(&load));
            away = if absent { [2 + dice.below(5), dice.below(7)] } else { away };
            for kits in [false, true].into_iter().filter(|_| turn > 0) {
                if absent {
                    seat(&mut h, &mut dice, away);
                }
                h.w.batch(&mut Meter::new(7), kits).unwrap();
                loads.extend(h.w.coordinator.load().filter(|_| !kits));
            }
            let from = h.w.clear.len() - 2;
            pairs.extend((0..16).map(|_| h.w.coordinator.draw()).map(|(a, kept, k)| Pair(a, kept, k, from)));
        }
        if turn % 7 == 3 {
            let again = [&pairs[pairs.len() - 1].0.batch[..8], &[turn as u8 & 63; 16 * COMMITMENT]].concat();
            h.w.parties.iter_mut().for_each(|p| _ = p.take(&again));
        }
        let (kind, at) = (dice.below(100), plays.len().wrapping_sub(1 + dice.below(12).saturating_sub(9)));
        if at >= plays.len() || kind < 4 || (stuck && kind < 70) {
            shown.iter().rev().take(15 * dice.below(2)).for_each(|y| _ = h.w.parties[y.0].sign(None, &y.1));
            let out = [2 + dice.below(5), dice.below(7)];
            let out = if absent && dice.below(4) > 0 { away } else { out };
            let signers: Vec<usize> = (0..7).filter(|j| *j != out[0] && *j != out[1]).take(5).collect();
            let (loose, mut at, mut coin) = (dice.below(4) == 0, Vec::<[usize; 2]>::new(), None);
            let tested: Vec<usize> =
                plays.iter().rev().take(3).flat_map(|x| x.at[..x.keys.len()].iter().map(|y| y[0])).collect();
            for round in 0..200 {
                let mut x = [0; 3].map(|_| pairs.len() - 1 - dice.below(24.min(pairs.len())));
                x[0] = if tested.is_empty() || round > 30 { x[0] } else { tested[dice.below(tested.len())] };
                x[2] = if chain { x[2] } else { x[0] };
                let free = |j: &usize| h.w.parties[*j].free(&pairs[x[0]].0, &pairs[x[1]].2, &pairs[x[2]].0);
                let all = [0, 1, 2].map(|i| loose || signers.iter().all(|j| free(j)[i]));
                coin = coin.or((all[2] && (chain || (all[0] && all[1]))).then_some(pairs[x[2]].0));
                let new = loose || at.iter().all(|y| y[0] != x[0] && y[1] != x[1]);
                if at.len() < 1 + 2 * chain as usize && all[0] && all[1] && new && (chain || all[2]) {
                    at.push([x[0], x[1]]);
                }
            }
            let (Some(coin), group, set) =
                (coin.filter(|_| !at.is_empty()), h.w.parties[0].group(), h.w.p.put_set(&signers))
            else {
                continue;
            };
            let named: Vec<_> = at.iter().map(|x| (pairs[x[0]].1.d, pairs[x[1]].2)).collect();
            let names = at.iter().flat_map(|x| [pairs[x[0]].0, pairs[x[1]].2]).skip(!chain as usize);
            let list = entry(LIST, &coin, &[&names.flat_map(|n| n.bytes(8)).collect::<Vec<_>>(), &set]);
            let message = dice.below(3) as u8;
            let mu = mldsa::hash::mu(&mldsa::hash::tr(group.pk()), b"", &[message]).unwrap();
            let d = [view::list(group, &set, &mu, &coin, &named); 5];
            let (picks, chains, keys, passed) = Default::default();
            let (out, answers) = (vec![list; 5], vec![None; 5]);
            plays.push(Play {
                signers,
                message,
                coin,
                at,
                d,
                picks,
                chains,
                out,
                answers,
                fair: true,
                keys,
                passed,
            });
            let old = entry(CLOSE, &plays[plays.len().saturating_sub(9)].coin, &[]);
            (0..7 * (plays.len() > 9) as usize).for_each(|j| _ = h.w.parties[j].sign(None, &old));
            stuck = false;
            continue;
        }
        let (x, rank, some) = (&mut plays[at], dice.below(5), dice.below(12) == 0);
        let j = x.signers[rank];
        match kind {
            ..=79 if x.passed.is_none() || kind < 20 => {
                for r in (0..5).filter(|r| !some || *r == rank) {
                    if x.answers[r].is_none() {
                        let message = x.out[r].clone();
                        x.answers[r] = x.hand(&mut h, &mut ledger, r, &message);
                        sent.push((at, r, message));
                    }
                }
                let lie = [31, 31, 1 << rank, dice.below(32), 0][dice.below(30).min(4)];
                let lie = if absent && x.out[0][0] == NUMBER && dice.below(5) == 0 { 31 } else { lie };
                let (all, how) =
                    (x.answers.iter().all(Option::is_some), if absent { dice.below(3) } else { 0 });
                stuck = (!all && !some)
                    || (all && x.next(&h, &pairs, &mut ledger, (lie, how, 1 + dice.below(3))).is_none());
            }
            ..=88 if !x.keys.is_empty() => {
                let i = x.passed.unwrap_or(0).saturating_sub((dice.below(2) == 0) as usize);
                for r in (0..5).filter(|r| dice.below(8) > 0 || *r == rank) {
                    let show = entry(SHOW, &x.coin, &[&[i as u8], &x.keys[i][32 * r..][..32]]);
                    let party = &mut h.w.parties[x.signers[r]];
                    let before = party.held()[0];
                    let good = party.sign(None, &show).is_ok();
                    ledger.freed += (good && x.signers[r] > 1 && party.held()[0] > before) as usize;
                    shown.push((x.signers[r], show));
                }
                stuck = true;
            }
            ..=95 if !sent.is_empty() => {
                let (at, r, message) = sent[sent.len() - 1 - dice.below(sent.len().min(40))].clone();
                let again = plays[at].hand(&mut h, &mut ledger, r, &message);
                let first = plays[at].out[r] == message && plays[at].answers[r].is_none();
                plays[at].answers[r] = if first { again } else { plays[at].answers[r].take() };
            }
            _ if absent && dice.below(8) == 0 => {
                let batch = loads[pairs[x.at[0][0]].3 / 2];
                _ = h.w.parties[j].sign(None, &entry(DROP, &Name { batch, index: 0 }, &[]));
                dropped.push(batch);
            }
            _ if some => _ = h.w.parties[j].sign(None, &entry(SPEND + dice.below(2) as u8, &x.coin, &[])),
            _ => _ = h.w.parties[j].sign(None, &entry(CLOSE, &x.coin, &[])),
        }
    }
    let most = [ledger.tested.values().max(), ledger.shown.values().max(), ledger.coins.values().max()]
        .map(|x| *x.unwrap_or(&0));
    [most[0], most[1], ledger.refused, ledger.tested.len(), ledger.freed, most[2]]
}

fn holds(absent: bool) {
    for chain in [false, true] {
        let all: Vec<_> = (0..3).map(|seed| game([chain, absent], 0, seed, 400)).collect();
        println!("{chain} {absent} {all:?}");
        assert!(all.iter().all(|x| x[..3] == [1, 1, 0] && x[3] > 12 && (x[4] > 2) == chain && x[5] == 1));
    }
}

#[test]
fn no_attempt_is_tested_twice_and_no_refused_response_opens() {
    holds(false);
}

#[test]
fn the_same_holds_with_absent_holders() {
    holds(true);
}

const SEEN: [(bool, u64, usize); 6] = [
    (false, ATTEMPT_ONCE, 0),
    (true, SHOWING, 0),
    (true, LATER, 0),
    (false, KIT_ONCE, 1),
    (false, TRUE, 2),
    (true, COIN_ONCE, 5),
];

fn sees(absent: bool, rules: &[(bool, u64, usize)]) {
    for &(chain, rule, at) in rules {
        let found = (0..4).find(|seed| game([chain, absent], rule, *seed, 400)[at] > (at != 2) as usize);
        println!("{chain} {absent} {rule} {found:?}");
        assert!(found.is_some());
    }
}

#[test]
fn the_ledger_sees_a_dropped_rule() {
    sees(false, &SEEN);
}

#[test]
fn the_ledger_sees_these_rules_with_absent_holders() {
    sees(true, &SEEN);
}

#[test]
fn the_ledger_sees_the_rules_on_polynomials() {
    sees(true, &[(false, OWN_POINT, 2), (false, TOLD, 2), (false, DIGEST, 2), (true, TOLD, 2)]);
}
