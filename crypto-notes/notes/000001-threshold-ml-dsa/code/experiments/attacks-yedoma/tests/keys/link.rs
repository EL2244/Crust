//! The lists of the link show the numbers of a leader, with no panel.
use crate::again::{Shown, name, record, resume};
use crate::algebra::{Rows, kept, known_part, solve, solve_bits, values};
use crate::kit::common::replay::{minus, put, recorded};
use crate::kit::{Made, begun, report, signs};
use crate::stores::Held;
use mldsa::{Q, ring};
use seed_engine::k::K;
use seed_engine::keys::sets;
use seed_engine::program::{Family, Program, Ring, Tie, members};
use seed_engine::{Set, fp, hash, rule};
use yedoma::deal::{Lines, Owner};
use yedoma::lines::{key_constant, short_constant};
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

/// For each holder the residues that it knows under each word, modulo q and modulo p, from the seeds of the cheaters
/// alone. A made-up seed stands for the one that they lack.
fn shadows(m: &Made, cheaters: Set) -> Vec<[Vec<Vec<u32>>; 2]> {
    let (held, rid): (Vec<_>, _) =
        (members(cheaters).into_iter().map(|c| Held::of(&m.keys[c])).collect(), name(m));
    let one = |me: usize| {
        let seed = |u: Set| (u, held.iter().find_map(|x| x.seeds.get(&u).copied()).unwrap_or([1; 32]));
        let seeds = sets(m.p.n, m.p.f, 1 << me).into_iter().map(seed).collect();
        let mut keys =
            Held { me, pairs: vec![[0; 32]; m.p.n], seeds }.store(&m.keys[held[0].me], &|_| [0; 64]);
        let (mut party, mut join, mut out) = (begun(&m.p, &mut keys, &[1; 64]).unwrap().0, [0; 32], None);
        party.leave_out(rule::OWN_SALT);
        party.step(&keys, &m.rec.request).unwrap();
        for l in (0..m.p.n).filter(|&l| l != me) {
            let mut mac = [0; 32];
            keys.pair_stream(l, "seed-engine/join", &[&rid, &[l as u8, me as u8]]).squeeze(&mut mac);
            (0..32).for_each(|i| join[i] ^= mac[i]);
        }
        let words = |l: &yedoma::keygen::Layout, run: &mut _, x: &Lines| {
            (0..x.words.len()).map(|w| l.dealing.word(run, x, w, true).to_vec()).collect()
        };
        let mut read = |l: &yedoma::keygen::Layout, run: &mut _| {
            out = Some([words(l, run, &l.slots[0].lines[0]), words(l, run, &l.slots[0].lines[1])])
        };
        party.step_with(&keys, &join, &mut read).unwrap();
        out.unwrap()
    };
    (0..m.p.n).map(one).collect()
}

/// The numbers of the hit holder under one modulus.
struct Numbers {
    modulus: u32,
    tie: Tie,
    /// Each number that the cheaters know.
    known: Vec<Option<u32>>,
    /// For each line the sum of the words that the cheaters know, and the number that they lack. None if another
    /// holder or a set has it.
    lines: Vec<Option<(u32, usize)>>,
    rows: Vec<Vec<u32>>,
}

impl Numbers {
    fn new(m: &Made, cheaters: Set, hit: usize, short: usize, known: &[[Vec<Vec<u32>>; 2]]) -> Numbers {
        let (plan, l) = m.host.layout();
        let (lines, modulus) = (&l.slots[0].lines[short], [Q, fp::MOD][short]);
        let bin =
            l.dealing.bins.iter().position(|b| b.owner == hit && b.inputs.len() == [23, 10][short]).unwrap();
        // The ties follow the vectors of inputs, so a program with as many ties names this one.
        let mut program = Program::new(plan.terms(), plan.parties());
        let side = program.source(Family::All, Ring::Residue, 1);
        let tie = (0..=bin).map(|_| program.tie(side)).last().unwrap();
        let count = plan.count(l.dealing.bins[bin].inputs[0]);
        let mut out = Numbers { modulus, tie, known: vec![None; count], lines: Vec::new(), rows: Vec::new() };
        for run in 0..lines.words[0].len() {
            let (len, mut within) = (lines.words[0][run].2, 0);
            let (at, mut sums, mut lacking) = (out.lines.len(), vec![0; len], None);
            for (w, word) in lines.words.iter().enumerate() {
                // A leader sums over the sets that hold all earlier leaders and not itself.
                let (from, first, hidden) = match l.dealing.entries[word[run].0].owner {
                    Owner::Dealer(d, _, first) => {
                        (d, first, within & !cheaters == 0 && cheaters >> d & 1 == 0)
                    }
                    Owner::Outside(set) => (members(!set & ((1 << m.p.n) - 1))[0], 0, set == cheaters),
                };
                let leads = w < m.p.f && from == hit;
                within |= 1 << from;
                if hidden {
                    lacking = leads.then_some(first);
                    continue;
                }
                for i in 0..len {
                    sums[i] = (sums[i] + known[from][short][w][at + i]) % modulus;
                    out.known[first + i..]
                        .iter_mut()
                        .take(leads as usize)
                        .for_each(|x| *x = Some(known[from][short][w][at + i]));
                }
            }
            out.lines.extend((0..len).map(|i| Some((sums[i], lacking? + i))));
        }
        out
    }

    /// Whether there are as many equations as unknown numbers.
    fn enough(&self) -> bool {
        self.rows.len() >= self.known.iter().filter(|x| x.is_none()).count()
    }

    /// The difference of two notes is the sum of the numbers under the difference of the weights.
    fn add(&mut self, weights: [&[Vec<u32>]; 2], notes: [&[u32]; 2]) {
        let less = |(a, b): (&u32, &u32)| (a % self.modulus + self.modulus - b % self.modulus) % self.modulus;
        for t in 0..notes[0].len() {
            let left = weights[1][t].iter().zip(&weights[0][t]);
            self.rows.push(left.chain([(&notes[1][t], &notes[0][t])]).map(less).collect());
        }
    }

    /// Solves the equations.
    fn solve(&mut self) {
        let (m, all) = (self.modulus as u64, &self.known);
        let cut = |row: &Vec<u32>| {
            let part = row.iter().zip(all).fold(0, |s, (&w, x)| s + w as u64 * x.unwrap_or(0) as u64) % m;
            let left = row.iter().zip(all).filter(|x| x.1.is_none()).map(|x| *x.0);
            left.chain([((row[all.len()] as u64 + m - part) % m) as u32]).collect()
        };
        let (rows, free): (Vec<_>, _) =
            (self.rows.iter().map(cut).collect(), all.iter().filter(|x| x.is_none()).count());
        let mut found = solve(&rows, free, self.modulus).unwrap().into_iter();
        self.known.iter_mut().filter(|x| x.is_none()).for_each(|x| *x = found.next());
    }

    /// The sum of all words of a line whose hidden word is a known number of the hit holder.
    fn sum(&self, line: usize) -> Option<u32> {
        let (sum, at) = self.lines[line]?;
        Some((sum + self.known[at]?) % self.modulus)
    }
}

/// x to a power under 2^23.
fn raised(x: &K, e: u32) -> K {
    (0..23).rev().fold(K::ONE, |s, i| if e >> i & 1 == 1 { s.square().times(x) } else { s.square() })
}

/// The last pair of a dealer's list is linear in the bits of its numbers, sums and quotients, under a mask.
struct Last {
    pair: [K; 2],
    /// The factor of each leaf, in six runs: numbers modulo q and p, then the mask and the quotients of each note.
    factors: Vec<K>,
    starts: Vec<usize>,
    /// The quotients under their masks.
    quotients: [Vec<u8>; 2],
}

impl Last {
    fn read(m: &Made, seen: &Shown, hit: usize, coin: &[u8], weights: &[Vec<Vec<u32>>; 2]) -> Last {
        let plan = m.host.layout().0;
        let dealer = plan.dealers().into_iter().find(|d| d.owner == hit).unwrap();
        let sent = |place| &seen.sent[plan.round(place)][hit][plan.sent_at(place, hit)];
        let mut stream = hash::oracle("seed-engine/coin", &[&name(m), &[2], coin]);
        let bases = [9, 20]
            .map(|sums| (0..sums).map(|_| K::GENERATOR.power(&K::draw(&mut stream).0)).collect::<Vec<_>>());
        let (mut factors, mut starts) = (Vec::new(), Vec::new());
        let run = |factors: &mut Vec<K>, powers: &mut dyn Iterator<Item = K>| {
            factors.extend(powers.map(|x| x.plus(&K::ONE)));
            factors.resize(factors.len().next_multiple_of(64), K::ZERO);
        };
        let doubled = |x: K, count| std::iter::successors(Some(x), |x| Some(x.square())).take(count);
        for (short, bits) in [(0, 23), (1, 10)] {
            let squares: Vec<Vec<K>> = bases[short].iter().map(|&x| doubled(x, bits).collect()).collect();
            let set = |l: usize| {
                (0..squares.len() * bits).filter(move |k| weights[short][k / bits][l] >> (k % bits) & 1 == 1)
            };
            let base = |l| set(l).fold(K::ONE, |s, k| s.times(&squares[k / bits][k % bits]));
            let mut powers: Vec<K> = (0..weights[short][0].len()).map(base).collect();
            starts.push(factors.len());
            for _ in 0..bits {
                run(&mut factors, &mut powers.iter().copied());
                powers.iter_mut().for_each(|x| *x = x.square());
            }
        }
        for (short, bits, modulus, quotient) in [(0, 23, Q, 43), (1, 10, fp::MOD, 31)] {
            let over: Vec<K> = bases[short].iter().map(K::inverse).collect();
            let weight = |i: u32| if i < 10 { 1 << i } else { 1023 << (i - 10) };
            starts.push(factors.len());
            run(&mut factors, &mut over.iter().flat_map(|x| (0..bits).map(move |i| raised(x, weight(i)))));
            starts.push(factors.len());
            run(&mut factors, &mut over.iter().flat_map(|x| doubled(raised(x, modulus), quotient)));
        }
        let (list, g) = (sent(dealer.list), &seen.views[plan.round(dealer.list)][hit]);
        let (mut h, mut coins, mut eq) = (*g, Vec::new(), vec![K::ONE]);
        for (i, part) in list.chunks(64).enumerate() {
            let number = (i as u16 + 1).to_le_bytes();
            let mut s = hash::oracle("seed-engine/link", &[g, &[hit as u8], &number, &h, part]);
            s.squeeze(&mut h);
            coins.push(K::draw(&mut s));
        }
        for s in &coins[coins.len() - dealer.depth..coins.len() - 1] {
            let high: Vec<K> = eq.iter().map(|x| x.times(s)).collect();
            eq = eq.iter().zip(&high).map(|(x, y)| x.plus(y)).chain(high.clone()).collect();
        }
        factors.iter_mut().enumerate().for_each(|(n, x)| *x = x.times(&eq[n / 2]));
        let quotients = [dealer.quotients, dealer.short.3].map(|w| sent(plan.place_of(w)).to_vec());
        Last {
            pair: [64, 32].map(|back| K::decode(&list[list.len() - back..][..32])),
            factors,
            starts,
            quotients,
        }
    }

    /// The numbers modulo p that are left, from the changes of the pair against the record. Even and odd leaves give
    /// one system on bits each.
    fn solve(all: &[Last], [long, short]: &mut [Numbers; 2]) -> Option<()> {
        let (old, mut bits) = (&all[0], vec![Some(false); all[0].factors.len()]);
        let leaf = |k: usize, x: &Numbers, i: usize, l: usize| {
            old.starts[k] + i * x.known.len().next_multiple_of(64) + l
        };
        for (k, x, width) in [(0, &*long, 23), (1, &*short, 10)] {
            for (i, l) in (0..width).flat_map(|i| (0..x.known.len()).map(move |l| (i, l))) {
                bits[leaf(k, x, i, l)] = x.known[l].map(|x| x >> i & 1 == 1);
            }
        }
        for (k, size) in [(2, 9 * 23), (3, 9 * 43), (4, 20 * 10), (5, 20 * 31)] {
            bits[old.starts[k]..][..size].fill(None);
        }
        for side in 0..2 {
            let free: Vec<_> = (side..bits.len()).step_by(2).filter(|&n| bits[n].is_none()).collect();
            let ones: Vec<_> = (side..bits.len()).step_by(2).filter(|&n| bits[n] == Some(true)).collect();
            (free.len() <= 256 * (all.len() - 1)).then_some(())?;
            let row = |now: &Last| {
                let change = |&n: &usize| now.factors[n].plus(&old.factors[n]);
                let mut right =
                    ones.iter().map(change).fold(now.pair[side].plus(&old.pair[side]), |s, x| s.plus(&x));
                for (k, size) in [(0, 9 * 43), (1, 20 * 31)] {
                    let moved =
                        |i: &usize| (now.quotients[k][i / 8] ^ old.quotients[k][i / 8]) >> (i % 8) & 1 == 1;
                    for i in (side..size).step_by(2).filter(moved) {
                        right = right.plus(&now.factors[old.starts[3 + 2 * k] + i]);
                    }
                }
                free.iter().map(change).chain([right]).collect()
            };
            let found = solve_bits(&all[1..].iter().map(row).collect::<Vec<_>>(), free.len())?;
            free.iter().zip(found).for_each(|(&n, x)| bits[n] = Some(x));
        }
        let number = |l| Some((0..10).map(|i| (bits[leaf(1, short, i, l)].unwrap() as u32) << i).sum());
        short.known = (0..short.known.len()).map(number).collect();
        Some(())
    }
}

/// Resumptions on a false first coin each, until the notes give the numbers under both moduli. With list the second
/// coin is false too: the notes give the numbers modulo q, the coefficients that show then give numbers modulo p, and
/// the last pair of the list gives the rest. The holders of also are resumed too. It gives the count of resumptions,
/// and the coefficients of the key that the adversary reads.
fn play(m: &Made, cheaters: Set, (hit, also): (usize, Set), list: bool) -> (usize, Vec<Option<u32>>) {
    let ((plan, l), known, kept) = (m.host.layout(), shadows(m, cheaters), kept(m));
    let mut both = [0, 1].map(|short| Numbers::new(m, cheaters, hit, short, &known));
    let (coins, dealer) = (plan.coins(), plan.dealers().into_iter().find(|d| d.owner == hit).unwrap());
    let (noted, ties) = (plan.round(dealer.gaps), [both[0].tie, both[1].tie]);
    let last = if list { plan.round(dealer.list) } else { noted };
    // The sum of a line modulo q and D give five times s + 4, and the opened fold is s + 4 plus a sum modulo p.
    let (slot, lines) = (&l.slots[0], both[0].lines.len());
    let opened: Vec<_> =
        slot.opened.iter().flat_map(|x| recorded(plan, &m.rec, x.1, plan.count(x.0), 23)).collect();
    let by_long = |long: &Numbers, lane: usize| {
        let whole =
            ring::add(ring::add(opened[lane % lines], key_constant(&l.code)), long.sum(lane % lines)?);
        Some(whole >> (4 * (lane / lines)) & 15)
    };
    let digits =
        |from: usize, to, count| (from..to).map(move |d| recorded(plan, &m.rec, slot.digits[d], count, 1));
    let (low, top): (Vec<_>, Vec<_>) = (digits(0, 6, 2816).collect(), digits(6, 10, 5 * lines).collect());
    let number = |bits: &[Vec<u32>], at: usize| bits.iter().rev().fold(0, |s, x| 2 * s + x[at]);
    let fold =
        |i, lane| fp::sub(fp::reduce(number(&low, i) + 64 * number(&top, lane)), short_constant(&l.code));
    let (mut first, mut lasts, mut fed) = (None, Vec::new(), false);
    for count in 0.. {
        // The first pass tells no lie and resumes no honest holder. It gives the weights of the record.
        let true_coin = &m.rec.replies[plan.round(coins[1])][hit][plan.reply_at(coins[1], hit)];
        let (told, mut weights) = ([[count as u8; 32], [!count as u8; 32]], None);
        let mut lie = |r, replies: &mut [Vec<u8>]| {
            for i in (0..2).filter(|&i| count > 0 && r == plan.round(coins[i])) {
                put(plan, replies, coins[i], &told[i]);
            }
        };
        let mut hook = |_, _: &_, run: &mut seed_engine::run::Run| {
            if run.done() + 1 == noted {
                weights = Some(ties.map(|t| run.weights(t).to_vec()));
            }
        };
        let new =
            resume(m, (cheaters, if count > 0 { 1 << hit | also } else { 0 }), last, &mut lie, &mut hook);
        let (seen, weights) = (if count > 0 { new.unwrap() } else { record(m, last) }, weights.unwrap());
        let note = |place, sums, bits| values(&seen.sent[noted][hit][plan.sent_at(place, hit)], sums, bits);
        let notes = [note(dealer.gaps, 9, 23), note(dealer.short.2, 20, 10)];
        if list {
            lasts.push(Last::read(m, &seen, hit, if count > 0 { &told[1] } else { true_coin }, &weights));
        }
        let Some((w, e)) = &first else {
            first = Some((weights, notes));
            continue;
        };
        (0..2).for_each(|i| both[i].add([&w[i], &weights[i]], [&e[i], &notes[i]]));
        if list && !fed && both[0].enough() {
            both[0].solve();
            for (i, &lane) in kept.iter().enumerate() {
                if let (Some(s), Some((sum, at))) = (by_long(&both[0], lane), both[1].lines[lane]) {
                    both[1].known[at] = Some(fp::sub(fp::sub(fold(i, lane), s), sum));
                }
            }
            fed = true;
        }
        if !list && both.iter().all(Numbers::enough) {
            both.iter_mut().for_each(Numbers::solve);
        } else if !fed || Last::solve(&lasts, &mut both).is_none() {
            continue;
        }
        let value = |(i, &lane): (usize, &usize)| {
            let by_short = |sum| fp::sub(fold(i, lane), sum);
            by_long(&both[0], lane).or(both[1].sum(lane).map(by_short)).map(|x| ring::sub(x, 4))
        };
        return (count, kept.iter().enumerate().map(value).collect());
    }
    unreachable!()
}

/// The judge: the share in percent of the coefficients that are read rightly.
fn right(m: &Made, s: &[Option<u32>]) -> usize {
    let key = m.secret();
    let truth = key.s1[..5].iter().chain(&key.s2[..6]).flatten();
    (100 * s.iter().zip(truth).filter(|x| *x.0 == Some(*x.1)).count() + 1408) / 2816
}

/// Whether these coefficients and t give a key that signs, by linear algebra.
fn completed(m: &Made, s: &[Option<u32>]) -> bool {
    let (a, free): (_, Vec<_>) = (Rows::of(&m.group.a), (0..1280).filter(|&c| s[c].is_none()).collect());
    let equation = |n: usize| {
        let (row, rest) = (a.row(n), minus(&[m.group.t[n / 256][n % 256]], &[s[1280 + n]?])[0]);
        Some(free.iter().map(|&c| row[c]).chain([ring::sub(rest, known_part(&row, s))]).collect())
    };
    solve(&(0..1536).filter_map(equation).collect::<Vec<_>>(), free.len(), Q).is_some_and(|x| {
        let mut s1: Vec<u32> = s[..1280].iter().map(|x| x.unwrap_or(0)).collect();
        free.iter().zip(x).for_each(|(&c, x)| s1[c] = x);
        signs(&m.group, &s1)
    })
}

fn outcome(m: &Made, (count, s): (usize, Vec<Option<u32>>)) -> (usize, usize, bool) {
    (count, right(m, &s), completed(m, &s))
}

/// Among five, the cheaters at these distances after the hit holder fill no panel with it. For each hit holder: the
/// resumptions by notes alone and with the list, and the share of the key. The counts are upper bounds, since the
/// systems on bits do not use that s + 4 is at most 8.
fn plays(after: [usize; 2], expected: [(usize, usize, usize); 5], key: bool) {
    let m = Made::new(&Profile::least(2), 7).1;
    for (hit, (alone, with, share)) in expected.into_iter().enumerate() {
        let cheaters = after.map(|d| 1 << ((hit + d) % 5)).iter().sum();
        let text = format!("cheaters {cheaters:05b}, hit holder {hit}: resumptions, % of the key, key");
        report(
            &format!("notes, {text}"),
            outcome(&m, play(&m, cheaters, (hit, 0), false)),
            (alone, share, key),
        );
        report(
            &format!("notes and list, {text}"),
            outcome(&m, play(&m, cheaters, (hit, 0), true)),
            (with, share, key),
        );
    }
}

#[test]
fn a_leader_after_a_cheater_shows_the_key() {
    plays([2, 4], [63, 66, 66, 66, 63].map(|share| (62, 28, share)), true);
}

#[test]
fn a_leader_after_an_honest_holder_shows_a_third() {
    for after in [[1, 3], [2, 3]] {
        plays(after, [(31, 14, 37), (31, 14, 37), (31, 14, 37), (31, 14, 37), (31, 15, 34)], false);
    }
}

/// The adversary keeps an equal share of s_1 and of s_2 and forgets the rest.
#[test]
fn the_key_takes_more_than_45_percent() {
    let m = Made::new(&Profile::least(2), 7).1;
    let s = play(&m, 0b10010, (2, 0), false).1;
    let cut = |s: &[Option<u32>], percent: usize| {
        let mut left = s.len() * percent / 100;
        s.iter().map(|x| x.filter(|_| left > 0).inspect(|_| left -= 1)).collect::<Vec<_>>()
    };
    let with = |percent| [cut(&s[..1280], percent), cut(&s[1280..], percent)].concat();
    let ends = [45, 46].map(|percent| (right(&m, &with(percent)), completed(&m, &with(percent))));
    report("a share of what the notes show: % of the key, key", ends, [(45, false), (46, true)]);
}

/// Sums from noise agree with 2 or 3% of the key by chance.
#[test]
fn sealed_notes_need_all_holders() {
    let m = Made::new(&Profile::least(2).under(Seals::All), 7).1;
    let text = "sealed, notes, cheaters 10100, hit holder 0: resumptions, % of the key, key";
    let with = |also| outcome(&m, play(&m, 0b10100, (0, also), false));
    report(&format!("control, {text}"), with(0), (62, 2, false));
    report(&format!("control, with one more holder hit, {text}"), with(0b10), (62, 2, false));
    report(&format!("with all honest holders hit, {text}"), with(0b1010), (62, 63, true));
}
