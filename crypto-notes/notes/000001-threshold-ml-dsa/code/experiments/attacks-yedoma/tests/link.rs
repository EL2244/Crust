//! A copy of a dealer of a batch shows its numbers: through replies that they take in, through the notes of the link and
//! through its last list.
mod bits;
mod kit;
mod resume;
use bits::Bits;
use kit::common::hand::Ask;
use kit::common::replay::{divide, minus, plus, preimage, put, scaled, solve};
use kit::*;
use mldsa::{Poly, Q, ring};
use resume::*;
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::program::members;
use seed_engine::run::Run;
use seed_engine::{Set, fq, wire};
use yedoma::deal::{Lines, Owner};
use yedoma::items::{New, Order};
use yedoma::layout::{Layout, number};
use yedoma::lines::{mix, nonce_constant, rounding_constant};
use yedoma::profile::{GAMMA1, LOW, Profile};
use yedoma::sealed::Seals;
use yedoma::sign::Stage;
use zeroize::Zeroizing;

/// Known bits and their values.
type Pattern = (u32, u32);

/// The patterns of u that fit u xor (u + delta mod q) = x, by the carries of the sum.
fn narrowed(old: &[Pattern], delta: u32, x: u32) -> Vec<Pattern> {
    let mut out = Vec::new();
    for (&(mask, value), wrap) in old.iter().flat_map(|p| [(p, 0), (p, 1)]) {
        let a = delta + 8191 * wrap;
        let carries = (x ^ a) & ((1 << 23) - 1) | wrap << 23;
        let (mut m, mut v, mut good) = (mask, value, carries & 1 == 0 && a < 1 << 23);
        for i in 0..23 {
            let (bit, carry, next) = (a >> i & 1, carries >> i & 1, carries >> (i + 1) & 1);
            if bit == carry {
                good &= next == bit;
            } else if m >> i & 1 == 1 {
                good &= v >> i & 1 == next;
            } else {
                (m, v) = (m | 1 << i, v | next << i);
            }
        }
        if good && !out.contains(&(m, v)) {
            out.push((m, v));
        }
    }
    out
}

/// A shift whose bits differ from the carries where these are known and the bit of u is not.
fn chosen((mask, value): Pattern, coins: u32) -> u32 {
    let (mut a, mut carry) = (0, Some(0));
    for i in 0..23 {
        let known = mask >> i & 1 == 1;
        let bit = if known { value >> i & 1 } else { carry.map_or(coins >> i & 1, |c| 1 - c) };
        carry = known.then_some(bit);
        a |= bit << i;
    }
    a % Q
}

/// All numbers that fit the patterns and the lists so far, once six bits or fewer are open.
fn listed_out(patterns: &[Pattern], seen: &[(u32, u32)]) -> Vec<u32> {
    let mut out = Vec::new();
    if patterns.iter().all(|p| p.0.count_ones() >= 17) {
        for &(mask, value) in patterns {
            let free: Vec<u32> = (0..23).filter(|i| mask >> i & 1 == 0).collect();
            let fill = |x: u32| free.iter().enumerate().fold(value, |u, (b, i)| u | (x >> b & 1) << i);
            let fits = |&u: &u32| u < Q && seen.iter().all(|&(delta, x)| u ^ ring::add(u, delta) == x);
            out.extend((0..1 << free.len()).map(fill).filter(fits));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Among nine the copy is told D' plus a chosen shift, and lists its number plus this shift under the old mask. It
/// gives the numbers that are right after each resumption. Holder 4 is among the copies.
fn absorbed(p: &Profile, copies: Set, resumptions: usize) -> Vec<usize> {
    let (made, hit) = (Made::new(p, 3).1, 4);
    let d = Done::new(&mut made.world(3), &order(9, 0, New { turn: 0, slot: 0 }, 0), 0);
    let (plan, opened) = (&d.plan, &d.layout.slots[0].1.rounding.as_ref().unwrap().opened);
    let digits = &numbers(&d.layout, plan).into_iter().rfind(|x| x.owner == hit).unwrap().digits;
    let (first, truth) = (listed(plan, &recorded(&made, &d), digits, hit), entered(&made, &d, hit, digits));
    // With nine attempts the lanes of dealer i are those of piece i.
    let place = plan.place_of_public(opened[hit].1);
    let told = residues(&d.rec.replies[plan.round(place)][0][plan.reply_at(place, 0)], LOW, true);
    let (mut patterns, mut seen, mut left) = (vec![vec![(0, 0)]; LOW], vec![vec![]; LOW], vec![vec![]; LOW]);
    let mut coins = below([1; 64], true);
    let mut one = |_| {
        let mut shift = |l: usize| {
            let (left, patterns): (&Vec<u32>, &Vec<Pattern>) = (&left[l], &patterns[l]);
            let split = |delta: &u32| {
                left.iter()
                    .map(|&u| u ^ ring::add(u, *delta))
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
            };
            if left.len() > 1 {
                coins.by_ref().take(64).max_by_key(split).unwrap()
            } else {
                let [pick, bits] = [0, 0].map(|_| coins.next().unwrap());
                chosen(*patterns.get(pick as usize % patterns.len().max(1)).unwrap_or(&(0, 0)), bits)
            }
        };
        let (shifts, mut bytes): (Vec<u32>, _) = ((0..LOW).map(&mut shift).collect(), Vec::new());
        wire::put_values(&mut bytes, &plus(&told, &shifts), 23);
        let mut edit = |r, replies: &mut [Vec<u8>]| {
            if r == plan.round(place) {
                put(plan, replies, place, &bytes);
            }
        };
        let shown = again(&made, &d, (copies, 0), plan.ready(digits[0]), &mut no_move, &mut edit);
        let now = listed(plan, &shown.sent, digits, hit);
        for l in 0..LOW {
            patterns[l] = narrowed(&patterns[l], shifts[l], first[l] ^ now[l]);
            seen[l].push((shifts[l], first[l] ^ now[l]));
            left[l] = listed_out(&patterns[l], &seen[l]);
        }
        (0..LOW).filter(|&l| left[l] == [truth[l]]).count()
    };
    (0..resumptions).map(&mut one).collect()
}

#[test]
fn numbers_that_take_in_a_reply_show() {
    let (p, sealed) = (Profile::least(4), Profile::least(4).under(Seals::All));
    let what = "nine, no cheater: right numbers of the 1,536 that take in D', after each resumption";
    report(&format!("{what}, one copy"), absorbed(&p, 1 << 4, 5), vec![0, 66, 990, 1511, 1536]);
    report(&format!("control, {what}, sealed, one good guard"), absorbed(&sealed, 255, 5), vec![0; 5]);
    report(
        &format!("{what}, sealed, no good guard"),
        absorbed(&sealed, 511, 5),
        vec![0, 63, 1009, 1502, 1536],
    );
}

/// Solves the first n random rows modulo q on four threads. None if there are fewer or a block is singular. A block has
/// 32 columns, so that sums of products stay under 2^52.
fn solve_many(mut rows: Vec<Vec<u32>>, n: usize) -> Option<Vec<u32>> {
    rows.get(n - 1)?;
    for from in (0..n).step_by(32) {
        let to = n.min(from + 32);
        let (top, below) = rows[from..].split_at_mut(to - from);
        for c in from..to {
            let first = (c - from..to - from).find(|&r| top[r][c] != 0)?;
            top.swap(c - from, first);
            let one = scaled(&top[c - from], fq::inverse(top[c - from][c]));
            top.iter_mut().for_each(|row| *row = minus(row, &scaled(&one, row[c])));
            top[c - from] = one;
        }
        let clear = |row: &mut Vec<u32>| {
            let mut sum: Vec<u64> = row[to..].iter().map(|&x| x as u64).collect();
            for (first, &k) in top.iter().zip(&row[from..to]) {
                sum.iter_mut().zip(&first[to..]).for_each(|(a, &b)| *a += (Q - k) as u64 * b as u64);
            }
            row[to..].iter_mut().zip(sum).for_each(|(a, b)| *a = ring::reduce(b));
        };
        let part = below.len() / 4 + 1;
        std::thread::scope(|s| {
            below.chunks_mut(part).for_each(|x| drop(s.spawn(|| x.iter_mut().for_each(clear))))
        });
    }
    let mut x = vec![0; n];
    for c in (0..n).rev() {
        let to = n.min(c / 32 * 32 + 32);
        x[c] = (to..n).fold(rows[c][n], |s, i| ring::sub(s, ring::mul(rows[c][i], x[i])));
    }
    Some(x)
}

/// The copies are told other first coins. The notes of the hit one move by sums of its numbers under other weights, nine
/// modulo q and 20 modulo p. It gives the numbers under one modulus, or None if the equations do not fix them.
fn noted(
    made: &Made,
    d: &Done,
    (hit, copies): (usize, Set),
    long: bool,
    resumptions: usize,
) -> Option<Vec<u32>> {
    let (plan, all, rid) = (&d.plan, numbers(&d.layout, &d.plan), &d.rec.views[0]);
    let (coin, dealer) = (plan.coins()[0], plan.dealers().into_iter().find(|x| x.owner == hit).unwrap());
    let (note, sums, modulus) = if long { (dealer.gaps, 9, Q) } else { (dealer.short.2, 20, 1021) };
    let rows = |coin: &[u8], sent: &Rounds| {
        let w = weights(plan, &all, rid, coin);
        let e = residues(&sent[plan.round(note)][hit][plan.sent_at(note, hit)], sums, long);
        let own = all.iter().filter(|x| x.owner == hit && x.long == long);
        let row = |t: usize| own.clone().flat_map(|x| w[x.tie][t].clone()).chain([e[t]]).collect();
        (0..sums).map(row).collect::<Vec<Vec<u32>>>()
    };
    let old = rows(&d.rec.replies[plan.round(coin)][hit][plan.reply_at(coin, hit)], &recorded(made, d));
    let one = |k: usize| {
        let other = &hash::digest("another coin", &[&k.to_le_bytes()])[..32];
        let mut edit = |r, replies: &mut [Vec<u8>]| {
            if r == plan.round(coin) {
                put(plan, replies, coin, other);
            }
        };
        let shown = again(made, d, (copies, 0), plan.round(note), &mut no_move, &mut edit);
        let less = |(a, b): (&Vec<u32>, &Vec<u32>)| {
            a.iter().zip(b).map(|(a, b)| (a + modulus - b) % modulus).collect()
        };
        rows(other, &shown.sent).iter().zip(&old).map(less).collect::<Vec<Vec<u32>>>()
    };
    let (rows, count) = (each(resumptions, one).into_iter().flatten().collect(), old[0].len() - 1);
    if long { solve_many(rows, count) } else { solve(rows, count, 1021) }
}

/// For judges: all numbers of a dealer under one modulus.
fn dealt(made: &Made, d: &Done, j: usize, long: bool) -> Vec<u32> {
    let all = numbers(&d.layout, &d.plan);
    all.iter()
        .filter(|x| x.owner == j && x.long == long)
        .flat_map(|x| entered(made, d, j, &x.digits))
        .collect()
}

fn same(a: &[u32], b: &[u32]) -> usize {
    a.iter().zip(b).filter(|x| x.0 == x.1).count()
}

/// A batch among three with one new part, K or F, under leader 1.
fn part(p: &Profile, kept: bool) -> (Made, Done) {
    let (made, new) = (Made::new(p, 5).1, vec![New { turn: 1, slot: 0 }]);
    let (kept, fresh) = if kept { (new, vec![]) } else { (vec![], new) };
    let d = Done::new(&mut made.world(5), &Order { online: 0, kept, fresh, attempts: vec![], gates: 0 }, 0);
    (made, d)
}

#[test]
fn the_notes_of_the_link_show_all_numbers() {
    let (p, sealed) = (Profile::least(1), Profile::least(1).under(Seals::All));
    for (kept, long, count, after) in
        [(false, true, 610, 68), (true, true, 908, 101), (false, false, 15, 1), (true, false, 17, 1)]
    {
        let right = |p: &Profile, copies, resumptions| {
            let (made, d) = part(p, kept);
            noted(&made, &d, (1, copies), long, resumptions).map(|x| same(&x, &dealt(&made, &d, 1, long)))
        };
        let (modulus, kind) = (if long { "q" } else { "p" }, if kept { "K" } else { "F" });
        let what = format!(
            "notes among three, a part {kind}, no cheater: right numbers of the {count} modulo {modulus}"
        );
        report(&format!("{what}, one copy, resumptions {after}"), right(&p, 0b010, after), Some(count));
        report(&format!("control, {what}, one resumption less"), right(&p, 0b010, after - 1), None);
        report(&format!("control, {what}, sealed, one good guard"), right(&sealed, 0b011, after), Some(0));
        report(&format!("{what}, sealed, no good guard"), right(&sealed, 0b111, after), Some(count));
    }
}

/// x to a power under 2^23.
fn raised(x: &K, e: u32) -> K {
    x.power(&[e as u64, 0, 0, 0])
}

/// The factor w^eta + 1 of each leaf of a dealer, zero where a leaf holds no bit.
fn leaves(d: &Done, hit: usize, coins: [&[u8]; 2]) -> Vec<K> {
    let (plan, all, rid) = (&d.plan, numbers(&d.layout, &d.plan), &d.rec.views[0]);
    let (weights, mut stream) =
        (weights(plan, &all, rid, coins[0]), hash::oracle("seed-engine/coin", &[rid, &[2], coins[1]]));
    let bases = [9, 20]
        .map(|sums| (0..sums).map(|_| K::GENERATOR.power(&K::draw(&mut stream).0)).collect::<Vec<_>>());
    let mut out = Vec::new();
    let mut run = |powers: Vec<K>| {
        out.extend(powers.iter().map(|x| x.plus(&K::ONE)));
        out.resize(out.len().next_multiple_of(64), K::ZERO);
    };
    for x in all.iter().filter(|x| x.owner == hit) {
        let (bases, w) = (&bases[!x.long as usize], &weights[x.tie]);
        let base = |l| (0..bases.len()).fold(K::ONE, |s, t| s.times(&raised(&bases[t], w[t][l])));
        let mut powers: Vec<K> = (0..plan.count(x.digits[0])).map(base).collect();
        for _ in &x.digits {
            run(powers.clone());
            powers.iter_mut().for_each(|x| *x = x.square());
        }
    }
    for (long, bits, modulus, quotient) in [(true, 23, Q, 43), (false, 10, 1021, 31)] {
        if all.iter().any(|x| x.owner == hit && x.long == long) {
            let over: Vec<K> = bases[!long as usize].iter().map(K::inverse).collect();
            let weight = |i: u32| if i < 10 { 1u32 << i } else { 1023 << (i - 10) };
            run(over.iter().flat_map(|x| (0..bits).map(|i| raised(x, weight(i)))).collect());
            let doubled =
                |x: &K| std::iter::successors(Some(raised(x, modulus)), |x| Some(x.square())).take(quotient);
            run(over.iter().flat_map(doubled).collect());
        }
    }
    out
}

/// The last pair of a list, and the weight of each pair of leaves in it.
fn last_pair(list: &[u8], depth: usize, g: &Digest, hit: usize) -> ([K; 2], Vec<K>) {
    let (mut h, mut coins) = (*g, Vec::new());
    for (i, part) in list.chunks(64).enumerate() {
        let mut s =
            hash::oracle("seed-engine/link", &[g, &[hit as u8], &(i as u16 + 1).to_le_bytes(), &h, part]);
        s.squeeze(&mut h);
        coins.push(K::draw(&mut s));
    }
    let mut eq = vec![K::ONE];
    for s in &coins[coins.len() - depth..coins.len() - 1] {
        let high: Vec<K> = eq.iter().map(|x| x.times(s)).collect();
        eq = eq.iter().zip(&high).map(|(x, y)| x.plus(y)).chain(high.clone()).collect();
    }
    ([64, 32].map(|back| K::decode(&list[list.len() - back..][..32])), eq)
}

/// The copies are told other second coins. The bits of leader 1 stay, and the last pair of its list is linear in them
/// under the old masks. It gives the count of bits, the first resumption after which all are fixed, and the right
/// numbers modulo q and p.
fn last_list(p: &Profile, kept: bool, copies: Set, most: usize) -> (usize, Option<[usize; 3]>) {
    let ((made, d), hit) = (part(p, kept), 1);
    let (plan, dealer) = (&d.plan, d.plan.dealers().into_iter().find(|x| x.owner == hit).unwrap());
    let (coins, last) = (plan.coins(), plan.round(dealer.list));
    let told = coins.map(|c| &d.rec.replies[plan.round(c)][hit][plan.reply_at(c, hit)]);
    let rows = |coin: &[u8], sent: &Rounds, g: &Digest| {
        let (pair, eq) = last_pair(&sent[last][hit][plan.sent_at(dealer.list, hit)], dealer.depth, g, hit);
        let all = leaves(&d, hit, [told[0], coin]);
        let side =
            |s| (s..all.len()).step_by(2).filter(|&n| all[n] != K::ZERO).map(|n| all[n].times(&eq[n / 2]));
        [0, 1].map(|s| side(s).chain([pair[s]]).collect::<Vec<_>>())
    };
    let old = rows(told[1], &recorded(&made, &d), &d.rec.views[last]);
    let one = |k: usize| {
        let other = &hash::digest("another coin", &[&k.to_le_bytes()])[..32];
        let mut edit = |r, replies: &mut [Vec<u8>]| {
            if r == plan.round(coins[1]) {
                put(plan, replies, coins[1], other);
            }
        };
        let shown = again(&made, &d, (copies, 0), last, &mut no_move, &mut edit);
        rows(other, &shown.sent, &shown.views[last - 1])
    };
    let new = each(most, one);
    let side = |s: usize| {
        let (count, mut after) = (old[s].len() - 1, 0);
        let mut bits = Bits::new(count);
        while bits.rank < count && after < most {
            let row: Vec<K> = new[after][s].iter().zip(&old[s]).map(|(a, b)| a.plus(b)).collect();
            bits.add_wide(&row[..count], &row[count]);
            after += 1;
        }
        bits.solved().map(|x| (after, x))
    };
    let both = each(2, side);
    let right = |[even, odd]: [&(usize, Vec<bool>); 2]| {
        let (mut bits, mut out) = ([even.1.iter(), odd.1.iter()], [even.0.max(odd.0), 0, 0]);
        for (at, long, digits) in [(1, true, 23), (2, false, 10)] {
            let truth = dealt(&made, &d, hit, long);
            let mut got = vec![0; truth.len()];
            for i in 0..digits {
                (0..got.len()).for_each(|l| got[l] |= (*bits[l % 2].next().unwrap() as u32) << i);
            }
            out[at] = same(&got, &truth);
        }
        out
    };
    (old[0].len() + old[1].len() - 2, both[0].as_ref().zip(both[1].as_ref()).map(|x| right([x.0, x.1])))
}

#[test]
fn the_last_list_of_the_link_shows_all_bits() {
    let (p, sealed) = (Profile::least(1), Profile::least(1).under(Seals::All));
    let what = "the last list among three, no cheater: bits; resumptions, right numbers modulo q and p";
    report(
        &format!("{what}, of 610 and 15, one copy"),
        last_list(&p, false, 0b010, 33),
        (15594, Some([31, 610, 15])),
    );
    report(
        &format!("{what}, of 908 and 17, one copy"),
        last_list(&p, true, 0b010, 46),
        (22468, Some([44, 908, 17])),
    );
    report(
        &format!("control, {what}, sealed, one good guard"),
        last_list(&sealed, false, 0b011, 33),
        (15594, None),
    );
    report(
        &format!("{what}, sealed, no good guard"),
        last_list(&sealed, false, 0b111, 33),
        (15594, Some([31, 610, 15])),
    );
}

/// A batch among nine, and the release of one of its attempts.
struct Released {
    d: Done,
    z: Vec<u32>,
    c: Poly,
}

/// Honest batches of this many attempts and an honest run on attempt a of each, up to count releases.
fn releases(made: &Made, (attempts, a): (usize, usize), count: usize) -> Vec<Released> {
    let (mut w, new, mut out) = (made.world(7), New { turn: 0, slot: 0 }, Vec::new());
    let gates = Done::new(&mut w, &order(0, 2 * count, new, 0), 0);
    for number in 1.. {
        let d = Done::new(&mut w, &order(attempts, 0, new, 0), number);
        let gate = (0..2 * count).map(|g| gates.gate(g)).find(|g| w.parties[0].gate(g).is_some()).unwrap();
        let (online, approvers) = w.coordinator.sets();
        let (message, attempts, gates) = (b"approved".to_vec(), vec![d.attempt(a)], vec![gate]);
        let (approved, approve, absent, late, rounds) = (None, Set::MAX, 0, (0, 0), usize::MAX);
        let ask =
            Ask { online, approvers, message, attempts, gates, approved, approve, absent, late, rounds };
        let seen = w.run(&ask, ALL, &mut honest);
        w.parties.iter_mut().for_each(|x| x.withdraw());
        if let Some(z) = seen.first(Stage::Release) {
            out.push(Released { z: z.to_vec(), c: seen.script.as_ref().unwrap().tries[0].c, d });
        }
        if out.len() == count {
            break;
        }
    }
    out
}

/// Factors on the lines of the known dealers under which the second words of all other dealers cancel.
fn relation(p: &Profile, known: Set) -> Option<Vec<u32>> {
    let unit = |j: usize| (0..9).map(|i| (i == j) as u32).collect::<Vec<_>>();
    let column = |j| mix(&p.code(), &[Zeroizing::new(vec![0; 9]), Zeroizing::new(unit(j))], Q);
    let (inside, columns) =
        (members(known), members(!known & 511).into_iter().map(column).collect::<Vec<_>>());
    let with = |last: &usize| {
        let others: Vec<_> = inside.iter().filter(|i| *i != last).collect();
        let row = |c: &Vec<u32>| others.iter().map(|&&i| c[i]).chain([ring::sub(0, c[*last])]).collect();
        let (found, mut out) =
            (solve(columns.iter().map(row).collect(), others.len(), Q as u64)?, unit(*last));
        others.iter().zip(found).for_each(|(&&i, x)| out[i] = x);
        let sum = |c: &Vec<u32>| c.iter().zip(&out).fold(0, |s, (&a, &b)| ring::add(s, ring::mul(a, b)));
        columns.iter().all(|c| sum(c) == 0).then_some(out)
    };
    inside.iter().find_map(with)
}

/// The part of each line that the cheaters and the numbers of the copy give, for nonces and for the rounding.
fn known_parts(made: &Made, d: &Done, hit: usize, shown: &[u32], cheaters: Set) -> [Vec<u32>; 2] {
    let (l, slot) = (&d.layout, &d.layout.slots[0].1);
    let both = [&slot.nonces, &slot.rounding.as_ref().unwrap().lines];
    let mut words = both.map(|x| [0, 1].map(|_| Zeroizing::new(vec![0; x.count()])));
    let mut read = |_, l: &Layout, run: &mut Run| {
        for (i, w) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            let own = l.dealing.word(run, both[i], w, true);
            words[i][w].iter_mut().zip(own.iter()).for_each(|(a, &b)| *a = ring::add(*a, b));
        }
    };
    again(made, d, (0, cheaters), 1, &mut read, &mut no_change);
    let (all, mut from, told) = (numbers(l, &d.plan), vec![0; l.dealing.bins.len()], difference(d));
    all.iter().filter(|x| x.owner == hit && x.long).fold(0, |at, x| {
        from[x.bin.unwrap()] = at;
        at + d.plan.count(x.digits[0])
    });
    for (i, w) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        let (lines, g): (&Lines, _) = (both[i], both[i].groups);
        let Owner::Dealer(_, bin, first) = l.dealing.entries[lines.words[w][hit].0].owner else { panic!() };
        for lane in hit * g..(hit + 1) * g {
            // The first word of the rounding has taken in D' less a constant.
            let taken = told.get(lane).map_or(0, |&x| ring::sub(x, rounding_constant(&made.p.code())));
            let x = shown[from[bin] + first + lane - hit * g];
            words[i][w][lane] = if (i, w) == (1, 0) { ring::sub(x, taken) } else { x };
        }
    }
    words.map(|x| mix(&made.p.code(), &x, Q))
}

/// D', as it opened.
fn difference(d: &Done) -> Vec<u32> {
    let (shown, r) = (public(d), d.layout.slots[0].1.rounding.as_ref().unwrap());
    r.opened.iter().flat_map(|x| shown.public_residues(x.1).to_vec()).collect()
}

/// Equations on s_1 from one release, by the lines of the rounding and by those of the nonce.
fn equations(made: &Made, x: &Released, factors: &[u32], parts: &[Vec<u32>; 2]) -> [Vec<Vec<u32>>; 2] {
    let (slot, shown, told, a) = (&x.d.layout.slots[0].1, public(&x.d), difference(&x.d), &made.group.a);
    // Row n of each matrix takes s_1 to place n of c s_1 or of -16 A c s_1.
    let (mut plain, mut image) = (vec![vec![0; 1281]; 1280], vec![vec![0; 1281]; LOW]);
    for i in 0..1281 {
        let mut v = if i < 1280 { vec![0; 1280] } else { x.z.clone() };
        if i < 1280 {
            let mut unit = [0; 256];
            unit[i % 256] = 1;
            v[i / 256 * 256..][..256].copy_from_slice(&ring::multiply(&x.c, &unit));
        }
        let mut w = Vec::new();
        yedoma::batch::times(a, &v[..768], &v[768..], &mut w);
        (0..1280).for_each(|n| plain[n][i] = v[n]);
        (0..LOW).for_each(|n| image[n][i] = w[n]);
    }
    // A line is y less a shift, or (q - 1) / 2 - 16 A y less D', where y = z - c s_1.
    let (places, mut nonce) = (slot.places(&shown), vec![None; slot.nonces.count()]);
    let constant = nonce_constant(&made.p.code()) + 2 * Q - GAMMA1 + 1;
    for (n, &line) in places[0].iter().chain(&places[1]).enumerate() {
        let shift = (constant - (number(&shown, &slot.top, line as usize) << 20)) % Q;
        nonce[line as usize] = Some((&plain[n], shift));
    }
    let mut low: Vec<_> = (0..LOW).map(|n| Some((&image[n], ring::sub(told[n], Q / 2)))).collect();
    low.resize(parts[1].len(), None);
    let group = |lines: &[Option<(&Vec<u32>, u32)>], part: &[u32], l: usize| {
        let mut row = vec![0; 1281];
        for i in (0..9).filter(|&i| factors[i] != 0) {
            let lane = i * lines.len() / 9 + l;
            let (from, shift) = lines[lane]?;
            row.iter_mut().zip(from).for_each(|(a, &b)| *a = ring::add(*a, ring::mul(factors[i], b)));
            row[1280] = ring::sub(row[1280], ring::mul(factors[i], ring::add(part[lane], shift)));
        }
        Some(row)
    };
    [(&low, &parts[1]), (&nonce, &parts[0])]
        .map(|(x, part)| (0..x.len() / 9).filter_map(|l| group(x, part, l)).collect())
}

/// Equations on s_1, by their first unknown.
struct Echelon(Vec<Option<Vec<u32>>>);

impl Echelon {
    fn add(&mut self, mut row: Vec<u32>) {
        for c in 0..1280 {
            match &self.0[c] {
                _ if row[c] == 0 => {}
                Some(first) => {
                    let k = (Q - row[c]) as u64;
                    row[c..]
                        .iter_mut()
                        .zip(&first[c..])
                        .for_each(|(a, &b)| *a = ring::reduce(*a as u64 + k * b as u64));
                }
                None => {
                    self.0[c] = Some(scaled(&row, fq::inverse(row[c])));
                    return;
                }
            }
        }
    }

    fn rank(&self) -> usize {
        self.0.iter().flatten().count()
    }

    fn solved(&self) -> Option<Vec<u32>> {
        solve(self.0.iter().cloned().collect::<Option<_>>()?, 1280, Q as u64)
    }
}

/// The rank after each release, and whether the last equations give the key.
fn ranks(made: &Made, releases: &[Vec<Vec<u32>>]) -> (Vec<usize>, bool) {
    let (mut all, mut out) = (Echelon(vec![None; 1280]), Vec::new());
    for rows in releases {
        if all.rank() < 1280 {
            rows.iter().for_each(|row| all.add(row.clone()));
            out.push(all.rank());
        }
    }
    (out, all.solved().is_some_and(|s| signs(&made.group, &s)))
}

/// Four cheaters and a copy fill no panel. In each released batch of one attempt the notes show the 676 numbers modulo q
/// of the copy. The lines of the rounding lie at fixed distances, so on this set their equations read two sums of the
/// polynomials of s_1, but for two groups, and their rank stays at or under 1,024.
#[test]
fn a_relation_among_lines_gives_the_key_on_batches_of_one_attempt() {
    let (p, hit, cheaters) = (Profile::least(4), 3, 0b10100101);
    let made = Made::new(&p, 7).1;
    let (all, factors) = (releases(&made, (1, 0), 9), relation(&p, cheaters | 1 << hit).unwrap());
    let rows = |x: &Released, shown: &[u32]| {
        equations(&made, x, &factors, &known_parts(&made, &x.d, hit, shown, cheaters))
    };
    let read: Vec<_> =
        all.iter().map(|x| rows(x, &noted(&made, &x.d, (hit, 1 << hit), true, 76).unwrap())).collect();
    let lists = [
        read.iter().map(|x| x.concat()).collect::<Vec<_>>(),
        read.iter().map(|x| x[0].clone()).collect(),
        all.iter().map(|x| rows(x, &[0; 676]).concat()).collect(),
    ];
    let [a, b, c] = each(3, |i| ranks(&made, &lists[i])).try_into().unwrap();
    let what =
        "cheaters 0, 2, 5, 7 and copy 3 among nine, 76 resumptions a batch: rank after each release, key";
    let both = vec![261, 517, 773, 885, 982, 1069, 1177, 1269, 1280];
    report(&format!("{what}, lines of nonces and of the rounding"), a, (both, true));
    let low = vec![171, 342, 511, 520, 522, 524, 526, 528, 530];
    report(&format!("{what}, lines of the rounding alone"), b, (low, false));
    report("control, batches of one attempt, zeros for the numbers of the copy: key", c.1, false);
    let none = [cheaters, cheaters & (cheaters - 1) | 1 << hit].map(|known| relation(&p, known));
    report(
        "control, a relation for the cheaters alone, or for three of them and the copy",
        none,
        [None, None],
    );
}

/// With nine attempts line i of the rounding is attempt i. These cheaters and this copy fill no panel, and their relation
/// is line 1 alone.
#[test]
fn a_relation_among_lines_gives_the_key_on_a_batch_of_nine_attempts() {
    let (p, hit, cheaters) = (Profile::least(4), 5, 0b1111);
    let made = Made::new(&p, 7).1;
    report(
        "cheaters 0 to 3 and copy 5 among nine: the relation",
        relation(&p, cheaters | 1 << hit),
        Some(vec![0, 1, 0, 0, 0, 0, 0, 0, 0]),
    );
    let x = releases(&made, (9, 1), 1).remove(0);
    let key = |shown: &[u32]| {
        let line = &known_parts(&made, &x.d, hit, shown, cheaters)[1][LOW..2 * LOW];
        let image = minus(&plus(line, &difference(&x.d)[LOW..2 * LOW]), &[Q / 2; LOW]);
        let y = preimage(&made.group.a, &scaled(&image, fq::inverse(Q - 16)));
        y.and_then(|y| divide(&minus(&x.z, &y), &x.c)).is_some_and(|s| signs(&made.group, &s))
    };
    let shown = noted(&made, &x.d, (hit, 1 << hit), true, 670).unwrap();
    report(
        "cheaters 0 to 3 and copy 5, 670 resumptions and one release: right numbers of 6,024, key",
        (same(&shown, &dealt(&made, &x.d, hit, true)), key(&shown)),
        (6024, true),
    );
    report("control, nine attempts, zeros for the numbers of the copy: key", key(&[0; 6024]), false);
}
