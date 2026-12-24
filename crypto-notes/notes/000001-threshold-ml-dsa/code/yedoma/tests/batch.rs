//! Batches on the engine against the values in the clear, and with cheaters.
mod common;

use harness::seed::Seeds;
use mldsa::{Q, ring};
use seed_engine::keys::{Keys, Long};
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{NONE, Public, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Set, fp, rule};
use yedoma::batch::{Batch, Watch};
use yedoma::deal::{Owner, add_plane, planes};
use yedoma::ideal::{Sorted, open, sort_low, sort_nonce};
use yedoma::items::{Made, Name, Named, Near, New, Order, Part, Seen};
use yedoma::key::Group;
use yedoma::layout::{Layout, number};
use yedoma::profile::{Code, GAMMA1, Kind, LOW, Profile, in_turn};
use yedoma::{Abort, rule as own};

type Cheat<'a> = &'a dyn Fn(usize, &Layout, &mut Run);
type Lie<'a> = &'a dyn Fn(usize, &Layout, &Relay, &mut [Vec<u8>]);

type Pick = fn(&Layout) -> Public;

struct Rig {
    group: Group,
    keys: Vec<Keys>,
    seeds: Seeds,
    batches: u64,
    rounds: usize,
    sent: Vec<usize>,
}

struct End {
    made: Vec<Result<Made, Abort>>,
    seen: Option<Seen>,
}

impl Rig {
    fn new(p: &Profile, seed: u64) -> Rig {
        let (seeds, terms) = (Seeds::Run(seed), common::terms(p, Long::Aes));
        let record = common::keys::Record::dealt(p.n, seeds);
        let keys = record.deal(&terms, &seeds.get("set-up", 0, 0));
        let shares = common::deal(p, (&keys, &record), &seeds.get("key", 0, 0), &seeds.get("split", 0, 0));
        Rig {
            group: shares.unwrap()[0].group().clone(),
            keys,
            seeds,
            batches: 0,
            rounds: 0,
            sent: vec![0; p.m],
        }
    }

    fn all(&self) -> Set {
        (1 << self.group.profile.m) - 1
    }

    fn run(&mut self, order: &Order, carried: &[Vec<&Part>], rules: u64, cheat: Cheat, lie: Lie) -> End {
        let (g, ids) = (&self.group, members(self.all()));
        self.batches += 1;
        let draw = |&j: &usize| Salt::draw(&self.keys[j], &g.kid, &self.seeds.get("salt", j, self.batches));
        let salts: Vec<_> = ids.iter().map(draw).collect();
        let (preparers, body, listed) = (self.all(), order.encode(), salts.iter().map(Salt::bytes).collect());
        let request =
            Request { kid: g.kid, setup: self.keys[0].name, preparers, outsiders: 0, body, salts: listed };
        let known: Vec<_> = carried[0].iter().map(|x| (x.origin, x.new)).collect();
        let mut watch = Watch::without(g, &self.keys[0].terms, &request, order, &known, rules).unwrap();
        let start = |(j, s): (usize, _)| {
            Batch::start_without(g, &self.keys[j], s, &request, order, &carried[j], rules).unwrap()
        };
        let (mut batches, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
        for step in 0.. {
            self.sent.iter_mut().zip(&sent).for_each(|(a, m)| *a += m.len());
            let mut replies = watch.round(&sent).unwrap();
            lie(step, watch.parts().0, watch.parts().1, &mut replies);
            if batches[0].waits_for_verdict() {
                self.rounds = step + 2;
                let made = batches.into_iter().zip(&replies).map(|(b, r)| b.finish(r)).collect();
                return End { made, seen: watch.seen() };
            }
            let keys = &self.keys;
            let next = |(j, b): (usize, &mut Batch)| {
                b.step_with(g, &keys[j], &replies[j], &mut |l, r| cheat(j, l, r))
            };
            match batches.iter_mut().enumerate().map(next).collect() {
                Ok(messages) => sent = messages,
                Err(why) => return End { made: ids.iter().map(|_| Err(why)).collect(), seen: None },
            }
        }
        unreachable!()
    }

    fn honest(&mut self, order: &Order, carried: &[Vec<&Part>]) -> (Vec<Made>, Seen) {
        let end = self.run(order, carried, 0, &|_, _, _| {}, &|_, _, _, _| {});
        (end.made.into_iter().map(|m| m.ok().unwrap()).collect(), end.seen.unwrap())
    }

    /// The first f + 1 and the last f + 1 preparers.
    fn readers(&self) -> [Set; 2] {
        let (p, first) = (&self.group.profile, (1 << (self.group.profile.f + 1)) - 1);
        [first, first << (p.m - p.f - 1)]
    }

    fn long<'a>(&self, slot: usize, of: impl Fn(usize) -> &'a [u32]) -> Vec<u32> {
        let [a, b] =
            self.readers().map(|s| open(s, slot, &members(s).into_iter().map(&of).collect::<Vec<_>>()));
        assert_eq!(a, b);
        a
    }

    fn short<'a>(&self, slot: impl Fn(usize) -> usize, of: impl Fn(usize) -> &'a [u32]) -> Vec<u32> {
        let at = |s, i| {
            members(s).iter().fold(0, |x, &j| fp::add(x, fp::mul(fp::lagrange_at(s, j, slot(i)), of(j)[i])))
        };
        let [a, b] = self.readers().map(|s| (0..of(0).len()).map(|i| at(s, i)).collect::<Vec<_>>());
        assert_eq!(a, b);
        a
    }

    fn bits<'a>(&self, slot: usize, count: usize, of: impl Fn(usize) -> &'a [u64]) -> Vec<bool> {
        let (t, w) = (&self.keys[0].terms, count.div_ceil(64));
        let [a, b] = self.readers().map(|s| {
            let mut sum = vec![0; t.small().m * w];
            for j in members(s) {
                t.small().add_scaled(&mut sum, of(j), w, t.small().lagrange_at(s, j, t.slot(slot)));
            }
            sum
        });
        assert!(a == b && a[w..].iter().all(|x| *x == 0));
        (0..count).map(|l| a[l / 64] >> (l % 64) & 1 == 1).collect()
    }

    /// Step 3 of the functionality, for the slots of one part. It gives the live slots.
    fn slots<'a>(&self, kind: Kind, index: usize, want: &Sorted, of: impl Fn(usize) -> &'a Near) -> usize {
        let (p, s, slot) = (&self.group.profile, kind.shape(), of(0).slot);
        let (rows, inner, count) = (s.rows(), 1 << s.inner, s.slots);
        let a = self.short(|i| p.short_slot(index, i / rows), |j| &of(j).a);
        let b = self.short(|i| p.short_slot(index, i / inner), |j| &of(j).b);
        let zeta = self.short(|i| p.short_slot(index, i), |j| &of(j).zeta);
        let lambda = self.bits(slot, count, |j| &of(j).lambda);
        let (high, low) =
            (self.bits(slot, 34 * count, |j| &of(j).high), self.bits(slot, 32 * count, |j| &of(j).low));
        let hot = |v: &[u32]| {
            (v.iter().all(|x| *x < 2) && v.iter().sum::<u32>() < 2).then(|| v.iter().position(|x| *x == 1))
        };
        for (j, x) in want.slots.iter().enumerate() {
            let place = (hot(&a[rows * j..][..rows]).unwrap(), hot(&b[inner * j..][..inner]).unwrap());
            let ones = |v: &[bool]| (0..v.len() / count).filter(|h| v[count * h + j]).collect::<Vec<_>>();
            let (h, l) = (ones(&high), ones(&low));
            assert!(l.len() == 1 && h.len() == x.live.is_some() as usize);
            assert_eq!(lambda[j], x.lone || (j == 0 && want.overflows));
            if let (Some(distance), Some(n)) = (x.live, x.place) {
                assert_eq!(place, (Some(n / inner), Some(n % inner)));
                assert_eq!((32 * h[0] + l[0]) as i32 % 1021, (distance - zeta[j] as i32).rem_euclid(1021));
            }
        }
        want.slots.iter().filter(|x| x.live.is_some()).count()
    }

    fn part<'a>(&self, of: impl Fn(usize) -> &'a Part) -> (Vec<u32>, usize) {
        let (p, one) = (&self.group.profile, of(0));
        let y = self.long(one.new.slot, |j| &of(j).y);
        assert!(y.iter().all(|&y| (1 - GAMMA1 as i32..=GAMMA1 as i32).contains(&ring::centre(y))));
        if let Code::Leaders(f) = p.code() {
            let (order, mut rest) = (in_turn(self.all(), one.new.turn, p.m), y.clone());
            for d in 0..f {
                let xi = self.long(0, |j| &of(j).summands[d]);
                assert_eq!(xi, of(order[d]).own);
                rest.iter_mut().zip(xi).for_each(|(a, b)| *a = ring::sub(*a, b));
            }
            assert!(order[f..].iter().all(|&j| of(j).own == rest));
        }
        let live = self.slots(one.kind, one.origin.index, &sort_nonce(one.kind, &y), |j| &of(j).near);
        (y, live)
    }

    /// All outputs of a batch. It gives the live slots.
    fn check(&self, order: &Order, carried: &[Vec<&Part>], made: &[Made], seen: &Seen) -> usize {
        let (p, mut live, mut used) = (&self.group.profile, 0, 0);
        let list = |m: &'_ Made, side| {
            if side == 0 { m.kept.iter() } else { m.fresh.iter() }.map(Option::is_some).collect()
        };
        for m in made {
            let attempts: Vec<_> = m.attempts.iter().map(Option::is_some).collect();
            let all: [Vec<bool>; 2] = [list(m, 0), list(m, 1)];
            assert!(
                m.digest == seen.digest
                    && all == [&seen.kept[..], &seen.fresh[..]]
                    && attempts == seen.attempts
            );
        }
        let new = |side: usize, i: usize, j: usize| {
            if side == 0 { &made[j].kept[i] } else { &made[j].fresh[i] }.as_ref()
        };
        let mut read = |side, count| -> Vec<_> {
            let one = |i| new(side, i, 0).map(|_| self.part(|j| new(side, i, j).unwrap()));
            let all: Vec<_> = (0..count).map(one).collect();
            live += all.iter().flatten().map(|x| x.1).sum::<usize>();
            all
        };
        let parts = [read(0, order.kept.len()), read(1, order.fresh.len())];
        for (k, named) in order.attempts.iter().enumerate() {
            let mut y = Vec::new();
            for side in 0..2 {
                if let Named::New(i) = named[side] {
                    y.extend(parts[side][i].iter().flat_map(|x| x.0.clone()));
                } else {
                    y.extend(self.part(|j| carried[j][used]).0);
                    used += 1;
                }
            }
            if seen.attempts[k] {
                let (mut v, mut w, low) =
                    ([[0; 256]; 5], [[0; 256]; 6], |j: usize| made[j].attempts[k].as_ref().unwrap());
                v.as_flattened_mut().copy_from_slice(&y);
                self.group.a.times(&v, &mut w);
                let (w1, want) = sort_low(w.as_flattened());
                live += self.slots(Kind::Low, order.index(Kind::Low, k), &want, |j| &low(j).near);
                for s in 0..p.slots {
                    let (first, len) = p.top(s);
                    let bits = self.bits(s, 4 * len, |j| &low(j).w1[s]);
                    let digit = |n: usize, e: usize| w1[n] >> e & 1 == 1;
                    assert!((0..4 * len).all(|i| bits[i] == digit(first + i % len, i / len)));
                }
            }
        }
        for i in 0..order.gates {
            let m = self.long(0, |j| &made[j].gates[i].m);
            let mean = m.iter().map(|&x| x as f64).sum::<f64>() / LOW as f64 / p.gate_range() as f64;
            assert!(m.iter().all(|&x| x <= p.gate_range()) && (mean - 0.5).abs() < 0.05);
        }
        live
    }
}

/// count attempts on new parts, in turns or slots.
fn fresh(p: &Profile, count: usize, gates: usize) -> Order {
    let leaders = matches!(p.code(), Code::Leaders(_));
    let new = |i| {
        if leaders {
            New { turn: i * p.m / count, slot: 0 }
        } else {
            New { turn: 0, slot: p.bit_slot(i, count) }
        }
    };
    let all: Vec<_> = (0..count).map(new).collect();
    let attempts = (0..count).map(|i| [Named::New(i), Named::New(i)]).collect();
    Order { online: 0, kept: all.clone(), fresh: all, attempts, gates }
}

fn three(p: Profile, count: usize) {
    assert!((7..12).any(|seed| three_on(p, count, seed)));
}

/// A first batch, one that carries its parts K and makes parts ahead, and one on carried parts alone. False if a part
/// passes a cap and gives no output.
fn three_on(p: Profile, count: usize, seed: u64) -> bool {
    let (mut rig, none) = (Rig::new(&p, seed), vec![Vec::new(); p.m]);
    let first = fresh(&p, count, 1);
    let (made, seen) = rig.honest(&first, &none);
    let mut live = rig.check(&first, &none, &made, &seen);
    let rounds = rig.rounds;
    if seen.attempts.contains(&false) {
        return false;
    }
    let name = |m: &Made, index| Named::Carried(Name { batch: m.digest, index });
    let mut second = fresh(&p, count, 0);
    second.fresh = first.fresh.iter().flat_map(|x| [*x, *x]).collect();
    second.attempts = (0..count).map(|i| [name(&made[0], i), Named::New(2 * i)]).collect();
    let carried: Vec<Vec<_>> = made.iter().map(|m| m.kept.iter().flatten().collect()).collect();
    let (later, seen) = rig.honest(&second, &carried);
    live += rig.check(&second, &carried, &later, &seen);
    if seen.kept.contains(&false) || seen.fresh.contains(&false) {
        return false;
    }
    let attempts = (0..count).map(|i| [name(&later[0], i), name(&later[0], count + 2 * i + 1)]).collect();
    let third = Order { online: 0, kept: Vec::new(), fresh: Vec::new(), attempts, gates: 2 };
    let both = |m: &'_ Made, i: usize| [m.kept[i].is_some(), m.fresh[2 * i + 1].is_some()];
    assert!((0..count).all(|i| both(&later[0], i) == [true, true]));
    let carried: Vec<Vec<_>> = later
        .iter()
        .map(|m| (0..count).flat_map(|i| [&m.kept[i], &m.fresh[2 * i + 1]]).flatten().collect())
        .collect();
    let (last, seen) = rig.honest(&third, &carried);
    live += rig.check(&third, &carried, &last, &seen);
    println!("{p:?}: {rounds} and {} rounds, {live} live slots, sent {:?}", rig.rounds, rig.sent);
    assert!(live > 8 * count && rig.rounds < rounds);
    true
}

#[test]
fn leaders_give_the_outputs() {
    three(Profile::least(1), 4);
    three(Profile::least(2), 3);
    three(Profile::least(3), 2);
}

#[test]
fn circulant_codes_give_the_outputs() {
    three(Profile::least(4), 2);
    three(Profile { n: 11, m: 10, ..Profile::least(4) }, 2);
    // A third vector and a minus sign, so that the offsets are not zero.
    three(Profile::least(7), 2);
}

#[test]
fn slots_give_the_outputs() {
    three(Profile::packed(1), 3);
    three(Profile::packed(2), 4);
    three(Profile::packed(3), 4);
    three(Profile::packed(4), 5);
}

/// Changes the numbers under some vectors of bits that a cheater knows.
fn change(run: &mut Run, digits: &[Wire], to: impl Fn(u32) -> u32) {
    let mut numbers = vec![0; run.plan().count(digits[0])];
    digits.iter().enumerate().for_each(|(b, &w)| add_plane(&mut numbers, run.known_bits(w), 1 << b));
    let changed: Vec<_> = numbers.into_iter().map(to).collect();
    for (&w, plane) in digits.iter().zip(planes(&changed, digits.len())) {
        *run.values_mut(w) = Data::Words(plane);
    }
}

/// Party 0 changes the numbers of its vectors with this many digits, before it sends them in round 1 or later.
fn deals(digits: usize, late: bool, to: impl Fn(u32) -> u32 + Copy) -> impl Fn(usize, &Layout, &mut Run) {
    move |j, l, run| {
        for bin in l.dealing.bins.iter().filter(|b| j == 0 && b.owner == 0 && b.inputs.len() == digits) {
            let round = run.plan().ready(bin.inputs[0]);
            if round == run.done() + 1 && (round > 1) == late {
                change(run, &bin.inputs, to);
            }
        }
    }
}

fn passes(p: &Profile, rules: u64, cheat: Cheat, lie: Lie) -> usize {
    let end = Rig::new(p, 2).run(&fresh(p, 1, 1), &vec![Vec::new(); p.m], rules, cheat, lie);
    end.made.iter().skip(p.f).filter(|m| m.is_ok()).count()
}

#[test]
fn false_numbers_fail_by_their_ties() {
    for p in [Profile::least(1), Profile::least(4), Profile::packed(2)] {
        for (digits, late, sums) in
            [(10, false, rule::SHORT_SUMS), (23, false, rule::LINK_SUMS), (23, true, rule::LINK_SUMS)]
        {
            let cheat = deals(digits, late, |x| x ^ 2);
            assert_eq!(passes(&p, 0, &cheat, &|_, _, _, _| {}), 0);
            assert_eq!(passes(&p, sums, &cheat, &|_, _, _, _| {}), p.m - p.f);
        }
    }
}

#[test]
fn second_names_change_no_output() {
    for p in [Profile::least(1), Profile::least(2), Profile::least(4), Profile::packed(2)] {
        let (long, short) = (|x| if x < 8191 { x + Q } else { x }, |x| if x < 3 { x + 1021 } else { x });
        let all = [deals(23, false, long), deals(23, true, long)];
        let cheat = |j: usize, l: &Layout, run: &mut Run| {
            all.iter().for_each(|c| c(j, l, run));
            deals(10, false, short)(j, l, run);
        };
        let (mut rig, order, none) = (Rig::new(&p, 4), fresh(&p, 3, 1), vec![Vec::new(); p.m]);
        let end = rig.run(&order, &none, 0, &cheat, &|_, _, _, _| {});
        let made: Vec<_> = end.made.into_iter().map(|m| m.ok().unwrap()).collect();
        assert!(rig.check(&order, &none, &made, &end.seen.unwrap()) > 5);
    }
}

/// The coordinator flips the lowest bit of a public reply toward all.
fn flips(pick: Pick) -> impl Fn(usize, &Layout, &Relay, &mut [Vec<u8>]) {
    move |step, l, relay, replies| {
        let place = relay.plan().place_of_public(pick(l));
        for v in 0..if relay.plan().round(place) == step { replies.len() } else { 0 } {
            replies[v][relay.plan().reply_at(place, v).start] ^= 1;
        }
    }
}

#[test]
fn false_replies_fail() {
    let all: [(Pick, u64); 6] = [
        (|l| l.slots[0].1.top[2], rule::OPEN_ROWS),
        (|l| l.slots[0].1.digit_top[3], rule::OPEN_ROWS),
        (|l| l.slots[0].1.sorts[0].digits[0].rest[0], rule::OPEN_ROWS),
        (|l| l.slots[0].1.sorts[2].digits[1].theta[0], rule::OPEN_ROWS),
        (|l| l.slots[0].1.rounding.as_ref().unwrap().opened[0].1, rule::OPEN_ROWS),
        (|l| l.gates[0].sum.1, rule::LINK_SUMS),
    ];
    for p in [Profile::least(4), Profile::packed(4)] {
        for (pick, row) in all {
            assert_eq!(passes(&p, 0, &|_, _, _| {}, &flips(pick)), 0);
            assert_eq!(passes(&p, row, &|_, _, _| {}, &flips(pick)), p.m - p.f);
        }
    }
}

#[test]
fn a_false_power_digit_of_w_1_or_entry_of_a_table_fails() {
    for p in [Profile::least(1), Profile::packed(1)] {
        let all: [fn(&Layout) -> Wire; 5] = [
            |l| l.powers[0][2][40],
            |l| l.slots[0].1.rounding.as_ref().unwrap().tops[2][0],
            |l| l.slots[0].1.low[5],
            |l| l.slots[0].1.high[5],
            |l| l.slots[0].1.high[33],
        ];
        for pick in all {
            let lie = |step, l: &Layout, relay: &Relay, replies: &mut [Vec<u8>]| {
                let place = relay.plan().place_of(pick(l));
                for v in 0..if relay.plan().round(place) == step { replies.len() } else { 0 } {
                    let at = relay.plan().reply_at(place, v).start;
                    replies[v][at] ^= 1;
                }
            };
            assert_eq!(passes(&p, 0, &|_, _, _| {}, &lie), 0);
            assert_eq!(passes(&p, rule::KEPT_ROWS, &|_, _, _| {}, &lie), p.m - p.f);
        }
    }
}

#[test]
fn short_pools_leave_parts_and_attempts_out() {
    for p in [Profile::least(1), Profile::least(4), Profile::packed(1)] {
        let (order, none) = (fresh(&p, 4, 0), vec![Vec::new(); p.m]);
        for rules in [own::POOLS[0], own::POOLS[1], own::POOLS[1] | own::LACKING] {
            let (mut rig, shown) = (Rig::new(&p, 7), std::cell::Cell::new(0));
            let lacking = rules & own::LACKING != 0;
            // The bits that open at slots with no digit.
            let look = |step, l: &Layout, relay: &Relay, _: &mut [Vec<u8>]| {
                for (_, slot) in l.slots.iter().filter(|_| step == relay.plan().rounds()) {
                    for (sort, picked) in slot.sorts.iter().zip(slot.picked(&p, &order, relay)) {
                        for (digits, list) in sort.digits.iter().zip(picked) {
                            let lacking = (0..list.len()).filter(|&i| list[i] == NONE);
                            shown.set(
                                shown.get() + lacking.map(|i| number(relay, &digits.theta, i)).sum::<u32>(),
                            );
                        }
                    }
                }
            };
            // What opens can be zero by chance, so four batches run.
            for _ in 0..4 {
                let end = rig.run(&order, &none, rules, &|_, _, _| {}, &look);
                let (made, seen): (Vec<_>, _) =
                    (end.made.into_iter().map(|m| m.ok().unwrap()).collect(), end.seen.unwrap());
                rig.check(&order, &none, &made, &seen);
                assert!(
                    seen.kept == [true; 4] && !seen.attempts[3] && seen.fresh[3] == (rules != own::POOLS[0])
                );
            }
            assert_eq!(shown.get() > 0, lacking);
        }
    }
}

#[test]
fn batches_of_gates_or_parts_alone_pass() {
    for p in [
        Profile::least(1),
        Profile { n: 5, m: 4, ..Profile::least(1) },
        Profile::least(4),
        Profile::packed(2),
    ] {
        let (mut rig, none, all) = (Rig::new(&p, 5), vec![Vec::new(); p.m], fresh(&p, 2, 1));
        let (kept, attempts) = (Vec::new(), Vec::new());
        let parts = Order { attempts, gates: 0, ..all.clone() };
        let gates = Order { kept, fresh: Vec::new(), gates: 1, ..parts.clone() };
        for order in
            [gates, Order { fresh: Vec::new(), ..parts.clone() }, Order { kept: Vec::new(), ..parts }]
        {
            let (made, seen) = rig.honest(&order, &none);
            rig.check(&order, &none, &made, &seen);
        }
    }
}

#[test]
fn carried_parts_must_fit_the_order() {
    let p = Profile::least(1);
    let (mut rig, first) = (Rig::new(&p, 6), fresh(&p, 1, 0));
    let (made, _) = rig.honest(&first, &vec![Vec::new(); p.m]);
    let (kept, other) = (made[0].kept[0].as_ref().unwrap(), made[0].fresh[0].as_ref().unwrap());
    let attempts = vec![[Named::Carried(Name { batch: made[0].digest, index: 0 }), Named::New(0)]];
    let order = Order { kept: Vec::new(), attempts, ..first };
    let start = |order: &Order, carried: &[&Part], outsiders| {
        let (g, salt) = (&rig.group, Salt::draw(&rig.keys[0], &rig.group.kid, &[1; 64]));
        let (setup, body, salts) = (rig.keys[0].name, order.encode(), vec![salt.bytes(); 3]);
        let request = Request { kid: g.kid, setup, preparers: 7, outsiders, body, salts };
        Batch::start_without(g, &rig.keys[0], salt, &request, order, carried, 0).err()
    };
    assert_eq!(start(&order, &[kept], 0), None);
    assert_eq!((start(&order, &[other], 0), start(&order, &[], 0)), (Some(Abort::Used), Some(Abort::Used)));
    assert_eq!(
        (start(&order, &[kept, kept], 0), start(&order, &[kept], 8)),
        (Some(Abort::Order), Some(Abort::Order))
    );
    let both = vec![[order.attempts[0][0], Named::Carried(Name { batch: made[0].digest, index: 1 })]];
    let both = Order { fresh: Vec::new(), attempts: both, ..order.clone() };
    assert_eq!(
        (start(&both, &[kept, other], 0), start(&both, &[other, other], 0)),
        (None, Some(Abort::Used))
    );
    let turned = Order { fresh: vec![New { turn: 1, slot: 0 }], ..order };
    assert_eq!(start(&turned, &[kept], 0), Some(Abort::Order));
}

#[test]
fn the_top_four_digits_open_first() {
    let p = Profile::least(4);
    let (l, plan) = Layout::new(&p, &common::terms(&p, Long::Aes), 511, &fresh(&p, 2, 0), &[], 0).unwrap();
    let (slot, round) = (&l.slots[0].1, |x: &Public| plan.ready_public(*x));
    let rest = slot.sorts.iter().flat_map(|s| &s.digits).flat_map(|d| &d.rest);
    assert!(rest.map(round).min() > slot.digit_top.iter().map(round).max());
}

/// The rows of the table of codes, and dealer i holds coefficient i of each vector.
#[test]
fn codes_and_dealers_are_those_of_the_specification() {
    let rows =
        [(4, 9), (5, 11), (6, 13), (7, 15), (8, 17), (8, 25), (12, 25)].map(|(f, m)| match Code::of(f, m) {
            Some(Code::Circulant(c)) => ((c.size, c.shift, c.third), c.factors[..c.count].to_vec()),
            _ => panic!("a code"),
        });
    let (none, third) = (|size, shift| (size, shift, None), |size, shift, r| (size, shift, Some(r)));
    let table = [
        none(9, 8),
        none(11, 1),
        none(13, 2),
        third(15, 2, 3),
        third(17, 15, 16),
        none(25, 23),
        third(25, 15, 10),
    ];
    // A factor 1 - X^e stands as -e.
    let factors: [&[i32]; 7] =
        [&[6, 2], &[1, 1, 3], &[1, 1, 3], &[1, -2], &[-4, -6], &[5, -18, -6], &[23, 16, 22]];
    for ((row, want), list) in rows.iter().zip(table).zip(factors) {
        let list: Vec<_> = list.iter().map(|&e| (e.unsigned_abs() as usize, e < 0)).collect();
        assert_eq!(*row, (want, list));
    }
    for p in [Profile::least(4), Profile::least(7)] {
        let terms = common::terms(&p, Long::Aes);
        let l = Layout::new(&p, &terms, (1 << p.n) - 1, &fresh(&p, 1, 0), &[], 0).unwrap().0;
        for (k, entry) in l.dealing.entries.iter().enumerate() {
            assert!(matches!(entry.owner, Owner::Dealer(owner, ..) if owner == k % p.n));
        }
    }
}

/// A valid profile for each f, count of holders, count of slots and schedule, where all holders prepare.
fn all_profiles() -> Vec<Profile> {
    let mut out = Vec::new();
    for (f, n) in (1..=12).flat_map(|f| (2 * f + 1..=31).map(move |n| (f, n))) {
        for (slots, flat) in (1..=f + 1).flat_map(|slots| [(slots, false), (slots, true)]) {
            let p = Profile { n, m: n, t: n, slots, flat, approval: slots > 1, ..Profile::least(f) };
            if p.valid() && p.fits(&common::terms(&p, Long::Aes)) {
                out.push(p);
            }
        }
    }
    out
}

/// No valid profile meets the refusal of a program whose slots differ in time.
#[test]
fn all_slots_keep_one_time() {
    let all = all_profiles();
    assert!(all.len() > 500);
    for p in all {
        let (terms, count) = (common::terms(&p, Long::Aes), p.slots + 1);
        let new = fresh(&p, count, 1);
        let name = |index| Named::Carried(Name { batch: [1; 64], index });
        let old = (0..count)
            .map(|i| if i == 0 { [name(0), Named::New(0)] } else { [name(2 * i), name(2 * i + 1)] });
        let mixed = Order { kept: vec![], fresh: vec![new.kept[0]], attempts: old.collect(), ..new.clone() };
        let known: Vec<_> = (1..2 * count).map(|i| new.kept[i / 2]).collect();
        assert!(Layout::new(&p, &terms, (1 << p.n) - 1, &new, &[], 0).is_ok());
        assert!(Layout::new(&p, &terms, (1 << p.n) - 1, &mixed, &known, 0).is_ok());
        assert!(yedoma::keygen::Host::new(&p, &terms, &[1; 64]).is_ok());
    }
}

/// The largest batches of the largest profiles read few enough numbers of whitened streams.
#[cfg(feature = "whitened")]
#[test]
fn the_largest_batches_fit_whitened_streams() {
    for p in [Profile::least(3), Profile::least(12), Profile::packed(8)] {
        let terms = common::terms(&p, Long::Whitened);
        assert!(Layout::new(&p, &terms, (1 << p.n) - 1, &fresh(&p, 64, 64), &[], 0).is_ok());
    }
}
