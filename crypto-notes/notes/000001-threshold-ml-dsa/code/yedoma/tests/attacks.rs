//! The attacks of Table 6 of the proof on runs and items. Each fails under all rules and works with one left out.
mod common;

use common::World;
use common::hand::{Ask, Lie, Replies};
use common::standard::{End, times};
use mldsa::{Poly, ring};
use seed_engine::fp;
use seed_engine::relay::Relay;
use yedoma::Abort;
use yedoma::count::Count;
use yedoma::ideal::sort_nonce;
use yedoma::items::Name;
use yedoma::profile::{G, Kind, Profile};
use yedoma::rule::{self, Limits};
use yedoma::sign::{Script, Stage};

fn both(name: &str, without: u64, engine: u64, tries: u64, attack: impl Fn(Limits, u64) -> bool) {
    let count = |limits| (0..tries).filter(|&i| attack(limits, i)).count();
    let (kept, lost) = (count(Limits::ALL), count(Limits { without, engine, ..Limits::ALL }));
    println!("{name}: {kept} of {tries} under all rules, {lost} without");
    assert!(kept == 0 && lost > 0, "{name}");
}

fn flat() -> Profile {
    Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) }
}

fn varying() -> Profile {
    Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) }
}

fn signed(end: &End) -> bool {
    matches!(end, End::Signed(_))
}

fn honest(_: &Script, _: &Relay, _: &mut Replies) {}

/// Party 0 cheats, and leaves this rule out whatever the others do.
fn lax(w: &mut World, limits: Limits, rule: u64) {
    w.parties[0].set_limits(Limits { without: limits.without | rule, ..limits });
}

fn no_marks(s: &Script, _: &Relay, r: &mut Replies) {
    for (part, count) in [26, 17, 15].into_iter().enumerate() {
        if s.stage == Stage::Mark((part > 0) as usize) {
            s.tries.iter().filter_map(|t| t.parts[part].mark).for_each(|p| r.tell(p, vec![0; count], 1));
        }
    }
}

/// Tells these values at the pieces of Low or Band.
fn tell(s: &Script, relay: &Relay, r: &mut Replies, value: impl Fn(usize) -> u32) {
    let mut at = 0;
    for &p in &s.pieces {
        let len = relay.public_residues(p).len();
        r.tell(p, (at..at + len).map(&value).collect(), 23);
        at += len;
    }
}

/// (c - c') s modulo p.
fn apart<const N: usize>(c: &Poly, other: &Poly, s: &[Poly]) -> Vec<u32> {
    let gap = core::array::from_fn(|i| ring::sub(c[i], other[i]));
    times::<N>(&gap, s).as_flattened().iter().map(|&x| ring::centre(x).rem_euclid(1021) as u32).collect()
}

fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&a, &b)| fp::sub(a, b)).collect()
}

/// Whether a lie releases a z that the standard refuses.
fn refused_z(p: &Profile, limits: Limits, run: u64, lie: Lie) -> bool {
    let mut w = World::ready(p, run, limits);
    let ask = w.pick(0, 0, 55, |e| *e == End::Z).1;
    let z = w.pass(&ask.attempts[0], &ask.message, 55).z;
    w.run(&ask, limits, lie).first(Stage::Release) == Some(z.as_flattened())
}

#[test]
fn rows_of_mark_shift_and_fetch() {
    let shift = |s: &Script, relay: &Relay, r: &mut Replies| {
        for &p in s.tries[0].parts[1..].iter().flat_map(|x| &x.shift).filter(|_| s.stage == Stage::Shift(1)) {
            r.tell(p, relay.public_residues(p).iter().map(|&v| fp::add(v, 500)).collect(), 10);
        }
    };
    let fetch = |s: &Script, _: &Relay, r: &mut Replies| {
        for &w in s.tries[0].parts[1..].iter().flat_map(|x| &x.fetched) {
            if let Some(y) = r.fetched(w, s.done() + 1) {
                r.tell_fetched(w, &y.iter().map(|&v| fp::add(v, 500)).collect::<Vec<_>>());
            }
        }
    };
    for p in [Profile::least(1), flat(), Profile::packed(1)] {
        both("row of Mark", 0, rule::MARK_ROWS, 3, |l, i| refused_z(&p, l, i, &mut no_marks));
        both("row of Shift", 0, rule::SHIFT_ROWS, 5, |l, i| refused_z(&p, l, i, &mut { shift }));
    }
    // With a false w_1 the run goes on under another challenge, and V opens.
    both("row of Top", 0, rule::TOP_ROWS, 12, |limits, run| {
        let mut w = World::ready(&Profile::least(1), run, limits);
        let mut lie = |s: &Script, relay: &Relay, r: &mut Replies| {
            if s.stage == Stage::Top {
                let bits = relay.public_bits(s.tries[0].top[0]);
                let bit = |l: usize| (bits[l / 64] >> (l % 64)) as u32 & 1 ^ (l == 0) as u32;
                r.tell(s.tries[0].top[0], (0..6144).map(bit).collect(), 1);
            }
        };
        (0..4).any(|a| w.run(&w.ask(a, a), limits, &mut lie).first(Stage::Low).is_some())
    });
    both("row of Fetch", 0, rule::FETCH_ROWS, 5, |l, i| refused_z(&Profile::least(1), l, i, &mut { fetch }));
    // Among 3f + 1 Fetch comes after Shift, and an error there hides the lie at Shift.
    let hide = |s: &Script, relay: &Relay, r: &mut Replies| {
        shift(s, relay, r);
        fetch(s, relay, r);
    };
    both("row of a late Fetch", 0, rule::FETCH_ROWS, 5, |l, i| refused_z(&flat(), l, i, &mut { hide }));
}

#[test]
fn check_1_comes_before_low() {
    for p in [Profile::least(1), flat()] {
        both("check 1", 0, rule::CHECKS[0], 2, |limits, run| {
            let mut w = World::ready(&p, run, limits);
            let ask = w.pick(0, 0, 55, |e| *e == End::Low).1;
            let (u, gate) =
                (w.pass(&ask.attempts[0], &ask.message, 55).u, w.clear.gate(&ask.gates[0]).to_vec());
            let seen = w.run(&ask, limits, &mut no_marks);
            seen.first(Stage::Low).is_some_and(|v| (0..1536).all(|n| ring::sub(v[n], gate[n]) == u[n]))
        });
    }
}

#[test]
fn checks_2_and_3_guard_the_count() {
    both("check 2", 0, rule::CHECKS[1], 2, |limits, run| {
        let limits = Limits { hints: 30, ..limits };
        let mut w = World::ready(&Profile::least(1), run, limits);
        let ask = w.pick(0, 0, 30, |e| *e == End::Hints).1;
        let mut lie = |s: &Script, relay: &Relay, r: &mut Replies| {
            if s.stage == Stage::Low {
                tell(s, relay, r, |_| G / 2);
            }
        };
        w.run(&ask, limits, &mut lie).first(Stage::Release).is_some()
    });
    both("check 3", 0, rule::CHECKS[2], 2, |limits, run| {
        let limits = Limits { hints: 38, ..limits };
        (0..20).any(|k| {
            let mut w = World::ready(&Profile::least(1), 100 * run + k, limits);
            let ask = w.pick(0, 0, 38, |e| *e == End::Hints).1;
            let shift = times::<6>(&w.pass(&ask.attempts[0], &ask.message, 38).c, &w.secret().t0);
            // Each place in doubt gets the end of the range at which it does not hint.
            let mut lie = |s: &Script, relay: &Relay, r: &mut Replies| {
                if let (Stage::Band, Count::Band(_, doubt)) = (s.stage, &s.count) {
                    let end = |k: usize| 2046 * (ring::centre(shift.as_flattened()[doubt[k]]) < 0) as u32;
                    tell(s, relay, r, end);
                }
            };
            w.run(&ask, limits, &mut lie).first(Stage::Release).is_some()
        })
    });
}

#[test]
fn k_is_spent_with_its_first_round() {
    for p in [Profile::least(1), flat()] {
        both("K is spent", rule::SPEND_KEPT, 0, 2, |limits, run| {
            let mut w = World::ready(&p, run, limits);
            let ask = w.pick(0, 0, 55, |e| *e == End::Z).1;
            let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
            let new = w.parties[0].part(&kept).unwrap().new;
            let one = w.run(&ask, limits, &mut honest);
            w.parties.iter_mut().for_each(|x| x.withdraw());
            loop {
                let Ok(batch) = w.order(&World::again(kept, new)) else { return false };
                let attempts = vec![Name { batch, index: 1 }];
                if let Some(message) = w.message(&attempts, 0, 55, |e| *e != End::Low) {
                    let gates = vec![w.ask(0, 1).gates[0]];
                    let next = Ask { attempts, gates, message, rounds: 7, ..ask.clone() };
                    let [c, other] = [&ask, &next].map(|a| w.pass(&a.attempts[0], &a.message, 55).c);
                    let (gap, two) =
                        (apart::<3>(&c, &other, &w.secret().s1), w.run(&next, limits, &mut honest));
                    let slots = sort_nonce(Kind::Kept, &w.clear.nonce(&ask.attempts[0])[..768]).slots;
                    let want: Vec<u32> = slots.iter().map(|s| gap[s.place.unwrap_or(0)]).collect();
                    return minus(&one.shift(0, 1).unwrap(), &two.shift(0, 1).unwrap()) == want;
                }
            }
        });
    }
}

/// V of an attempt that is not released, V of one that is, and u of the second give u of the first.
fn unmasked(w: &World, first: (&Name, &[u32]), second: (&Name, &[u32]), message: [&[u8]; 2]) -> bool {
    let (one, two) = (w.pass(first.0, message[0], 55).u, w.pass(second.0, message[1], 55).u);
    (0..1536).all(|n| ring::add(ring::sub(first.1[n], second.1[n]), two[n]) == one[n])
}

fn close_first_low() -> impl FnMut(&Script, &Relay, &mut Replies) {
    let mut first = true;
    move |s, relay, r| {
        if s.stage == Stage::Low && std::mem::take(&mut first) {
            tell(s, relay, r, |_| 0);
        }
    }
}

#[test]
fn a_gate_is_spent() {
    let free = Profile { n: 5, m: 5, fixed: false, ..flat() };
    for p in [Profile::least(1), flat(), free] {
        both("the gate is spent", rule::SPEND_GATE, 0, 1, |limits, run| {
            let mut w = World::ready(&p, run, limits);
            let (a, ask) = w.pick(0, 0, 55, signed);
            let next = w.pick(a + 1, 0, 55, signed).1;
            let (one, two) = (w.run(&ask, limits, &mut close_first_low()), w.run(&next, limits, &mut honest));
            let (Some(v), Some(_)) = (two.first(Stage::Low), two.first(Stage::Release)) else { return false };
            let first = (&ask.attempts[0], one.first(Stage::Low).unwrap());
            unmasked(&w, first, (&next.attempts[0], v), [&ask.message, &next.message])
        });
    }
}

#[test]
fn each_check_1_takes_a_gate_of_its_own() {
    for p in [Profile::least(1), flat()] {
        both("the next gate", rule::NEXT_GATE, 0, 1, |limits, run| {
            let mut w = World::ready(&p, run, limits);
            let pair = |(a, b): (usize, usize)| {
                let (attempts, gates) =
                    [a, b].map(|a| w.ask(a, a % 2)).map(|x| (x.attempts[0], x.gates[0])).into_iter().unzip();
                let ask = Ask { attempts, gates, ..w.ask(0, 0) };
                Some(Ask { message: w.message(&ask.attempts, 0, 55, signed)?, ..ask })
            };
            let ask = (0..20).flat_map(|a| (0..20).map(move |b| (2 * a, 2 * b + 1))).find_map(pair).unwrap();
            let seen = w.run(&ask, limits, &mut close_first_low());
            assert!(seen.first(Stage::Release).is_some(), "the second attempt goes on");
            let held = ask.gates.iter().filter(|g| w.parties[0].gate(g).is_some()).count();
            assert_eq!(held, (limits.without != 0) as usize);
            let v = |i: usize| (&ask.attempts[i], &seen.opened[i].1[..]);
            unmasked(&w, v(0), v(1), [&ask.message, &ask.message])
        });
    }
}

#[test]
fn the_labels_of_masks_name_the_attempt() {
    both("the attempt in labels", rule::LABELS, 0, 1, |limits, run| {
        let mut w = World::ready(&Profile::least(1), run, limits);
        let (a, ask) = w.pick(0, 0, 55, |e| *e == End::Low);
        let (mut last, next) = (Vec::new(), w.pick(a + 1, 0, 55, |e| *e == End::Low).1);
        for ask in [&ask, &next] {
            let mut read = |s: &Script, _: &Relay, r: &mut Replies| {
                let y = s.tries[0].parts[0].fetched.first().and_then(|&y| r.fetched(y, s.done() + 1));
                last.extend(y.map(|y| y.chunks(26).map(|row| row[25]).collect::<Vec<_>>()));
            };
            w.run(ask, limits, &mut read);
        }
        let [c, other] = [&ask, &next].map(|a| w.pass(&a.attempts[0], &a.message, 55).c);
        let gap = apart::<6>(&c, &other, &w.secret().s2);
        minus(&last[0], &last[1]) == gap.chunks(64).map(|row| row[0]).collect::<Vec<_>>()
    });
}

#[test]
fn an_attempt_is_named_once() {
    for p in [Profile::least(1), flat()] {
        both("named once", rule::TWICE, seed_engine::rule::NAMES, 1, |limits, run| {
            let mut w = World::ready(&p, run, limits);
            let mut ask = Ask { rounds: 3, ..w.pick(0, 0, 55, |_| true).1 };
            ask.attempts.push(ask.attempts[0]);
            let mut lie = |s: &Script, _: &Relay, r: &mut Replies| {
                if s.stage == Stage::Top {
                    r.tell(s.tries[1].top[0], vec![0; 6144], 1);
                }
            };
            let seen = w.run(&ask, limits, &mut lie);
            let (Some(one), Some(two), None) = (seen.shift(0, 0), seen.shift(1, 0), seen.refused) else {
                return false;
            };
            let tries = &seen.script.unwrap().tries;
            minus(&one, &two)[25] == apart::<6>(&tries[0].c, &tries[1].c, &w.secret().s2)[0]
        });
    }
}

/// Party 0 is corrupt and answers two requests, so it takes its state from a second world for the second one.
fn twice(p: &Profile, limits: Limits, run: u64) -> (World, World, Ask, Ask) {
    let (w, copy) = (World::ready(p, run, limits), World::ready(p, run, limits));
    let two = |a| {
        let ask = w.ask(a, 0);
        let next = Ask { message: w.message(&ask.attempts, 100, 55, signed)?, ..ask.clone() };
        Some((Ask { message: w.message(&ask.attempts, 0, 55, signed)?, ..ask }, next))
    };
    let (ask, next) = (0..16).find_map(two).unwrap();
    (w, copy, ask, next)
}

#[test]
fn two_online_sets_share_an_honest_party() {
    let named = Profile { n: 5, m: 5, t: 3, ..Profile::least(1) };
    assert!(named.valid() && !Profile { fixed: false, ..named }.valid() && varying().valid());
    both("an item keeps its online set", rule::SETS, 0, 1, |limits, run| {
        let (mut w, mut copy, ask, next) = twice(&named, limits, run);
        let one = w.run(&ask, limits, &mut honest);
        std::mem::swap(&mut w.parties[0], &mut copy.parties[0]);
        lax(&mut w, limits, rule::SETS);
        let two = w.run(&Ask { online: 0b11001, approvers: 0b11000, ..next }, limits, &mut honest);
        assert!(two.refused.is_none() || two.refused == Some((3, Abort::Used)));
        let (Some(z), Some(other)) = (one.first(Stage::Release), two.first(Stage::Release)) else {
            return false;
        };
        let c = [&one, &two].map(|x| x.script.as_ref().unwrap().tries[0].c);
        let gap = times::<5>(&core::array::from_fn(|i| ring::sub(c[0][i], c[1][i])), &w.secret().s1);
        (0..1280).all(|n| ring::sub(z[n], other[n]) == gap.as_flattened()[n])
    });
}

fn top_bits(w: &World, ask: &Ask) -> Vec<u64> {
    let w1 = w.pass(&ask.attempts[0], &ask.message, 55).w1;
    let bit = |l: usize| (w1.as_flattened()[l % 1536] as u64 >> (l / 1536) & 1) << (l % 64);
    (0..96).map(|i| (64 * i..64 * (i + 1)).map(bit).sum()).collect()
}

#[test]
fn all_of_a_varying_set_send_top() {
    both("Top from all", rule::TOP_FROM_ALL, 0, 1, |limits, run| {
        let (mut w, mut copy, ask, next) = twice(&varying(), limits, run);
        let early = Ask { online: 0b1011, approvers: 0b1001, absent: 0b10, rounds: 1, ..next };
        let shown = w.run(&early, limits, &mut honest).top(0) == top_bits(&w, &early);
        std::mem::swap(&mut w.parties[0], &mut copy.parties[0]);
        let seen = w.run(&Ask { approvers: 0b11, ..ask }, limits, &mut honest);
        assert!(seen.first(Stage::Release).is_some());
        shown
    });
}

#[test]
fn an_honest_approver_approves() {
    let unasked = |p: Profile, approvers, limits, run| {
        let mut w = World::ready(&p, run, limits);
        lax(&mut w, limits, rule::INSIDE);
        let ask = Ask { approvers, approve: 1, ..w.pick(0, 0, 55, signed).1 };
        let seen = w.run(&ask, limits, &mut honest);
        assert!(seen.refused.is_none_or(|(party, why)| party > 0 && why == Abort::Order));
        assert!(seen.refused.is_none() || seen.top(0) != top_bits(&w, &ask));
        seen.first(Stage::Release).is_some()
    };
    both("approval", rule::APPROVES, 0, 1, |l, i| unasked(Profile::least(1), 0b101, l, i));
    both("S inside O", rule::INSIDE, 0, 1, |l, i| unasked(varying(), 0b1001, l, i));
}

/// Among three with a round of approval, parties 0 and 1 open the first third of Top, and party 2 has not approved.
#[test]
fn top_waits_for_the_round_of_approval() {
    let p = Profile { approval: true, ..Profile::least(1) };
    both("the MACs", rule::MACS, 0, 1, |limits, run| {
        let mut w = World::ready(&p, run, limits);
        lax(&mut w, limits, rule::MACS);
        let ask = Ask { approvers: 0b101, absent: 0b100, rounds: 1, ..w.ask(0, 0) };
        let seen = w.run(&ask, limits, &mut honest);
        assert!(seen.refused.is_none() || seen.refused == Some((1, Abort::Test)));
        seen.refused.is_none() && seen.top(0) == top_bits(&w, &ask)[..32]
    });
    both("a kept approval", rule::KEPT_APPROVAL, 0, 1, |limits, run| {
        let mut w = World::ready(&p, run, limits);
        lax(&mut w, limits, rule::KEPT_APPROVAL);
        let ask = Ask { approvers: 0b101, rounds: 1, ..w.ask(0, 0) };
        let approved = Some(w.run(&ask, limits, &mut honest).name);
        let same = Ask { approved, approvers: 0b101, rounds: 1, ..w.ask(1, 0) };
        assert!(w.run(&same, limits, &mut honest).top(0) == top_bits(&w, &same)[..32]);
        let other = Ask { message: vec![1], absent: 0b100, attempts: w.ask(2, 0).attempts, ..same };
        let seen = w.run(&other, limits, &mut honest);
        assert!(seen.refused.is_none() || seen.refused == Some((1, Abort::Order)));
        seen.refused.is_none() && seen.top(0) == top_bits(&w, &other)[..32]
    });
}

/// Party 1 alone is given a second request and made-up replies. The sum at Open is compared with that of a run in which
/// party 3 takes part too, and the attempt is then released under the same last masks.
#[test]
fn all_of_the_set_send_open() {
    both("Open from all", 0, seed_engine::rule::OPEN_FROM_ALL, 1, |limits, run| {
        let (mut w, mut copy, ask, _) = twice(&varying(), limits, run);
        let open = |w: &mut World, absent| {
            let mut sum = Vec::new();
            let mut lie = |s: &Script, relay: &Relay, r: &mut Replies| {
                sum = r.bytes[0].clone();
                r.bytes.iter_mut().for_each(|b| b.fill(0));
                no_marks(s, relay, r);
                match s.stage {
                    Stage::Top => r.tell(s.tries[0].top[0], vec![0; 6144], 1),
                    Stage::Shift(side) => {
                        (side..1 + 2 * side).map(|x| s.tries[0].parts[x].shift[0]).for_each(|p| {
                            r.tell(p, vec![0; relay.public_residues(p).len()], 10);
                        })
                    }
                    _ => {}
                }
            };
            let split = Ask { online: 0b1011, approvers: 0b11, absent, rounds: 11, ..ask.clone() };
            assert!(w.run(&split, limits, &mut lie).refused.is_none());
            sum
        };
        let (shown, truth) = (open(&mut w, 0b1000), open(&mut World::ready(&varying(), run, limits), 0));
        std::mem::swap(&mut w.parties[0], &mut copy.parties[0]);
        let seen = w.run(&Ask { online: 0b1101, approvers: 0b101, ..ask }, limits, &mut honest);
        assert!(seen.first(Stage::Release).is_some() && shown.len() == 65);
        shown == truth
    });
}
