//! What hides and fixes the values of a pool, and the circuit of a kit on plain bits.
use super::{numbers, run, three};
use crate::circuit::{Op, Program, alias};
use crate::frame::{POOL, f, h};
use crate::lab::distinct;
use crate::link::Link;
use crate::making::{MAC, Made, Making, Order};
use crate::prove::PAIR;
use crate::switch::{Rule, cheating, without};
use crate::{Abort, Form, Group, Pool, PoolRelay, Row, Signer};
use harness::seed::fixed;
use std::cell::RefCell;

/// A run of 64 kits up to the replies of round last, in which look sees each state with its message and the round.
fn shown(g: &Group, p: &[Signer], last: usize, look: impl Fn(&Making, &[u8])) -> (Vec<Making>, Vec<Vec<u8>>) {
    let (mut relay, request) = PoolRelay::begin(g, 7, 16, 64).unwrap();
    let (mut states, mut replies): (Vec<Making>, Vec<_>) =
        (0..3).map(|i| p[i].toss(&request, &fixed("fresh", i as u64)).unwrap()).unzip();
    for _ in 1..last {
        let step = |(i, (m, r)): (usize, (Making, Vec<u8>))| match m.step(&p[i], &r).unwrap() {
            Made::Round(m, message) => (look(&m, &message), (*m, message)).1,
            Made::Kept(_) => panic!(),
        };
        let requests = relay.round(&replies).unwrap();
        (states, replies) = states.into_iter().zip(requests).enumerate().map(step).unzip();
    }
    (states, replies)
}
/// Keep at each place, on requests that no relay has tested.
fn kept(g: &Group, p: &[Signer]) -> Vec<Result<Pool, Abort>> {
    let (states, r) = shown(g, p, 31, |_, _| ());
    let all: Vec<u8> = r.iter().flat_map(|x| x[2 * MAC..].to_vec()).collect();
    let ask = |a: usize| [&r[(a + 2) % 3][..MAC], &r[(a + 1) % 3][MAC..2 * MAC], &all].concat();
    let keep = |(a, m): (usize, Making)| match m.step(&p[a], &ask(a))? {
        Made::Kept(pool) => Ok(*pool),
        Made::Round(..) => panic!(),
    };
    states.into_iter().enumerate().map(keep).collect()
}
fn distance(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).map(|(x, y)| (x ^ y).count_ones() as usize).sum()
}

#[test]
fn a_false_second_string_under_true_macs_is_refused_by_each_party() {
    let (g, p) = three(1);
    let lied: Vec<_> = cheating((1, 31, 2), || kept(&g, &p)).into_iter().map(Result::err).collect();
    assert_eq!(lied, [Some(Abort::Coordinator); 3]);
    assert!(kept(&g, &p).iter().all(Result::is_ok));
}

/// Two chains of digests that end in one last point take a collision on 256 bits. A digest that is changed in the state
/// of one verifier, after it has formed its pair, stands for such a chain.
#[test]
fn two_chains_with_one_last_point_fail_at_the_macs_of_swap_alone() {
    let (g, p) = three(1);
    let shows = |side: usize, at: usize, flip: u8| {
        let (mut states, r) = shown(&g, &p, 30, |_, _| ());
        let mut m = states.remove(0);
        m.run.as_mut().unwrap().chains[side].0[at] ^= flip;
        m.step(&p[0], &[&r[2][..PAIR + MAC], &r[1][PAIR + MAC..]].concat()).map(drop)
    };
    assert_eq!(shows(0, 0, 0), Ok(()));
    for (side, n) in (0..2).flat_map(|side| (0..6).map(move |n| (side, n))) {
        assert_eq!(shows(side, 64 * n + 63, 1), Err(Abort::Nobody), "{side} {n}");
        assert_eq!(without(Rule::Chains, || shows(side, 64 * n + 63, 1)), Ok(()));
    }
}

#[test]
fn the_second_toss_hashes_the_pool_and_all_three_strings() {
    let (g, p) = three(1);
    let strings: Vec<u8> = (0..3).flat_map(|i| fixed::<96>("fresh", i)[48..].to_vec()).collect();
    for pool in kept(&g, &p).into_iter().map(Result::unwrap) {
        let due: [u8; 64] = h(Form::Three, b"coins").part(&pool.pid).part(&strings).public();
        assert!(pool.toss == due && pool.toss != pool.pid);
    }
}

#[test]
fn pads_hide_layers_and_pairs_and_blinds_hide_products() {
    let (g, p) = three(1);
    let far = |a: &[u8], b: &[u8]| (2 * a.len()..6 * a.len()).contains(&distance(a, b));
    shown(&g, &p, 31, |m, message| {
        let Some(run) = &m.run else { return };
        if m.round <= 28 {
            assert!(far(message, &run.wires.terms(m.round - 2).0), "round {}", m.round);
        }
        if m.round == 30 {
            assert!(
                far(&message[..PAIR], &run.pairs[0].0)
                    && far(&message[PAIR + MAC..][..PAIR], &run.pairs[1].0)
            );
        }
        if m.round == 3 {
            // Gate 0 is the product of the random wires 0 and 1.
            let read = |side: usize, name: &[u8]| run.links[side].stream(name).public::<16>();
            let (own, held) = (read(0, b"pool/bit"), read(1, b"pool/bit"));
            let (a, b) = (read(0, b"pool/blind"), read(1, b"pool/blind"));
            let bare: Vec<u8> =
                (0..8).map(|n| own[n] & (own[8 + n] ^ held[8 + n]) ^ held[n] & own[8 + n]).collect();
            let blinded: Vec<u8> = (0..8).map(|n| bare[n] ^ a[n] ^ b[n]).collect();
            assert!(run.wires.terms(1).0[..8] == blinded[..] && far(&bare, &blinded));
        }
    });
}

#[test]
fn pads_macs_and_names_read_each_input() {
    let (g, p) = three(1);
    let states = shown(&g, &p, 4, |_, _| ()).0;
    let (m, run) = (&states[0], states[0].run.as_ref().unwrap());
    let heads = [(0, 3, 1), (1, 3, 1), (0, 4, 1), (0, 3, 2)];
    assert!(distinct(&heads.map(|x| run.padded(x.0, x.1, x.2, &[0; 32]).0.to_vec())));
    let mac = |x: (usize, usize, u16, u8, u8)| *run.mac(x.0, x.1, x.2, &[x.3], &[x.4]).0;
    assert!(distinct(
        &[(0, 3, 1, 0, 0), (0, 4, 1, 0, 0), (0, 3, 2, 0, 0), (0, 3, 1, 1, 0), (0, 3, 1, 0, 1)].map(mac)
    ));
    let order = |change: fn(&mut Order)| {
        let mut x = m.order.clone();
        change(&mut x);
        (x.digest(1, 0, &[]), x.pid(&[], &[0; 144]))
    };
    let changes: [fn(&mut Order); 5] =
        [|_| (), |x| x.gid[0] ^= 1, |x| x.set ^= 1, |x| x.attempts ^= 1, |x| x.kits ^= 1];
    let orders = changes.map(order);
    assert!(distinct(&orders.map(|x| x.0)) && distinct(&orders.map(|x| x.1)));
    assert!(distinct(&[(1, 0, 0), (2, 0, 0), (1, 1, 0), (1, 0, 1)].map(|x| m.order.digest(
        x.0,
        x.1,
        &[x.2]
    ))));
    let flipped = |len: usize, at: usize| (0..len).map(|x| u8::from(x == at)).collect::<Vec<_>>();
    let pids = [(999, 999), (0, 999), (383, 999), (999, 0), (999, 143)];
    assert!(distinct(&pids.map(|x| m.order.pid(&flipped(384, x.0), &flipped(144, x.1)))));
}

/// The coordinator knows pid and all bytes that travelled, and so the running digests, but no key of a group.
#[test]
fn a_mac_needs_the_key_of_its_link() {
    let (g, p) = three(1);
    let (_, other) = crate::lab::deal(&crate::lab::description(Form::Three, 1, 2, 3, 0), "other");
    let mut states = shown(&g, &p, 4, |_, _| ()).0;
    let run = states[0].run.as_mut().unwrap();
    let (mac, pad) = (*run.mac(0, 29, 2, &[], &[]).0, run.padded(0, 29, 2, &[0; 32]).0.to_vec());
    run.links[0] = Link::new(&other[0], 2, &run.pid);
    assert!(*run.mac(0, 29, 2, &[], &[]).0 != mac && *run.padded(0, 29, 2, &[0; 32]).0 != pad);
}

/// The running digest of each link after each round, from the bytes that the coordinator carried.
#[test]
fn running_digests_hold_each_byte_of_their_link() {
    let (g, p) = three(1);
    let seen = RefCell::new(Vec::new());
    shown(&g, &p, 31, |m, message| {
        if let Some(run) = &m.run {
            let (next, before) = message.split_at(run.last[0].len());
            seen.borrow_mut().push((run.seen, next.to_vec(), before.to_vec()));
        }
    });
    let seen = seen.into_inner();
    for round in 3..31 {
        for at in 0..3 {
            let (next, x) = ((at + 1) % 3, |round: usize, at: usize| &seen[3 * (round - 3) + at]);
            let (mine, theirs) = (&x(round, at).1, &x(round, next).2);
            let (low, high) = if at < next { (mine, theirs) } else { (theirs, mine) };
            let due = h(Form::Three, b"pool/seen").part(&x(round, at).0[0]).word(round as u16);
            let due: [u8; 64] = due.part(low).part(high).public();
            assert!(x(round + 1, at).0[0] == due && x(round + 1, next).0[1] == due, "{round} {at}");
        }
    }
}

#[test]
fn a_stream_reads_the_key_of_its_pool_the_pool_and_the_group() {
    let (_, p) = three(1);
    let key = f::<32>(p[0].key(3), POOL, 0, &[1; 64]);
    let due: [u8; 32] = h(Form::Three, b"x").part(&key.0[..]).part(&[1; 64]).word(5).public();
    assert!(Link::new(&p[0], 3, &[1; 64]).stream(b"x").public() == due);
}

#[test]
fn the_relay_tests_order_count_openings_and_end() {
    let (g, p) = three(1);
    let begins = |g: &Group, s, j, kits| PoolRelay::begin(g, s, j, kits).err();
    assert_eq!([begins(&g, 3, 16, 16), begins(&g, 7, 8, 16)], [Some(Abort::Refused); 2]);
    let pairs = crate::lab::deal(&crate::lab::description(Form::Pairs, 13, 3, 4, 3), "relay").0;
    assert_eq!([begins(&pairs, 15, 16, 0), begins(&pairs, 15, 16, 16)], [None, Some(Abort::Refused)]);
    let sent = RefCell::new(Vec::new());
    let last = shown(&g, &p, 31, |_, message| sent.borrow_mut().push(message.to_vec())).1;
    let (mut relay, request) = PoolRelay::begin(&g, 7, 16, 64).unwrap();
    let first: Vec<_> = (0..3).map(|i| p[i].toss(&request, &fixed("fresh", i as u64)).unwrap().1).collect();
    for (round, replies) in [first, sent.into_inner()].concat().chunks(3).enumerate() {
        assert_eq!(relay.round(&replies[..2]), Err(Abort::Refused));
        assert_eq!(relay.round(&[replies, &replies[..1]].concat()), Err(Abort::Refused));
        for at in (0..3).filter(|_| round == 1 || round == 30) {
            let mut changed = replies.to_vec();
            *changed[at].last_mut().unwrap() ^= 1;
            assert_eq!(relay.round(&changed), Err(Abort::Nobody));
        }
        assert!(!relay.finished() && relay.round(replies).is_ok());
    }
    assert!(relay.finished() && relay.round(&last) == Err(Abort::Refused) && relay.seen().is_ok());
    assert!(PoolRelay::begin(&g, 7, 16, 64).unwrap().0.seen().is_err());
}

#[test]
fn a_kept_pool_holds_the_key_of_the_common_mask() {
    let (g, p) = three(2);
    let all = run(&g, &p, |_, _, _| ()).unwrap();
    let due: [u8; 32] = h(Form::Three, b"common").part(&all[0].pid).part(&p[0].seeds.0[64..]).public();
    assert!(all.iter().all(|x| *x.common.0 == due));
}

#[test]
fn a_false_bit_in_each_layer_is_refused_and_can_change_a_kit() {
    let (g, p) = three(1);
    let honest = numbers(g.row(), &run(&g, &p, |_, _, _| ()).unwrap());
    let changes = |round: &usize| {
        let lie = || cheating((round % 3, *round, 0), || run(&g, &p, |_, _, _| ()));
        assert!(matches!(lie(), Err((30, at, Abort::Nobody)) if at != round % 3), "round {round}");
        numbers(g.row(), &without(Rule::Proof, lie).unwrap()) != honest
    };
    let seen: Vec<usize> = (3..29).filter(changes).collect();
    assert!(seen.len() >= 20, "{seen:?}");
}

/// The thresholds and aliases that the script gives.
fn listed(g: u32) -> (Vec<u128>, Vec<u128>) {
    let all = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/kits.txt"));
    let line = |name: &str, radix| -> Vec<u128> {
        let value = &all.iter().find(|x| x.0 == format!("{name} {g}")).unwrap().1;
        value.split(' ').map(|x| u128::from_str_radix(x, radix).unwrap()).collect()
    };
    (line("thr", 16), line("alias", 10))
}
/// The verdict bits, on the three pieces of each random bit. A product goes to group 0.
fn plain(p: &Program, fresh: &[u8]) -> u128 {
    let (mut w, bit) = (Vec::<u8>::new(), |x: u8| x.count_ones() as u8 & 1);
    for op in &p.ops {
        w.push(match op {
            Op::Fresh(f) => fresh[*f],
            Op::One => 1,
            Op::Only(x, g) => w[*x] & (1 << g),
            Op::Sum(x) => x.iter().fold(0, |s, &a| s ^ w[a]),
            Op::Dot(x) => x.iter().fold(0, |s, &[a, b]| s ^ (bit(w[a]) & bit(w[b]))),
        });
    }
    p.verdicts.iter().enumerate().map(|(v, &x)| u128::from(bit(w[x])) << v).sum()
}

#[test]
fn the_alias_tables_meet_their_vectors() {
    assert!(alias(3) == listed(3) && alias(4) == listed(4));
}

#[test]
fn the_circuit_is_right_at_each_index_first_zero_and_run() {
    for row in [1, 4].map(|x| Row::find(x).unwrap()) {
        let (p, (thr, other), size) = (Program::new(&row), listed(row.g), row.circle());
        let (g, a, chain) = (row.g as usize, row.a as usize, (size >> row.g) - row.a as usize);
        let cases =
            (0..1usize << g).flat_map(|i| (0..81).flat_map(move |z| (0..=chain).map(move |l| (i, z, l))));
        for (count, (i, zero, run)) in cases.enumerate() {
            let low = if zero < 80 && (thr[i] >> (79 - zero)) & 1 == 1 { i } else { other[i] as usize };
            let top = if run == chain { size - 1 } else { ((run + a) << g) + low };
            for fill in 0..2 {
                let ones = |len: usize, first: usize| {
                    (0..len).map(move |x| if x > first { fill } else { u8::from(x < first) })
                };
                let masks = fixed::<7>("masks", 2 * count as u64 + u64::from(fill)).map(|x| x & 7);
                let mut fresh: Vec<u8> = (0..g).map(|b| (i >> b) as u8 & 1).collect();
                fresh.extend(
                    ones(80, zero).chain(ones(chain, run)).chain(masks[..row.bits as usize].to_vec()),
                );
                let from: usize = (0..row.bits as usize).map(|j| (masks[j].count_ones() as usize) << j).sum();
                let due: u128 = (0..=top).map(|n| 1 << ((from + n) % size)).sum();
                assert_eq!(plain(&p, &fresh), due, "index {i}, zero {zero}, run {run}");
            }
        }
    }
}
