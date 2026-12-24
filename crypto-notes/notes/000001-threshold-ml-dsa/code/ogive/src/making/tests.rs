//! Pools on dealt keys: what the kits hold, what a pool costs, and what it refuses.
use crate::circuit::{Program, alias};
use crate::lab::{deal, description};
use crate::switch::{Rule, cheating, without};
use crate::{Abort, Form, Group, Made, Making, Pool, PoolRelay, Row, Signer};
use harness::hostile::{Watch, campaign};
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase};

#[path = "../../tests/common/pools.rs"]
mod pools;

#[path = "../tests/pool.rs"]
mod pool;

#[global_allocator]
static WATCH: Watch = Watch;

/// A first string of ones, and a second one of twos.
fn ones() -> [u8; 96] {
    std::array::from_fn(|at| 1 + (at / 48) as u8)
}
fn three(row: u8) -> (Group, Vec<Signer>) {
    deal(&description(Form::Three, row, 2, Row::find(row).unwrap().n.into(), 0), "pool")
}
fn metered(g: &Group, p: &[Signer], s: u16, counts: (u16, u16)) -> (Meter, Vec<Pool>) {
    let (mut meter, all): (_, Vec<_>) = (Meter::new(p.len()), p.iter().collect());
    meter.begin(Phase::Offline);
    let (made, seen) = pools::pool(&mut meter, g, &all, s, counts, Seeds::Fixed("pool"), 0).unwrap();
    assert!(made.iter().all(|x| x.pid == seen.pid && x.toss == made[0].toss && x.name() == seen.name()));
    (meter, made)
}
/// A run on this thread among parties 1 to 3, in which net may change each request. A refusal names round and place.
fn run(
    g: &Group,
    p: &[Signer],
    net: impl Fn(usize, usize, &mut Vec<u8>),
) -> Result<Vec<Pool>, (usize, usize, Abort)> {
    let (mut relay, request) = PoolRelay::begin(g, 7, 16, 16).unwrap();
    let (mut states, mut replies): (Vec<Making>, Vec<_>) =
        (0..3).map(|i| p[i].toss(&request, &fixed("fresh", i as u64)).unwrap()).unzip();
    let mut kept = Vec::new();
    for round in 1.. {
        let requests = relay.round(&replies).map_err(|e| (round, 3, e))?;
        replies.clear();
        for (i, (m, mut r)) in std::mem::take(&mut states).into_iter().zip(requests).enumerate() {
            net(round, i, &mut r);
            match m.step(&p[i], &r).map_err(|e| (round, i, e))? {
                Made::Round(m, message) => (states.push(*m), replies.push(message)).0,
                Made::Kept(pool) => kept.push(*pool),
            }
        }
        if relay.finished() {
            break;
        }
    }
    Ok(kept)
}
/// The number E + lo of each kit, if both holders of each group agree and the bits are those of such a number.
fn numbers(row: &Row, p: &[Pool]) -> Option<Vec<u32>> {
    let size = row.circle() as u32;
    let one = |n: usize| {
        let kit = |at: usize| &p[at].kits.0[n];
        let agree = |at: usize| {
            let (a, b) = (kit(at), kit((at + 1) % 3));
            a.mask[0] == b.mask[1] && a.bits[0] == b.bits[1]
        };
        let bits = kit(0).bits[0] ^ kit(1).bits[0] ^ kit(2).bits[0];
        let from: u32 = (0..3).map(|at| u32::from(kit(at).mask[0])).sum();
        let top = bits.count_ones().checked_sub(1)?;
        let verdicts = (0..size).all(|n| (bits >> ((from + n) % size)) & 1 == u128::from(n <= top));
        ((0..3).all(agree) && verdicts && top >= row.lo()).then_some(top)
    };
    (0..p[0].kits.0.len()).map(one).collect()
}

#[test]
fn the_circuit_has_its_printed_size() {
    for (row, bits, slots, layers) in [(1, 199, 682, 26), (4, 289, 990, 27)] {
        let p = Program::new(&Row::find(row).unwrap());
        assert_eq!((p.gates.len(), p.slots(), p.layers), (bits, slots, layers));
    }
}

#[test]
fn the_alias_tables_hold_the_ideal_masses() {
    for g in [3, 4] {
        let ((thr, other), n, one) = (alias(g), 1usize << g, 1u128 << 80);
        let mass =
            |i: usize| thr[i] + (0..n).filter(|&j| other[j] == i as u128).map(|j| one - thr[j]).sum::<u128>();
        for i in 0..n {
            let ideal = 2.0 * (1.0 - (-1.0 / n as f64).exp2()) * (-(i as f64) / n as f64).exp2() * n as f64;
            assert!((mass(i) as f64 / one as f64 / ideal - 1.0).abs() < 1e-14);
        }
        assert_eq!((0..n).map(mass).sum::<u128>(), one << g);
        assert!(thr.iter().all(|&x| x < one));
    }
    // Values of calc/variants/_ogive.py, which computes at 300 bits.
    assert_eq!(alias(3).1, [0, 0, 1, 2, 0, 0, 1, 3]);
    assert_eq!(alias(3).0[..4], [0, 0xdf3c40570fe7e19bd5cf, 0xdd5cb7ac74add56dc0d5, 0xbf7f8c145b44d3fe091a]);
    assert_eq!(alias(4).1, [0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 3, 7]);
    assert_eq!(alias(4).0[1..4], [0xe2b78837892f2ab8560f, 0xeff4e4f1caf2fc10d0d5, 0xebb5b383684a6e7517eb]);
    assert_eq!(alias(4).0[4..7], [0xfd599fd520f03094be4a, 0xd94b891e3dd2ee89d029, 0xc19f48a4ee1e2db54ed3]);
}

#[test]
fn kits_give_the_verdict_at_each_count_and_their_number_follows_its_law() {
    for (row, s) in [(3, 0b10110), (4, 7)] {
        let (g, p) = three(row);
        let (r, made) = (g.row(), metered(&g, &p, s, (64, 4096)).1);
        let (all, step) = (numbers(r, &made).unwrap(), 1u32 << r.g);
        // Classes of a quarter of ln 2, and the top value, which holds the tail.
        let (width, hi) = (step / 4, r.circle() as u32 - 1 - r.lo());
        let tail = |e: u32| if e > hi { 0.0 } else { (-f64::from(e) / f64::from(step)).exp2() };
        let class = |from: u32, to: u32| {
            let seen = all.iter().filter(|&&x| x - r.lo() >= from && x - r.lo() < to).count() as f64;
            let due = 4096.0 * (tail(from) - tail(to));
            (seen - due).powi(2) / due
        };
        let count = hi / width;
        let sum: f64 = (0..count).map(|c| class(c * width, (c + 1) * width)).sum::<f64>()
            + class(count * width, hi)
            + class(hi, hi + 1);
        assert!(sum < 60.0, "chi-square {sum} on {count} classes");
        let masks = |at: usize| made[at].kits.0.iter().map(|k| f64::from(k.mask[0])).sum::<f64>() / 4096.0;
        assert!((0..3).all(|at| (masks(at) / (r.circle() as f64 - 1.0) - 0.5).abs() < 0.03));
    }
}

#[test]
fn bytes_and_rounds_meet_the_printed_counts() {
    for (row, kits, bytes, rounds) in [(1, 16, 3022, 31), (1, 1024, 30_464, 31), (4, 1024, 42_368, 32)] {
        let (g, p) = three(row);
        let meter = metered(&g, &p, 7, (16, kits)).0;
        let t = meter.of(Phase::Offline);
        println!(
            "row {row}, {kits} kits: {:?} B, {:?} s, coordinator {} s",
            t.sent, t.cpu, t.coordinator_cpu
        );
        assert_eq!((t.sent.clone(), t.rounds), (vec![bytes; 3], rounds));
    }
    let (g, p) = deal(&description(Form::Pairs, 13, 3, 5, 0b01001), "pool");
    let (meter, made) = metered(&g, &p, 0b11011, (100, 0));
    assert_eq!(
        (meter.of(Phase::Offline).sent.clone(), meter.of(Phase::Offline).rounds),
        (vec![48, 48, 0, 48, 48], 1)
    );
    assert_eq!(made.iter().map(|x| x.i).collect::<Vec<_>>(), [1, 4, 2, 5]);
    let key = |at: usize| made[at].links[0].stream(b"test").public::<32>();
    assert!(key(0) == key(1) && key(2) == key(3) && key(0) != key(2));
}

#[test]
fn a_false_bit_fails_its_proof_and_passes_with_no_proof() {
    let (g, p) = three(1);
    let honest = numbers(g.row(), &run(&g, &p, |_, _, _| ()).unwrap()).unwrap();
    for (at, round) in [(0, 3), (1, 13), (2, 28)] {
        let lie = || cheating((at, round, 0), || run(&g, &p, |_, _, _| ()));
        assert!(matches!(lie(), Err((30, x, Abort::Nobody)) if x != at));
        let bad = without(Rule::Proof, lie).unwrap();
        assert!(numbers(g.row(), &bad) != Some(honest.clone()));
    }
}

#[test]
fn each_lie_in_the_check_is_refused() {
    let (g, p) = three(1);
    // False levels, false digests and so two chains of coins, false last points, and a false second toss.
    for (round, side, seen) in [(29, 0, 30), (29, 1, 30), (30, 0, 30), (30, 1, 30), (31, 2, 31)] {
        let lie = || cheating((1, round, side), || run(&g, &p, |_, _, _| ())).map(|_| ());
        assert!(matches!(lie(), Err((x, at, _)) if x == seen && at != 1), "{round} {side}");
        // With no digests in the MAC, the last points differ in four lies. The relay refuses the false toss.
        assert!(matches!(without(Rule::Chains, lie), Err((x, at, _)) if x == seen && at != 1));
    }
    assert!(without(Rule::Chains, || run(&g, &p, |_, _, _| ())).is_ok());
}

#[test]
fn a_changed_byte_is_refused_in_each_round() {
    let (g, p) = three(1);
    for round in 1..32 {
        for at in 0..3 {
            let flip = |x, i, r: &mut Vec<u8>| r[0] ^= u8::from((x, i) == (round, at));
            let (x, _, why) = run(&g, &p, flip).map(|_| ()).unwrap_err();
            let due = match (round, at) {
                (1 | 2, 0) => (round, Abort::Coordinator),
                (1 | 2, _) => (2, Abort::Coordinator),
                _ => (round.max(29), Abort::Nobody),
            };
            assert_eq!((x, why), due, "{round} {at}");
        }
    }
}

#[test]
fn each_field_is_tested_at_once_by_its_receiver() {
    let (g, p) = three(1);
    for at in 0..3 {
        // The own second digest; both MACs of Prove, Swap and Show, counted from the end; the own second string.
        let (own, macs) =
            (128 * (2 - at) + 1, [(29, 1), (29, 417), (30, 1), (30, 129), (31, 145), (31, 177)]);
        let cases = macs.into_iter().map(|(round, back)| (round, back, Abort::Nobody));
        for (round, back, due) in
            cases.chain([(1, own, Abort::Coordinator), (31, 48 * (2 - at) + 1, Abort::Coordinator)])
        {
            let flip = |x, i, r: &mut Vec<u8>| {
                if (x, i) == (round, at) {
                    let place = r.len() - back;
                    r[place] ^= 1;
                }
            };
            assert_eq!(run(&g, &p, flip).map(|_| ()), Err((round, at, due)), "{round} {back} {at}");
        }
    }
}

#[test]
fn each_request_has_its_exact_length() {
    let (g, p) = three(1);
    for (round, more) in (1..32).flat_map(|round| [(round, false), (round, true)]) {
        let change = |x, i, r: &mut Vec<u8>| {
            if (x, i) == (round, round % 3) {
                r.resize(if more { r.len() + 1 } else { r.len() - 1 }, 0);
            }
        };
        assert_eq!(run(&g, &p, change).map(drop), Err((round, round % 3, Abort::Malformed)));
    }
    let request = PoolRelay::begin(&g, 7, 16, 16).unwrap().1;
    assert_eq!(p[0].toss(&[&request[..], &[0]].concat(), &ones()).err(), Some(Abort::Malformed));
    let (g, p) = deal(&description(Form::Pairs, 13, 3, 4, 3), "pool");
    let request = PoolRelay::begin(&g, 15, 16, 0).unwrap().1;
    for (len, due) in [(192, Ok(())), (191, Err(Abort::Malformed)), (193, Err(Abort::Malformed))] {
        assert_eq!(p[0].toss(&request, &ones()).unwrap().0.step(&p[0], &vec![1; len]).map(drop), due);
    }
}

#[test]
fn a_toss_refuses_fresh_bytes_of_zeros() {
    let (g, p) = three(1);
    let request = PoolRelay::begin(&g, 7, 16, 16).unwrap().1;
    for (from, to, fine) in [(0, 96, false), (0, 48, false), (48, 96, false), (0, 47, true), (1, 95, true)] {
        let mut fresh = ones();
        fresh[from..to].fill(0);
        assert_eq!(p[0].toss(&request, &fresh).is_ok(), fine);
    }
    assert!(p[0].toss(&request, &[7; 96]).is_err());
    let (g, p) = deal(&description(Form::Pairs, 13, 3, 4, 3), "pool");
    let request = PoolRelay::begin(&g, 15, 16, 0).unwrap().1;
    let half = |first: u8| std::array::from_fn(|at| if at < 48 { first } else { 1 - first });
    assert!(p[0].toss(&request, &half(0)).is_err() && p[0].toss(&request, &half(1)).is_ok());
}

#[test]
fn a_toss_and_a_step_test_key_set_counts_and_signer() {
    let (g, p) = three(2);
    let order = |gid: &[u8], s: u16, j: u16, kits: u16| {
        [gid, &s.to_le_bytes(), &j.to_le_bytes(), &kits.to_le_bytes()].concat()
    };
    let toss = |r: &[u8]| p[0].toss(r, &fixed("fresh", 0)).map(|_| ());
    assert_eq!(toss(&order(&g.gid, 7, 16, 32)), Ok(()));
    assert_eq!(toss(&order(&g.gid, 7, 4096, 4096)), Ok(()));
    for (s, j, kits) in
        [(14, 16, 32), (3, 16, 32), (15, 16, 32), (19, 16, 32), (7, 0, 32), (7, 8, 32), (7, 48, 32)]
    {
        assert_eq!(toss(&order(&g.gid, s, j, kits)), Err(Abort::Refused));
    }
    for r in [order(&[0; 64], 7, 16, 32), order(&g.gid, 7, 16, 24), order(&g.gid, 7, 16, 4112)] {
        assert_eq!(toss(&r), Err(Abort::Refused));
    }
    assert_eq!(toss(&order(&g.gid, 7, 16, 32)[..69]), Err(Abort::Malformed));
    let other = deal(&description(Form::Three, 2, 2, 4, 0), "other").1;
    for (s, due) in [(&p[0], Ok(())), (&p[1], Err(Abort::Refused)), (&other[0], Err(Abort::Refused))] {
        let (m, own) = p[0].toss(&order(&g.gid, 7, 16, 32), &ones()).unwrap();
        assert_eq!(m.step(s, &[own, vec![0; 256]].concat()).map(|_| ()), due);
    }
    let (g, p) = deal(&description(Form::Slots, 14, 3, 5, 0b00011), "pool");
    let toss = |s, j| p[0].toss(&order(&g.gid, s, j, 0)[..68], &ones());
    assert!(toss(0b01111, 1).is_ok() && toss(0b01111, 4096).is_ok());
    assert!(
        [(0b11101, 1), (0b01111, 0), (0b01111, 4097), (0b00111, 1)].iter().all(|&(s, j)| toss(s, j).is_err())
    );
    for (own, due) in [(1, Ok(())), (2, Err(Abort::Coordinator))] {
        let list = [vec![own; 48], vec![0; 144]].concat();
        assert_eq!(toss(0b01111, 1).unwrap().0.step(&p[0], &list).map(|_| ()), due);
    }
}

#[test]
fn altered_messages_cause_no_panic_and_no_false_kit() {
    let (g, p) = three(4);
    let all: Vec<_> = p.iter().collect();
    let one = |meter: &mut Meter, seeds| {
        meter.begin(Phase::Offline);
        let (made, _) = pools::pool(meter, &g, &all, 7, (16, 16), seeds, 0)?;
        assert!(numbers(g.row(), &made).is_some());
        Ok::<_, String>(())
    };
    campaign(|| Meter::new(3), one).assert_clean();
}

/// A limit: the bits of layers carry no MAC until Swap, so a second run on the same bytes shows masks of a kept pool.
#[test]
fn one_party_that_repeats_its_bytes_shows_hidden_masks() {
    use crate::circuit::Op;
    let (g, p) = three(1);
    let fresh = |i: usize| fixed("fresh", i as u64);
    let (mut relay, request) = PoolRelay::begin(&g, 7, 64, 64).unwrap();
    let (mut states, mut replies): (Vec<Making>, Vec<_>) =
        (0..3).map(|i| p[i].toss(&request, &fresh(i)).unwrap()).unzip();
    let (mut asked, mut said, mut kept) = (Vec::new(), Vec::new(), Vec::new());
    loop {
        let requests = relay.round(&replies).unwrap();
        replies.clear();
        for (i, (m, r)) in std::mem::take(&mut states).into_iter().zip(requests).enumerate() {
            if i == 1 {
                asked.push(r.clone());
            }
            match m.step(&p[i], &r).unwrap() {
                Made::Round(m, x) => {
                    if i == 1 {
                        said.push(x.clone());
                    }
                    states.push(*m);
                    replies.push(x);
                }
                Made::Kept(pool) => kept.push(*pool),
            }
        }
        if relay.finished() {
            break;
        }
    }
    assert_eq!(kept.len(), 3);
    // The coordinator alone asks place 1 for a second pool, replays rounds 1 and 2, and flips one gate of layer 1.
    let (prog, w) = (Program::new(g.row()), 8);
    let of = |layer: usize| -> Vec<usize> {
        (0..prog.gates.len()).filter(|&t| prog.layer[prog.gates[t]] == layer).collect()
    };
    let only0 = |x: usize| matches!(&prog.ops[x], Op::Sum(v) if matches!(prog.ops[v[0]], Op::Only(y, _) if y == prog.masks[0]));
    let flip = of(1).iter().position(|&t| only0(prog.products(t)[0][0])).unwrap();
    let step = |m: Making, r: &[u8]| match m.step(&p[1], r).unwrap() {
        Made::Round(m, x) => (*m, x),
        _ => panic!(),
    };
    let (m, _) = p[1].toss(&request, &fresh(1)).unwrap();
    let (m, _) = step(m, &asked[0]);
    let (m, first) = step(m, &asked[1]);
    assert_eq!(first, said[1]);
    let mut r = asked[2].clone();
    r[w * flip..w * flip + w].iter_mut().for_each(|b| *b ^= 255);
    let (_, second) = step(m, &r);
    let diff: Vec<u8> = second.iter().zip(&said[2]).map(|(a, b)| a ^ b).collect();
    for j in 0..2 {
        let at = of(2)
            .iter()
            .position(|&t| prog.products(t).len() == 1 && prog.products(t)[0][0] == prog.masks[j])
            .unwrap();
        let right = (0..64)
            .filter(|&n| (diff[w * at + n / 8] >> (n % 8)) & 1 == (kept[2].kits.0[n].mask[1] >> j) & 1)
            .count();
        assert_eq!(right, 64);
    }
}
