//! The engine on dealt bits: honest runs, and under the feature lab each test of its rounds beside a twin.
use glaze_helped::Layout;
use glaze_helped::dealt::engine::{Engine, Next, Parts, Passed, Relay, Replies, levels, owned};
use glaze_helped::dealt::gf;
use glaze_helped::dealt::groups::{Groups, list};
use pingo::Abort;
use pingo::params::{Derived, Row, derive};
use rayon::prelude::*;

fn numbers(t: usize) -> Derived {
    let chain = if t == 25 { 15 } else { 13 };
    derive(&Row { t, n: t, f: t / 2, active: t, dev1: 120_000, dev2: 21_250, b: 430, level: 206, chain })
}

/// What a run leaves: each signer's result, or the round and reason of its refusal, the coordinator's coins, the bytes
/// that each place sent and received, and the rounds.
struct Ran {
    ends: Vec<Result<Passed, (usize, Abort)>>,
    coins: Option<(Vec<u16>, [u8; 64])>,
    bytes: Vec<[usize; 2]>,
    rounds: usize,
    /// The values of the first drawn bits, under the feature lab.
    #[cfg_attr(not(feature = "lab"), allow(dead_code))]
    drawn: Vec<u8>,
}

type Start<'a> = &'a (dyn Fn(Parts, &[u8; 64]) -> (Engine, Vec<u8>) + Sync);
/// Sees the round, then the messages (false) or the replies (true).
type Change<'a> = &'a mut dyn FnMut(usize, bool, &mut Vec<Vec<u8>>);

fn play(t: usize, a: usize, layout: Layout, name: u8, start: Start, change: Change) -> Ran {
    let keys: Vec<Groups> = (0..t).into_par_iter().map(|me| Groups::dealt(t, me, a, &[name])).collect();
    play_on(&keys, a, layout, name, start, change)
}

fn play_on(keys: &[Groups], a: usize, layout: Layout, name: u8, start: Start, change: Change) -> Ran {
    let t = keys.len();
    let (d, pid) = (numbers(t), [name; 64]);
    let parts = |j: usize| Parts { d: &d, keys: &keys[j] };
    let (mut engines, mut sent): (Vec<_>, Vec<_>) =
        (0..t).into_par_iter().map(|j| start(parts(j), &pid)).unzip();
    let mut relay = Relay::new(&d, a, &pid, layout);
    let mut ran = Ran { ends: Vec::new(), coins: None, bytes: vec![[0; 2]; t], rounds: 0, drawn: Vec::new() };
    loop {
        ran.rounds += 1;
        change(ran.rounds, false, &mut sent);
        let mut replies = match relay.round(&sent).expect("messages of their lengths") {
            Replies::Each(r) => r,
            Replies::Last(r, coins) => {
                ran.coins = Some((coins.masked, coins.digest));
                r
            }
        };
        change(ran.rounds, true, &mut replies);
        (0..t).for_each(|j| {
            ran.bytes[j] = [ran.bytes[j][0] + sent[j].len(), ran.bytes[j][1] + replies[j].len()]
        });
        assert!(engines.iter().all(|e| e.at_last() == ran.coins.is_some()));
        let step = |(j, e): (usize, Engine)| e.step(parts(j), &replies[j], &[name ^ j as u8; 32]);
        let moves: Vec<_> = engines.into_par_iter().enumerate().map(step).collect();
        if moves.iter().any(|m| !matches!(m, Ok(Next::Send(..)))) {
            let end = |m| match m {
                Ok(Next::Pass(p)) => Ok(p),
                Ok(Next::Send(..)) => Err((0, Abort::Refused)),
                Err(e) => Err((ran.rounds, e)),
            };
            ran.ends = moves.into_iter().map(end).collect();
            return ran;
        }
        let next = |m| if let Ok(Next::Send(e, out)) = m { (e, out) } else { unreachable!() };
        (engines, sent) = moves.into_iter().map(next).unzip();
        #[cfg(feature = "lab")]
        if ran.rounds == 1 && t < 25 {
            let count = (glaze_helped::dealt::engine::counts(&d.row).0 + 81 + d.row.chain) * layout.count();
            let all: Vec<Vec<u8>> = engines.iter().map(|e| e.drawn(count)).collect();
            ran.drawn = (0..count).map(|k| at(&all.iter().map(|x| x[k]).collect::<Vec<_>>(), 0)).collect();
        }
    }
}

/// The value at x of the polynomial through the first f + 1 points.
fn at(points: &[u8], x: u8) -> u8 {
    let xs: Vec<u8> = (1..=points.len() as u8 / 2 + 1).collect();
    gf::weights(&xs, x).iter().zip(points).fold(0, |s, (&w, &y)| s ^ gf::mul(w, y))
}

/// The coins E = d less all masks, once all have passed with one result and points of degree f on the owners' bits.
fn coins(ran: &Ran, layout: Layout) -> Vec<u16> {
    let all: Vec<&Passed> = ran.ends.iter().map(|e| e.as_ref().expect("a pass")).collect();
    let (masked, digest) = ran.coins.clone().unwrap();
    assert!(all.iter().all(|p| p.coins.masked == masked && p.coins.digest == digest));
    for i in 0..all.len() {
        for k in 0..owned(layout) {
            let points: Vec<u8> = all.iter().map(|p| p.points[i][k]).collect();
            assert_eq!(at(&points, 0), all[i].own[k]);
            assert!((0..points.len()).all(|j| at(&points, j as u8 + 1) == points[j]));
        }
    }
    let mask = |p: &&Passed, k: usize| (0..13).map(|l| (p.own[13 * k + l] as u16) << l).sum::<u16>();
    let coin = |k: usize| all.iter().fold(masked[k], |x, p| x.wrapping_sub(mask(p, k))) & 8191;
    (0..layout.count()).map(coin).collect()
}

fn honest(t: usize, a: usize, layout: Layout) -> Ran {
    play(t, a, layout, 1, &|p, pid| Engine::start(p, pid, layout), &mut |_, _, _| {})
}

#[test]
fn honest_runs_pass() {
    for (t, a, blocks, attempts) in
        [(3, 1, 1, 1), (5, 1, 1, 1), (5, 2, 3, 2), (7, 2, 9, 8), (9, 2, 2, 40), (5, 1, 11, 100)]
    {
        let layout = Layout { blocks, attempts };
        let (ran, d) = (honest(t, a, layout), numbers(t));
        assert_eq!(ran.rounds, 28 + levels(&d.row, layout).len());
        let e = coins(&ran, layout);
        assert!(e.iter().all(|&x| (x as usize) < 256 * d.row.chain || x & !255 == d.far));
        if e.len() > 1000 {
            let low = e.iter().filter(|&&x| x < 256).count() as f64 / e.len() as f64;
            assert!((low - 0.5).abs() < 0.06, "{low}");
        }
    }
}

/// Bytes and rounds at 13 of 25, beside code/calc/variants/dealt_coin_costs.out: 154 and 537 kB in 35 rounds.
#[test]
fn a_pool_of_a_thousand_among_twenty_five() {
    let layout = Layout { blocks: 125, attempts: 8 };
    let ran = honest(25, 4, layout);
    let most = |i: usize| ran.bytes.iter().map(|b| b[i]).max().unwrap();
    coins(&ran, layout);
    assert!(ran.rounds == 35 && most(0) < 156_000 && most(1) < 545_000);
}

/// All messages of one run among seven, by their hash.
#[test]
fn vector_of_a_run() {
    let (layout, mut all) = (Layout { blocks: 3, attempts: 5 }, Vec::new());
    play(7, 2, layout, 9, &|p, pid| Engine::start(p, pid, layout), &mut |_, _, m| all.extend(m.concat()));
    let got = harness::hex(&pingo::hash::bytes::<16>("pingo/test", &[&all]));
    assert_eq!((all.len(), &got[..]), (101_093, "d30000e12bbc4227e0cb435fa37867ce"));
}

/// A reply of another length, or with a bit set that holds no value, is refused in each round.
#[test]
fn malformed_replies_are_refused() {
    let layout = Layout { blocks: 1, attempts: 3 };
    let good = honest(5, 1, layout);
    for round in 1..=good.rounds {
        for how in 0..5 {
            let mut touched = true;
            let mut change = |r: usize, reply: bool, m: &mut Vec<Vec<u8>>| {
                let len = m[2].len();
                match (r == round && reply, how) {
                    (false, _) => {}
                    (_, 0) => m[2].truncate(len - 1),
                    (_, 1) => m[2].push(0),
                    (_, 2) => m[2].truncate(len.min(33) - 1),
                    // The slice of the bits of place 1 has 5 times 212 bits, after 106 bytes for place 0.
                    (_, 3) if r == 1 => m[2][238] |= 128,
                    (_, 3) => touched = false,
                    // The last slice, point or sum, or the first element, ends in a bit with no value.
                    _ if r == 1 => m[2][len - 33] |= 128,
                    _ if r == 4 => m[2][len - 33] |= 128,
                    _ if (14..=26).contains(&r) => m[2][len - 1] |= 128,
                    _ if r > 26 && r != good.rounds - 1 => m[2][31] |= 128,
                    _ => touched = false,
                }
            };
            let ran = play(5, 1, layout, 1, &|p, pid| Engine::start(p, pid, layout), &mut change);
            let want = if touched { Some((round, Abort::Malformed)) } else { None };
            assert_eq!(ran.ends[2].as_ref().err().copied(), want, "round {round}, change {how}");
        }
    }
}

/// Past the owned slices, the top bit of a byte holds no value at the end of the drawn bits or of the whole values only.
#[test]
fn drawn_slices_have_zero_fill() {
    let d = numbers(5);
    let keys: Vec<Groups> = (0..5).map(|me| Groups::dealt(5, me, 1, b"k")).collect();
    let ends = |attempts: usize| {
        let layout = Layout { blocks: 1, attempts };
        let start = |j: usize| Engine::start(Parts { d: &d, keys: &keys[j] }, &[0; 64], layout);
        let sent: Vec<_> = (0..5).map(|j| start(j).1).collect();
        let Ok(Replies::Each(replies)) = Relay::new(&d, 1, &[0; 64], layout).round(&sent) else { panic!() };
        let refused = |&at: &usize| {
            let mut reply = replies[2].clone();
            reply[at] ^= 128;
            start(2).0.step(Parts { d: &d, keys: &keys[2] }, &reply, &[0; 32]).is_err()
        };
        let from = 3 * (4 * owned(layout)).div_ceil(8) + (5 * owned(layout)).div_ceil(8);
        (from..replies[2].len() - 33).filter(refused).count()
    };
    let all: Vec<usize> = (1..5).map(ends).collect();
    assert!(all.contains(&1) && all.iter().all(|&x| x < 2), "{all:?}");
}

/// Another note changes the digest alone, and so the pads: about half the bits of the next terms move.
#[test]
fn terms_travel_under_pads() {
    let layout = Layout { blocks: 2, attempts: 40 };
    let third = |flip: u8| {
        let mut kept = Vec::new();
        play(5, 1, layout, 1, &|p, pid| Engine::start(p, pid, layout), &mut |r, reply, m| {
            let last = m[0].len() - 1;
            m[0][last] ^= flip * (r == 2 && reply) as u8;
            if r == 3 && !reply {
                kept = m[0][..last + 1 - 128].to_vec();
            }
        });
        kept
    };
    let (one, two) = (third(0), third(1));
    let moved: u32 = one.iter().zip(&two).map(|(x, y)| (x ^ y).count_ones()).sum();
    assert!(one.len() > 150 && (moved as f64 / one.len() as f64 - 4.0).abs() < 0.6, "{moved}");
}

/// Another key for the pair of the places 0 and 1 leaves all dealings, sums and coins as they are, and moves half of
/// the bits of each message of terms or of a level.
#[test]
fn each_round_has_its_pads() {
    let (layout, set) = (Layout { blocks: 2, attempts: 40 }, [0, 1, 2, 3, 4, 5, 6]);
    let run = |flip: u8| {
        let one = |me: usize| {
            let base = Groups::dealt(7, me, 3, b"k");
            let seed = |&g: &u32| base.seed(g).map(|x| x ^ (flip * (g == 0b11) as u8));
            Groups::new(&set, me, 3, list(7, 3, me).unwrap().iter().map(seed).collect()).unwrap()
        };
        let (keys, mut sent): (Vec<_>, Vec<Vec<u8>>) = ((0..7).map(one).collect(), Vec::new());
        let start = |p: Parts, pid: &[u8; 64]| Engine::start(p, pid, layout);
        let ran = play_on(&keys, 3, layout, 1, &start, &mut |_, reply, m| {
            sent.extend((!reply).then(|| m[0].clone()))
        });
        (ran.coins.unwrap(), sent)
    };
    let ((coins, one), (again, two)) = (run(0), run(1));
    assert!(coins == again && one[0][..one[0].len() - 192] == two[0][..two[0].len() - 192]);
    for r in 2..one.len() - 1 {
        let len = one[r - 1].len() - [32, 192, 224].get(r - 2).unwrap_or(&0);
        let moved: u32 = one[r - 1][..len].iter().zip(&two[r - 1]).map(|(x, y)| (x ^ y).count_ones()).sum();
        assert!(
            (moved as f64 - 4.0 * len as f64).abs() < 8.0 * (len as f64).sqrt(),
            "round {r}: {moved} of {len}"
        );
    }
}

/// No two sums of the rounds 3 to 13 lie under one mask: each pair differs in about half of the attempts.
#[test]
fn kept_outputs_of_later_rounds_have_masks_of_their_own() {
    let (layout, mut all) = (Layout { blocks: 1, attempts: 512 }, Vec::new());
    play(5, 1, layout, 1, &|p, pid| Engine::start(p, pid, layout), &mut |r, reply, m| {
        if reply && (3..14).contains(&r) {
            all.extend(m[0].chunks(64).take(m[0].len() / 64 - 3 * (r < 5) as usize).map(<[u8]>::to_vec));
        }
    });
    assert!(all.len() > 50);
    for (i, x) in all.iter().enumerate() {
        for y in &all[..i] {
            let apart: u32 = x.iter().zip(y).map(|(a, b)| (a ^ b).count_ones()).sum();
            assert!(apart.abs_diff(256) < 64, "{apart}");
        }
    }
}

#[test]
fn the_relay_stops_after_its_last_round() {
    let (layout, mut all) = (Layout { blocks: 1, attempts: 1 }, Vec::new());
    let start = |p: Parts, pid: &[u8; 64]| Engine::start(p, pid, layout);
    play(5, 1, layout, 1, &start, &mut |_, reply, m| all.extend((!reply).then(|| m.clone())));
    let mut relay = Relay::new(&numbers(5), 1, &[1; 64], layout);
    assert!(all.iter().all(|m| relay.round(m).is_ok()));
    assert_eq!(relay.round(&all[all.len() - 1]).err(), Some(Abort::Refused));
}

#[test]
fn the_relay_refuses_other_counts_and_lengths() {
    let (d, layout) = (numbers(5), Layout { blocks: 1, attempts: 1 });
    let keys: Vec<Groups> = (0..5).map(|me| Groups::dealt(5, me, 1, b"k")).collect();
    let sent: Vec<_> =
        keys.iter().map(|keys| Engine::start(Parts { d: &d, keys }, &[0; 64], layout).1).collect();
    let first = |m: &[Vec<u8>]| Relay::new(&d, 1, &[0; 64], layout).round(m).err();
    assert_eq!((first(&sent), first(&sent[1..])), (None, Some(Abort::Refused)));
    let mut short = sent.clone();
    short[4].pop();
    assert_eq!(first(&short), Some(Abort::Malformed));
}

#[cfg(feature = "lab")]
mod lab {
    use super::*;
    use glaze_helped::dealt::engine::{chain, counts, rule};
    use glaze_helped::dealt::gf::Big;
    use pingo::hash;

    const T: usize = 5;
    const SMALL: Layout = Layout { blocks: 1, attempts: 8 };
    type Move<'a> = &'a dyn Fn(usize, bool, &[u8; 64], &mut Vec<Vec<u8>>);

    /// A run among five with some rules left out. The move also sees the digest before the round, on what place 0 got.
    fn run(layout: Layout, rules: u32, lie: [u8; 2], change: Move) -> Ran {
        let start = |p: Parts, pid: &[u8; 64]| {
            Engine::start_without(p, pid, layout, rules, if p.keys.me == 4 { lie } else { [0; 2] })
        };
        let (mut g, mut own, last) = ([1u8; 64], Vec::new(), 26 + levels(&numbers(T).row, layout).len());
        play(T, 1, layout, 1, &start, &mut |r, reply, m| {
            change(r, reply, &g, m);
            let (len, macs) = (m[0].len(), if r == 4 { 32 } else { 0 });
            if !reply && (r == 2 || r == 4) {
                own = m[0][len - 4 * macs - 32..len - 4 * macs].to_vec();
            } else if reply && (r == 2 || r == 4) {
                let at = len - macs - 128;
                g = chain(r, &g, &m[0][..at], &[&own, &m[0][at..len - macs]].concat()).0;
            } else if reply && r <= last {
                g = chain(
                    r,
                    &g,
                    &m[0][..[0, len.saturating_sub(32), len][(r > 1) as usize + (r > 3) as usize]],
                    &[],
                )
                .0;
            }
        })
    }

    /// The coin of each attempt, from the values of the fair bits.
    fn clear(ran: &Ran, layout: Layout) -> Vec<u16> {
        let (d, n) = (numbers(ran.ends.len()), layout.count());
        let one = |k: usize| {
            let up = |from: usize, count: usize| {
                (0..count).map(|s| (ran.drawn[(from + s) * n + k] as u64) << s).sum()
            };
            let down =
                |from: usize| (0..43).map(|s| (ran.drawn[(from + s) * n + k] as u64) << (42 - s)).sum();
            pingo::coin::of_bits(&d, up(94, d.row.chain), [up(0, 4), up(47, 4)], [down(4), down(51)])
        };
        (0..n).map(one).collect()
    }

    /// Whether all passed, and the masked coins are not the coins plus the masks.
    fn false_coin(ran: &Ran, layout: Layout) -> bool {
        let all: Vec<&Passed> = ran.ends.iter().map(|e| e.as_ref().expect("a pass")).collect();
        let mask = |p: &&Passed, k: usize| (0..13).map(|l| (p.own[13 * k + l] as u16) << l).sum::<u16>();
        let coin =
            |k: usize| all.iter().fold(all[0].coins.masked[k], |x, p| x.wrapping_sub(mask(p, k))) & 8191;
        (0..layout.count()).map(coin).collect::<Vec<_>>() != clear(ran, layout)
    }

    /// The round in which the first places refused with Test, or None if they passed.
    fn refused(ran: &Ran, places: usize) -> Option<usize> {
        let round =
            |e: &Result<Passed, (usize, Abort)>| e.as_ref().err().filter(|e| e.1 == Abort::Test).map(|e| e.0);
        assert!(
            ran.ends[..places]
                .iter()
                .all(|e| round(e) == round(&ran.ends[0]) && e.is_ok() == round(e).is_none())
        );
        round(&ran.ends[0])
    }

    fn last(layout: Layout) -> usize {
        28 + levels(&numbers(T).row, layout).len()
    }

    fn big(bytes: &[u8]) -> Big {
        Big::of_stream(bytes[..32].try_into().unwrap())
    }

    fn add(to: &mut [u8], x: &Big) {
        let mut bytes = Vec::new();
        x.encode(&mut bytes);
        to.iter_mut().zip(bytes).for_each(|(a, b)| *a ^= b);
    }

    /// The weight of node i among n at a coin.
    fn basis(n: usize, i: usize, coin: &Big) -> Big {
        let step =
            |x: Big, l: usize| x.times(&coin.plus(&Big::small(l as u8))).scale(gf::inverse((i ^ l) as u8));
        (0..n).filter(|&l| l != i).fold(Big::ONE, step)
    }

    /// The values at 0 of the last lists, from the messages, and T(X Y) + Z.
    fn opened(m: &[Vec<u8>]) -> (Vec<Big>, Big) {
        let w = gf::weights(&[1, 2, 3], 0);
        let value = |e: usize| (0..3).fold(Big::ZERO, |s, j| s.plus(&big(&m[j][32 * e..]).scale(w[j])));
        let v: Vec<Big> = (0..11).map(value).collect();
        let u = |from: usize, t: usize| Big(core::array::from_fn(|c| v[from + c].0[t]));
        let term =
            |i: usize| u(0, i / 5).times(&u(5, i % 5)).scale(gf::trace(gf::mul(1 << (i / 5), 1 << (i % 5))));
        let gap = (0..25).fold(v[10], |s, i| s.plus(&term(i)));
        ((0..10).map(|i| u(i / 5 * 5, i % 5)).collect(), gap)
    }

    /// The top bit of the first masked coin, flipped for all.
    fn flip_top(r: usize, reply: bool, m: &mut [Vec<u8>]) {
        m.iter_mut().filter(|_| r == 26 && reply).for_each(|x| x[0] ^= 1);
    }

    #[test]
    fn masked_coins_are_coins_plus_masks() {
        for layout in [SMALL, Layout { blocks: 30, attempts: 9 }] {
            let ran = run(layout, 0, [0; 2], &|_, _, _, _| {});
            assert_eq!(coins(&ran, layout), clear(&ran, layout));
        }
        let (layout, start) = (SMALL, |p: Parts, pid: &[u8; 64]| Engine::start(p, pid, SMALL));
        let ran = play(9, 2, layout, 3, &start, &mut |_, _, _| {});
        assert_eq!(coins(&ran, layout), clear(&ran, layout));
    }

    /// In round 2 the first 23 outputs are products of two fair wires. Output number o lies under the drawn wire that
    /// follows the fair ones by o.
    #[test]
    fn each_kept_output_has_a_mask_of_its_own() {
        let (layout, sums) = (Layout { blocks: 1, attempts: 96 }, std::cell::RefCell::new(Vec::new()));
        let ran = run(layout, 0, [0; 2], &|r, reply, _, m| {
            if r == 2 && reply {
                sums.replace(m[0].clone());
            }
        });
        let wire = |w: usize| (0..96).map(|k| (ran.drawn[96 * w + k] as u128) << k).sum::<u128>();
        let fair: Vec<u128> = (0..94 + numbers(T).row.chain).map(wire).collect();
        for o in 0..23 {
            let sum = (0..12).map(|i| (sums.borrow()[12 * o + i] as u128) << (8 * i)).sum::<u128>();
            let form = sum ^ wire(fair.len() + o);
            assert!(fair.iter().any(|a| fair.iter().any(|b| a != b && a & b == form)), "output {o}");
        }
    }

    #[test]
    fn each_sum_of_macs_is_tested() {
        let end = last(SMALL);
        let all = [
            (1, rule::JOIN),
            (3, rule::FIRST_ECHO),
            (4, rule::FORM_MACS),
            (end - 1, rule::SECOND_ECHO),
            (end, rule::LAST_MACS),
        ];
        for (round, off) in all {
            let change = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
                m.iter_mut().filter(|_| r == round && reply).for_each(|x| *x.last_mut().unwrap() ^= 4);
            };
            assert_eq!(refused(&run(SMALL, 0, [0; 2], &change), T), Some(round));
            assert_eq!(refused(&run(SMALL, off, [0; 2], &change), T), None);
        }
    }

    /// The coordinator alone adds a polynomial with 1 at 0 to the first bit of an owner. Only the next place reads plane 0.
    #[test]
    fn an_honest_bit_flips_without_the_first_echo_or_its_words() {
        let shift = |i: usize, c: u8, j: usize| {
            let (own, x) = (i as u8 + 1, j as u8 + 1);
            gf::mul(gf::mul(x ^ own, gf::inverse(own)), 1 ^ gf::mul(c, x))
        };
        let fits = |&(i, c): &(usize, u8)| (2..T).all(|j| shift(i, c, (i + j) % T) & 1 == 0);
        let (i, c) = (0..T).flat_map(|i| (0..32).map(move |c| (i, c))).find(fits).expect("a polynomial");
        let change = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            for (j, plane) in (0..5 * T).map(|x| (x / 5, x % 5)).filter(|x| x.0 != i && r == 1 && reply) {
                let reads = |l: usize| (j == (l + 1) % T) as usize;
                let before = (0..i).filter(|&l| l != j).map(|l| ((4 + reads(l)) * owned(SMALL)).div_ceil(8));
                let at = 8 * before.sum::<usize>() + (plane + reads(i)).saturating_sub(1) * owned(SMALL);
                m[j][at / 8] ^= ((shift(i, c, j) >> plane) & 1) << (at % 8);
            }
        };
        assert_eq!(run(SMALL, 0, [0; 2], &change).ends[(i + 1) % T].as_ref().err(), Some(&(3, Abort::Test)));
        for off in [rule::FIRST_ECHO, rule::WORDS] {
            let ran = run(SMALL, off, [0; 2], &change);
            assert!(false_coin(&ran, SMALL));
        }
    }

    /// A false slice of a drawn value at one place, and a list of points that fits but was not sent.
    #[test]
    fn the_test_of_form() {
        for j in 0..T {
            let stray = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
                let at = m[j].len().saturating_sub(34);
                m[j][at] ^= (r == 1 && reply) as u8;
            };
            assert_eq!(refused(&run(SMALL, 0, [0; 2], &stray), T), Some(4));
            assert_ne!(refused(&run(SMALL, rule::FORM_DEGREE, [0; 2], &stray), T), Some(4));
        }
        let high = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            let at = 4 * (4 * owned(SMALL)).div_ceil(8) + owned(SMALL).div_ceil(8) + 400;
            m[2].iter_mut().skip(at).take((r == 1 && reply) as usize).for_each(|x| *x ^= 1);
        };
        assert_eq!(refused(&run(SMALL, 0, [0; 2], &high), T), Some(4));
        assert_ne!(refused(&run(SMALL, rule::FORM_DEGREE, [0; 2], &high), T), Some(4));
        let moved = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            for j in (1..T).filter(|_| r == 4 && reply) {
                let at = m[0].len() - 32 * (T + 1 - j);
                add(&mut m[0][at..], &Big::small((j as u8 + 1) ^ 1));
            }
        };
        assert_eq!(refused(&run(SMALL, 0, [0; 2], &moved), 1), Some(4));
        assert_eq!(refused(&run(SMALL, rule::FORM_MACS, [0; 2], &moved), 1), Some(last(SMALL) - 1));
    }

    /// An owner lists a false value and echoes on it, which an echo with no words plays. One point then lies off.
    #[test]
    fn the_test_of_form_reads_owned_bits() {
        let stray = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            m[1][0] ^= (r == 1 && reply) as u8;
        };
        assert_eq!(refused(&run(SMALL, rule::WORDS, [0; 2], &stray), T), Some(4));
        assert_ne!(refused(&run(SMALL, rule::WORDS | rule::FORM_DEGREE, [0; 2], &stray), T), Some(4));
    }

    /// A dealer lists a false part off the domain, so that a value is no bit.
    #[test]
    fn values_are_bits() {
        for (lie, off) in
            [([2, 0], rule::OWNED), ([16, 0], rule::OWNED), ([0, 4], rule::DRAWN), ([0, 8], rule::DRAWN)]
        {
            assert_eq!(refused(&run(SMALL, 0, lie, &|_, _, _, _| {}), T), Some(last(SMALL)));
            let ran = run(SMALL, off, lie, &|_, _, _, _| {});
            assert_eq!(refused(&ran, T), None);
            let first: Vec<u8> = ran.ends.iter().flatten().map(|p| p.points[4][0]).collect();
            assert!(at(&first, 0) > 1 || ran.drawn.iter().any(|&x| x > 1));
        }
    }

    #[test]
    fn false_replies_fail_their_rows() {
        let kept = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            m.iter_mut().filter(|_| r == 13 && reply).for_each(|x| x[0] ^= 1);
        };
        let open = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| flip_top(r, reply, m);
        for (change, off) in [(&kept as Move, rule::KEPT), (&open, rule::OPEN), (&open, rule::TRACE)] {
            assert_eq!(refused(&run(SMALL, 0, [0; 2], change), T), Some(last(SMALL)));
            assert!(false_coin(&run(SMALL, off, [0; 2], change), SMALL));
        }
    }

    /// With weights known before round 26 ends, false bits whose weights sum to zero pass.
    #[test]
    fn weights_follow_the_last_reply() {
        let layout = Layout { blocks: 32, attempts: 8 };
        let change = |r: usize, reply: bool, g: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            if r != 26 || !reply {
                return;
            }
            let (mut s, mut base) = (chain(26, g, &[], &[]).1, Vec::<(Big, usize, [u8; 32])>::new());
            for k in 0..256 {
                let (mut x, mut set) = (Big::draw(&mut s), [0u8; 32]);
                set[k / 8] = 1 << (k % 8);
                for (y, _, other) in base.iter().filter(|_| true) {
                    let z = (0..255).find(|z| (y.0[z / 51] >> (z % 51)) & 1 == 1).unwrap();
                    if (x.0[z / 51] >> (z % 51)) & 1 == 1 {
                        x = x.plus(y);
                        set.iter_mut().zip(other).for_each(|(a, b)| *a ^= b);
                    }
                }
                if x == Big::ZERO {
                    return m.iter_mut().for_each(|m| m.iter_mut().zip(set).for_each(|(a, b)| *a ^= b));
                }
                base.push((x, k, set));
            }
        };
        assert_eq!(refused(&run(layout, 0, [0; 2], &change), T), Some(last(layout)));
        assert!(false_coin(&run(layout, rule::WEIGHTS, [0; 2], &change), layout));
    }

    /// With the coin of the first level known, an error at the last node cancels the error at node 0.
    #[test]
    fn a_coin_follows_its_reply_and_is_no_node() {
        let (row, weight) = (numbers(T).row, std::cell::Cell::new(Big::ZERO));
        let change = |r: usize, reply: bool, g: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            flip_top(r, reply, m);
            if r == 26 && reply {
                let mut s = chain(26, g, &m[0], &[]).1;
                let all: Vec<Big> = (0..1024 + counts(&row).0).map(|_| Big::draw(&mut s)).collect();
                weight.set(all[0].times(&all[all.len() - 1]));
            } else if r == 27 && reply {
                let (coin, n) = (Big::draw(&mut chain(27, g, &[], &[]).1), m[0].len() / 32 + 1);
                let error = weight.get().times(&basis(n, 0, &coin)).times(&basis(n, n - 1, &coin).inverse());
                m.iter_mut().for_each(|x| add(&mut x[32 * (n - 2)..], &error));
            }
        };
        assert_eq!(refused(&run(SMALL, 0, [0; 2], &change), T), Some(last(SMALL)));
        assert!(false_coin(&run(SMALL, rule::COINS, [0; 2], &change), SMALL));
        assert_eq!(refused(&run(SMALL, rule::HASHED_COIN, [0; 2], &|_, _, _, _| {}), T), Some(27));
    }

    /// The coordinator moves the points of Z that it shows, by a line through zero at the reader's point.
    #[test]
    fn the_last_lists_carry_macs() {
        let gap = std::cell::Cell::new(Big::ZERO);
        let change = |r: usize, reply: bool, _: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            flip_top(r, reply, m);
            if r == last(SMALL) && !reply {
                gap.set(opened(m).1);
            }
            for (v, j) in
                (0..T * T).map(|i| (i / T, i % T)).filter(|(v, j)| v != j && r == last(SMALL) && reply)
            {
                let line = gf::mul((j as u8 + 1) ^ (v as u8 + 1), gf::inverse(v as u8 + 1));
                add(&mut m[v][352 * (j - (j > v) as usize) + 320..], &gap.get().scale(line));
            }
        };
        assert_eq!(refused(&run(SMALL, 0, [0; 2], &change), T), Some(last(SMALL)));
        assert!(false_coin(&run(SMALL, rule::LAST_MACS, [0; 2], &change), SMALL));
    }

    /// A cheater at place 2 moves its own point of Z under true MACs.
    #[test]
    fn the_last_lists_have_degree_f() {
        let keys = Groups::dealt(T, 2, 1, &[1]);
        let change = |r: usize, reply: bool, g: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            flip_top(r, reply, m);
            if r == last(SMALL) && !reply {
                let shift = opened(m).1.scale(gf::inverse(gf::weights(&[1, 2, 3], 0)[2]));
                add(&mut m[2][320..], &shift);
                m[2].truncate(352);
                for v in [0, 1, 3, 4] {
                    let parts: [&[u8]; 6] = [keys.pair(v).0, &[2], g, &[2, 0], &[v as u8, 0], &m[2][..352]];
                    let mac = hash::bytes::<32>("pingo/dealt-list", &parts);
                    m[2].extend(mac);
                }
            }
        };
        assert_eq!(refused(&run(SMALL, 0, [0; 2], &change), 2), Some(last(SMALL)));
        let ran = run(SMALL, rule::LAST_DEGREE, [0; 2], &change);
        assert_eq!(refused(&ran, 2), None);
        assert_ne!(ran.ends[0].as_ref().unwrap().coins.masked, ran.coins.unwrap().0);
    }

    /// A cheater at place 4 moves one element of its last list under true MACs. The values at 0 do not read it.
    #[test]
    fn each_element_of_the_last_lists_has_degree_f() {
        let keys = Groups::dealt(T, 4, 1, &[1]);
        for e in [0, 4, 5, 9, 10] {
            let change = |r: usize, reply: bool, g: &[u8; 64], m: &mut Vec<Vec<u8>>| {
                if r == last(SMALL) && !reply {
                    m[4][32 * e] ^= 1;
                    m[4].truncate(352);
                    for v in 0..4 {
                        let parts: [&[u8]; 6] =
                            [keys.pair(v).0, &[2], g, &[4, 0], &[v as u8, 0], &m[4][..352]];
                        let mac = hash::bytes::<32>("pingo/dealt-list", &parts);
                        m[4].extend(mac);
                    }
                }
            };
            assert_eq!(refused(&run(SMALL, 0, [0; 2], &change), 4), Some(last(SMALL)));
            assert_eq!(refused(&run(SMALL, rule::LAST_DEGREE, [0; 2], &change), 4), None);
        }
    }

    /// Without its mask the last Y lies in L, and one trace of the last X is a known sum of all owned and drawn bits.
    #[test]
    fn the_last_masks_hide() {
        let (row, seen) = (numbers(T).row, std::cell::RefCell::new((Vec::new(), Vec::new())));
        let look = |r: usize, reply: bool, g: &[u8; 64], m: &mut Vec<Vec<u8>>| {
            if reply && (26..last(SMALL) - 1).contains(&r) {
                seen.borrow_mut().0.push(chain(r, g, &m[0], &[]).1);
            } else if r == last(SMALL) && !reply {
                seen.borrow_mut().1 = opened(m).0;
            }
        };
        for off in [0, rule::MASK_X, rule::MASK_Y] {
            let ran = run(SMALL, off, [0; 2], &look);
            let (mut streams, u) = seen.take();
            assert_eq!(u[6..].iter().all(|x| *x == Big::ZERO), off == rule::MASK_Y);
            let (plan, mut at, mut sum) = (levels(&row, SMALL), counts(&row).1 * 8, Big::ZERO);
            let near: Vec<Big> = (0..1024 + counts(&row).0).map(|_| Big::draw(&mut streams[0])).collect();
            let lists = ran.ends.iter().flatten().map(|p| &p.own).chain([&ran.drawn]);
            for chunk in lists.flat_map(|x| x.chunks(1024)) {
                let far: Vec<Big> = (0..4).map(|_| Big::draw(&mut streams[0])).collect();
                let inner = chunk.iter().zip(&near).fold(Big::ZERO, |s, (&x, w)| s.plus(&w.scale(x)));
                sum = sum.plus(&far[0].times(&inner));
            }
            for (i, &b) in plan.iter().enumerate() {
                let size = 1 << (3 * (plan.len() - i - 1));
                sum = sum.times(&basis(b, at / size, &Big::draw(&mut streams[i + 1])));
                at %= size;
            }
            let trace = (0..5).fold(Big::ZERO, |s, t| s.plus(&u[t].scale(gf::trace(gf::mul(2, 1 << t)))));
            assert_eq!(trace == sum, off == rule::MASK_X);
        }
    }
}
