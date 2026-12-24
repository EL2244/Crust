//! Key generation: honest runs, and each lie beside a twin without the rule that stops it.
mod common;

use common::World;
use common::clear::{Clear, check, open};
use common::keys::{Lie, Record, generate_on, generate_with, set_up, set_up_on_kem};
use harness::meter::Meter;
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Long, Origin, Terms};
use seed_engine::prime::{self, P};
use seed_engine::program::{Place, Plan};
use seed_engine::rule::{KEPT_ROWS, OPEN_ROWS, ROUND_VIEW};
use seed_engine::{hash, wire};
use serac::Abort::{self, Malformed, Order, Test};
use serac::key::{CAPS, GROUP_BYTES, Share, spread};
use serac::keygen::{Host, Keygen, Layout};
use serac::profile::Profile;
use serac::rule::KEY_TEST;

const SEEDS: Seeds = Seeds::Fixed("keygen");
/// The first kind on one slot and the second on slots, with one cheater and with two, each with the run from which a
/// key that fails is sought.
const CELLS: [(usize, usize, u64); 4] = [(2, 3, 572), (3, 4, 80), (3, 5, 140), (5, 7, 10)];
/// The cells on slots.
const SLOTS: [(usize, usize); 2] = [(3, 4), (5, 7)];
/// A run whose key passes in all cells.
const GOOD: u64 = 0;

type Ends = Result<Vec<Result<Share, Abort>>, Abort>;
type At = fn(&Plan, &Layout) -> Place;

/// The count of cheaters among n holders in these tests.
fn degree(n: usize) -> usize {
    if n < 5 { 1 } else { 2 }
}

fn row(t: usize, n: usize) -> (Profile, Vec<Keys>) {
    let p = Profile::row(t, n, degree(n), 2).unwrap();
    (p, set_up(&p, Long::Aes, SEEDS))
}

/// The key that the first f + 1 holders store.
fn clear(ends: Ends) -> Clear {
    let shares = stored(ends);
    open(&shares, (2 << degree(shares.len())) - 1)
}

fn play((t, n): (usize, usize), run: u64, without: u64, lie: Lie) -> Ends {
    let (p, keys) = row(t, n);
    generate_with(&mut Meter::new(n), &vec![p; n], &keys, SEEDS, run, without, lie)
}

/// A run in which the reply at one place changes for the holders from number first on.
fn lie(
    cell: (usize, usize),
    run: u64,
    without: u64,
    at: At,
    first: usize,
    change: &dyn Fn(&mut [u8]),
) -> Ends {
    play(cell, run, without, &mut |host, round, replies| {
        let (plan, layout) = (host.layout().0.plan(), host.layout().1);
        for v in (first..cell.1).filter(|_| round == plan.round(at(plan, layout)) + 1) {
            change(&mut replies[v][plan.reply_at(at(plan, layout), v)]);
        }
    })
}

fn refused(ends: &Ends) -> bool {
    ends.as_ref().map_or(true, |all| all.iter().all(|e| e.is_err()))
}

fn stored(ends: Ends) -> Vec<Share> {
    ends.unwrap().into_iter().collect::<Result<_, _>>().unwrap()
}

/// The key that the lie leaves without these rows. With them it is refused, also with no key test.
fn twin(cell: (usize, usize), run: u64, rows: u64, at: At, change: &dyn Fn(&mut [u8])) -> Clear {
    assert!([0, KEY_TEST].iter().all(|&without| refused(&lie(cell, run, without, at, 0, change))));
    clear(lie(cell, run, rows, at, 0, change))
}

/// Changes the residues modulo P of a packed vector.
fn primes(change: impl Fn(usize, u64) -> u64) -> impl Fn(&mut [u8]) {
    move |b| {
        let (values, mut out) = (prime::take(b, 8 * b.len() / 49).unwrap(), Vec::new());
        wire::put_wide(
            &mut out,
            &values.iter().enumerate().map(|(i, &x)| change(i, x)).collect::<Vec<_>>(),
            49,
        );
        b.copy_from_slice(&out);
    }
}

fn lane(at: usize, change: impl Fn(u64) -> u64) -> impl Fn(&mut [u8]) {
    primes(move |i, x| if i == at { change(x) } else { x })
}

/// Changes the first residue modulo q.
fn first(change: impl Fn(u32) -> u32) -> impl Fn(&mut [u8]) {
    move |b| {
        let x = change(u32::from_le_bytes([b[0], b[1], b[2] & 127, 0])).to_le_bytes();
        (b[0], b[1], b[2]) = (x[0], x[1], x[2] | b[2] & 128);
    }
}

const SQUARES: At = |p, l| p.place_of(l.trits_p[0].1);
const CUBES: At = |p, l| p.place_of_public(l.trits_p[0].2);
const SECOND_SQUARES: At = |p, l| p.place_of(l.trits_q[0].1);
const SECOND_CUBES: At = |p, l| p.place_of_public(l.trits_q[0].2);
const BITS: At = |p, l| p.place_of_public(l.bits.1);
const MOVE: At = |p, l| p.place_of_public(l.moves[0].1);
const GAMMA: At = |p, l| p.place_of(l.gamma);
const SPREAD: At = |p, l| p.place_of(l.squares.1);
const FIRST_LEVEL: At = |p, l| p.place_of(l.trees[0].levels[0].1);
const UNDER: At = |p, l| p.place_of_public(l.under.1);
const SUMS: At = |p, l| p.place_of_public(l.sums.1);
const ROOTS: At = |p, l| p.place_of(l.trees[1].levels[5].1);
const PASSES: At = |p, l| p.place_of_public(l.passes);
const RHO: At = |p, l| p.place_of_public(l.rho);
const SIGMA: At = |p, l| p.place_of(l.sigmas[1]);
const T: At = |p, l| p.place_of_public(l.t[0].1);

#[test]
fn a_generated_key_has_all_forms_and_signs() {
    let rows =
        [(2, 3, 1), (3, 3, 1), (3, 4, 1), (3, 5, 2), (5, 5, 2), (5, 7, 2), (5, 9, 4), (7, 10, 3), (9, 13, 4)];
    let (mut pairs, mut runs) = ([[0.0; 81]; 2], 0);
    for (t, n, f) in rows {
        let (p, mut m) = (Profile::row(t, n, f, 2).unwrap(), Meter::new(n));
        let (keys, record) = if n == 7 {
            set_up_on_kem(&mut m, &p, Long::Keccak, SEEDS).unwrap()
        } else {
            (set_up(&p, Long::Aes, SEEDS), Record::dealt(n))
        };
        let mut passes = |run| {
            runs += 1;
            let ends = generate_on(&mut m, &vec![p; n], (&keys, &record), SEEDS, run, 0, &mut |_, _, _| {});
            let all = ends.and_then(|all| all.into_iter().collect::<Result<Vec<_>, _>>());
            all.inspect_err(|e| assert_eq!(*e, Abort::Test)).ok()
        };
        let shares = (0..4).find_map(&mut passes).unwrap();
        let s = check(&shares).s;
        for (part, seen) in [&s[..1280], &s[1280..]].into_iter().zip(&mut pairs) {
            part.chunks(2).for_each(|x| seen[(9 * x[0] + x[1] + 40) as usize] += 1.0);
        }
        if n < 8 {
            World::of(shares, keys, SEEDS).sign(&mut m, b"", b"m", [4, 4, 8]).unwrap();
        }
    }
    // Neighbours are uniform pairs: the statistic has the mean 80 and the deviation 13.
    for seen in pairs {
        let mean = seen.iter().sum::<f64>() / 81.0;
        assert!(seen.iter().map(|x| (x - mean).powi(2) / mean).sum::<f64>() < 140.0);
    }
    assert!(runs <= 10);
}

/// The longest run of places that stands twice among the low and the high trits, joined.
fn longest(part: &[i32]) -> usize {
    let low = part.iter().map(|x| (x + 4) % 3 - 1);
    let all: Vec<_> = low.clone().chain(part.iter().zip(low).map(|(x, l)| (x - l) / 3)).collect();
    let run = |d: usize| {
        let lengths = all[d..].iter().zip(&all).scan(0, |n, (a, b)| {
            *n = if a == b { *n + 1 } else { 0 };
            Some(*n)
        });
        lengths.max().unwrap()
    };
    (1..all.len()).map(run).max().unwrap()
}

/// The largest share of places at which the low trits meet the high ones, over all shifts but the 64 largest.
fn overlap(part: &[i32]) -> f64 {
    let low: Vec<_> = part.iter().map(|x| (x + 4) % 3 - 1).collect();
    let high: Vec<_> = part.iter().zip(&low).map(|(x, l)| (x - l) / 3).collect();
    let share =
        |a: &[i32], b: &[i32]| a.iter().zip(b).filter(|(x, y)| x == y).count() as f64 / a.len() as f64;
    let both = |d: usize| share(&low[d..], &high).max(share(&high[d..], &low));
    (0..part.len() - 64).map(both).fold(0.0, f64::max)
}

#[test]
fn no_trit_serves_twice() {
    let s = open(&stored(play((3, 4), GOOD, 0, &mut |_, _, _| {})), 3).s;
    assert!(longest(&s) < 24);
    // The twin takes 64 high trits from the last low ones.
    let low = |i: usize| (s[i] + 4) % 3 - 1;
    let short = |i: usize| if i < 64 { low(i) + 3 * low(s.len() - 64 + i) } else { s[i] };
    assert!(longest(&(0..s.len()).map(short).collect::<Vec<_>>()) >= 64);
    for part in [&s[..1280], &s[1280..]] {
        assert!(overlap(part) < 2.0 / 3.0);
        // The twin takes its high trits from the low ones of this key.
        for shift in [2, 256, part.len() - 256] {
            let low = |i: usize| (part[i % part.len()] + 4) % 3 - 1;
            let twice: Vec<_> = (0..part.len()).map(|i| low(i) + 3 * low(i + shift)).collect();
            assert_eq!(overlap(&twice), 1.0);
        }
    }
}

/// With the seed of one set changed at all its holders, the same request gives other secrets.
#[test]
fn each_secret_has_a_piece_from_each_set() {
    let secrets = |set: Option<usize>| {
        let (p, mut keys, mut d) = (row(3, 4).0, row(3, 4).1, Vec::new());
        for (j, u) in (0..4).filter_map(|j| Some((j, set.filter(|&u| u != j)?))) {
            let mut b = keys[j].encode();
            b[228 + 32 * (u - (j < u) as usize)] ^= 1;
            keys[j] = Keys::forged(&b);
        }
        let mut look =
            |host: &Host, _, _: &mut _| d = host.layout().0.public_wide(host.layout().1.sums.1).to_vec();
        let shares =
            stored(generate_with(&mut Meter::new(4), &[p; 4], &keys, SEEDS, GOOD, KEY_TEST, &mut look));
        let key = open(&shares, 3);
        let masks = [prime::sub(d[0], key.gamma[0]), prime::sub(d[1], spread(&key.correlation()) as u64)];
        (key.s, masks.map(|r| r % (1 << 40)), shares[0].group().pk()[..32].to_vec())
    };
    let (s, masks, rho) = secrets(None);
    for set in 0..4 {
        let other = secrets(Some(set));
        let same = |from, to| (from..to).filter(|&i| s[i] == other.0[i]).count() * 5 > to - from;
        assert!(!same(0, 1280) && !same(1280, 2816) && rho != other.2);
        assert!((0..2).all(|i| (masks[i] ^ other.1[i]).count_ones() > 7));
    }
}

/// A packed place would take bytes from no sender of its own.
#[test]
fn panels_have_their_sizes_in_all_rows() {
    let alone = [(2, 3, 1), (3, 3, 1), (3, 5, 2), (5, 5, 2), (5, 9, 4)].map(|row| (row, 22));
    let slots = [(3, 4, 1), (5, 7, 2), (7, 10, 3), (9, 13, 4), (17, 25, 8)].map(|row| (row, 16));
    for ((t, n, f), rounds) in alone.into_iter().chain(slots) {
        let p = Profile::row(t, n, f, 2).unwrap();
        let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.cores.slots };
        let (l, plan) = Layout::new(&p, &terms).unwrap();
        let senders = |at: At| (0..n).filter(|&j| !plan.sent_at(at(&plan, &l), j).is_empty()).count();
        assert_eq!(
            [SECOND_CUBES, GAMMA, PASSES, MOVE, RHO, T].map(senders),
            [2, 2, 2, 1, 1, 1].map(|d| d * f + 1)
        );
        assert_eq!(plan.rounds(), rounds);
    }
}

#[test]
fn false_squares_and_cubes_give_a_long_key_without_their_rows() {
    for (t, n, _) in CELLS {
        let passes = |rows, at, change: &dyn Fn(&mut [u8])| !refused(&lie((t, n), GOOD, rows, at, 0, change));
        let d =
            (1..40).find(|&d| passes(KEPT_ROWS | KEY_TEST, SQUARES, &lane(0, |x| prime::add(x, d)))).unwrap();
        assert!(!twin((t, n), GOOD, KEPT_ROWS | KEY_TEST, SQUARES, &lane(0, |x| prime::add(x, d))).short());
        assert!(!twin((t, n), GOOD, OPEN_ROWS | KEY_TEST, CUBES, &lane(0, |x| prime::mul(x, 8))).short());
        let d =
            (1..40).find(|&d| passes(KEPT_ROWS, SECOND_SQUARES, &first(|x| mldsa::ring::add(x, d)))).unwrap();
        assert!(!twin((t, n), GOOD, KEPT_ROWS, SECOND_SQUARES, &first(|x| mldsa::ring::add(x, d))).short());
        assert!(!twin((t, n), GOOD, OPEN_ROWS, SECOND_CUBES, &first(|x| mldsa::ring::mul(x, 8))).short());
    }
}

#[test]
fn replies_with_no_root_fail_the_public_test_and_zeros_use_up_the_spares() {
    for (cell, at) in SLOTS.into_iter().flat_map(|cell| [(cell, CUBES), (cell, BITS)]) {
        let run = |change: &dyn Fn(&mut [u8])| lie(cell, GOOD, OPEN_ROWS, at, 0, change);
        let rootless = lie(cell, GOOD, OPEN_ROWS | KEY_TEST, at, 0, &lane(3, |x| prime::mul(x, 7)));
        assert_eq!(rootless.err(), Some(Test));
        assert_eq!(run(&primes(|i, x| x * (i > 8) as u64)).err(), Some(Test));
        check(&stored(run(&primes(|i, x| x * (i > 7) as u64))));
        assert!(refused(&lie(cell, GOOD, 0, at, 0, &lane(0, |_| 0))));
    }
}

#[test]
fn a_false_move_or_gamma_parts_the_forms_of_the_key() {
    for (t, n, _) in CELLS {
        let moved = twin((t, n), GOOD, OPEN_ROWS, MOVE, &lane(7, |x| x + 100));
        assert!(moved.s[7] > 90 && moved.one_key() && !moved.true_gamma());
        let bent = twin((t, n), GOOD, KEPT_ROWS, GAMMA, &lane(5, |x| prime::add(x, 1)));
        assert!(bent.short() && bent.one_key() && !bent.true_gamma());
    }
}

#[test]
fn a_key_that_fails_the_test_shows_no_rho_and_is_stored_only_without_a_rule() {
    for (t, n, from) in CELLS {
        let key = |run| clear(play((t, n), run, KEY_TEST, &mut |_, _, _| {}));
        let fails =
            |k: Clear| k.true_gamma() && k.gamma[0] <= CAPS[0] as u64 && spread(&k.correlation()) > CAPS[1];
        let (bad, mut shown) = ((from..).find(|&run| fails(key(run))).unwrap(), false);
        let ends = play((t, n), bad, 0, &mut |host, _, _| {
            shown |= !host.layout().0.public_bits(host.layout().1.rho).is_empty()
        });
        assert!(ends.err() == Some(Test) && !shown);
        let less = |x| prime::sub(x, 5_000_000);
        let told = |rows, at, change: &dyn Fn(&mut [u8])| {
            assert!(refused(&lie((t, n), bad, 0, at, 0, change)));
            assert!(!clear(lie((t, n), bad, rows, at, 0, change)).meets_test());
        };
        told(OPEN_ROWS, PASSES, &lane(0, |_| 1));
        told(OPEN_ROWS, SUMS, &lane(1, less));
        told(KEPT_ROWS, SPREAD, &lane(0, less));
        told(KEPT_ROWS, ROOTS, &lane(2, |x| prime::add(x, 1)));
    }
}

/// The test is exact at both bounds: a shift of Gamma_0 or Y_2 up to its bound passes, and one more fails.
#[test]
fn the_masked_test_is_the_key_test() {
    for cell in SLOTS {
        let key = check(&stored(play(cell, GOOD, 0, &mut |_, _, _| {}))).correlation();
        for (at, cap, y) in [(GAMMA, CAPS[0], key[0]), (SPREAD, CAPS[1], spread(&key))] {
            let by = |d: i64| lane(0, move |x| prime::add(x, d.rem_euclid(P as i64) as u64));
            let ends =
                [cap - y, cap - y + 1, -y, -y - 1].map(|d| lie(cell, GOOD, KEPT_ROWS, at, 0, &by(d)).err());
            assert_eq!(ends, [None, Some(Test), None, Some(Test)]);
        }
    }
}

#[test]
fn masks_take_true_bits_and_two_candidates_under_their_bound() {
    for (t, n, _) in CELLS {
        let (mut under, cell) = (Vec::new(), (t, n));
        stored(play(cell, GOOD, 0, &mut |host, _, _| {
            under = host.layout().0.public_wide(host.layout().1.under.1).to_vec()
        }));
        let ones: Vec<_> = (0..12).filter(|&i| under[i] == 1).collect();
        assert!(under.iter().all(|&x| x < 2) && ones.len() > 2 && ones.len() < 12);
        let only =
            |keep: &[usize]| lie(cell, GOOD, OPEN_ROWS, UNDER, 0, &primes(|i, _| keep.contains(&i) as u64));
        assert!(only(&ones[1..2]).err() == Some(Test) && !refused(&only(&ones[1..3])));
        // These lies change the masks alone, and the twins show only that the rows refuse them.
        twin(cell, GOOD, OPEN_ROWS, UNDER, &lane(ones[0], |_| 0));
        twin(cell, GOOD, OPEN_ROWS | KEY_TEST, UNDER, &primes(|_, _| 1));
        twin(cell, GOOD, OPEN_ROWS | KEY_TEST, BITS, &lane(150, |x| prime::mul(x, 4)));
        twin(cell, GOOD, KEPT_ROWS | KEY_TEST, FIRST_LEVEL, &lane(95, |x| prime::add(x, 1)));
    }
}

/// Each digit of both masks of the test, and of their sum modulo 2, takes both values, and r has the size of its pieces.
#[test]
fn masks_cover_their_ranges() {
    let (mut ones, mut zeros, mut mean) = ([0u64; 3], [0u64; 3], 0);
    // One run in 10,000 finds fewer than two candidates, and so does run 6.
    for run in (0..41).filter(|run| *run != 6) {
        let (mut d, mut e) = (Vec::new(), Vec::new());
        let ends = play((3, 4), run, KEY_TEST, &mut |host, _, _| {
            let (relay, l) = host.layout();
            (d, e) = (relay.public_wide(l.sums.1).to_vec(), relay.public_wide(l.moves[0].1).to_vec());
        });
        let g = open(&stored(ends), 3).correlation();
        let r = [prime::sub(d[0], g[0] as u64), prime::sub(d[1], spread(&g) as u64)];
        for (i, x) in [r[0], r[1], r[0] ^ r[1]].into_iter().enumerate() {
            (ones[i], zeros[i]) = (ones[i] | x, zeros[i] | !x);
        }
        assert!(r.iter().all(|x| x >> 40 < 329) && e.iter().all(|x| x >> 28 == 0));
        mean += e.iter().sum::<u64>() / (40 * e.len() as u64);
    }
    assert!((0..3).all(|i| ones[i] & zeros[i] == (1 << 49) - 1) && mean.abs_diff(1 << 27) < 1 << 21);
}

#[test]
fn the_coordinator_cannot_name_rho_t_or_sigma() {
    for (t, n, _) in CELLS {
        let named = |at, byte: u8| {
            assert!(refused(&lie((t, n), GOOD, 0, at, 0, &|b| b.fill(byte))));
            stored(lie((t, n), GOOD, OPEN_ROWS, at, 0, &|b| b.fill(byte))).remove(0).group().clone()
        };
        assert!(named(RHO, 9).pk()[..32] == [9; 32]);
        assert!(named(T, 0).t().as_flattened()[..1536 / n].iter().all(|&x| x == 0));
    }
    for cell in [(2, 3), (3, 5)] {
        assert!(!twin(cell, GOOD, KEPT_ROWS, SIGMA, &first(|x| mldsa::ring::add(x, 1))).true_sigmas());
    }
}

#[test]
fn split_replies_are_refused_by_all() {
    for (t, n, _) in CELLS {
        // With no row for t, only the view can refuse a false t.
        let (zero, from) = (|first| lie((t, n), GOOD, OPEN_ROWS, T, first, &|b| b.fill(0)), degree(n) + 1);
        assert!(!refused(&zero(0)) && refused(&zero(1)) && refused(&zero(from)));
        // With no rows a lie passes if all get it. A split lie is refused, and with no view in the pads of the rounds it
        // reaches Verdict, where all holders refuse it.
        let off = KEPT_ROWS | OPEN_ROWS | KEY_TEST;
        let split = |at, change: &dyn Fn(&mut [u8])| {
            assert!(
                !refused(&lie((t, n), GOOD, off, at, 0, change))
                    && refused(&lie((t, n), GOOD, off, at, from, change))
            );
            let ends = lie((t, n), GOOD, off | ROUND_VIEW, at, from, change).unwrap();
            assert!(ends.iter().all(|e| e.is_err()));
        };
        [MOVE, GAMMA, SPREAD, SUMS, ROOTS, PASSES, RHO].into_iter().for_each(|at| split(at, &|b| b[0] ^= 1));
        split(CUBES, &lane(0, |x| prime::mul(x, 8)));
        split(BITS, &lane(150, |x| prime::mul(x, 4)));
        split(UNDER, &primes(|_, _| 1));
    }
}

#[test]
fn one_lie_to_all_holders_is_refused_at_f_2() {
    for (t, n) in [(3, 5), (5, 7)] {
        let p = Profile::row(t, n, 2, 2).unwrap();
        let keys = set_up(&p, Long::Aes, SEEDS);
        for (at, without) in
            [CUBES, MOVE, GAMMA, PASSES, T].into_iter().flat_map(|at| [(at, 0), (at, KEPT_ROWS | OPEN_ROWS)])
        {
            let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
                let (plan, place) = (host.layout().0.plan(), at(host.layout().0.plan(), host.layout().1));
                for v in (0..n).filter(|_| round == plan.round(place) + 1) {
                    replies[v][plan.reply_at(place, v)].iter_mut().take(6).for_each(|b| *b = 0);
                    replies[v][plan.reply_at(place, v).start + 6] &= 0xfe;
                }
            };
            let ends =
                generate_with(&mut Meter::new(n), &vec![p; n], &keys, SEEDS, 0, without | KEY_TEST, &mut lie);
            assert_eq!(refused(&ends), without == 0);
        }
    }
}

#[test]
fn another_profile_set_up_salt_or_store_is_refused() {
    SLOTS.into_iter().for_each(|(t, n)| others_are_refused(t, n));
}

fn others_are_refused(t: usize, n: usize) {
    let (p, keys) = row(t, n);
    let run = |profiles: &[Profile], keys: &[Keys], run, lie: Lie| {
        generate_with(&mut Meter::new(n), profiles, keys, SEEDS, run, KEY_TEST, lie)
    };
    let (mut request, all) = (Vec::new(), vec![p; n]);
    let one = stored(run(&all, &keys, 0, &mut |_, round, r| {
        request.extend(r.iter().filter(|_| round == 0).cloned())
    }));
    let two = stored(run(&all, &keys, 1, &mut |_, _, _| {}));
    assert!(one[0].group().pk() != two[0].group().pk() && one[0].group().kid != two[0].group().kid);
    assert!(one[2].fits(&keys[2]) && !one[2].fits(&keys[1]));
    let (b, fresh) = (one[2].encode(), SEEDS.get::<96>("keygen", 2, 0));
    let parts = [&fresh[64..], &one[2].group().kid, &[2], &b[GROUP_BYTES + 33..b.len() - 129]];
    assert!(b[GROUP_BYTES + 1..][..32] == hash::digest("serac/own", &parts)[..32]);
    let at_start = |change: &dyn Fn(&mut Vec<Vec<u8>>)| {
        run(&all, &keys, 1, &mut |_, round, r| (0..(round == 0) as u8).for_each(|_| change(r))).err()
    };
    assert_eq!(at_start(&|r| r.clone_from(&request)), Some(Order));
    assert_eq!(at_start(&|r| r[1] = [&r[1][..136], &[1, 0, 0, 0, 0], &r[1][140..]].concat()), Some(Order));
    let other = Profile::row(t, n, degree(n), 3).unwrap();
    assert_eq!(run(&[&all[1..], &[other]].concat(), &keys, 0, &mut |_, _, _| {}).err(), Some(Order));
    let mut mixed = row(t, n).1;
    mixed[2] = set_up(&p, Long::Aes, Seeds::Fixed("other")).remove(2);
    assert_eq!(run(&all, &mixed, 0, &mut |_, _, _| {}).err(), Some(Order));
    let record = Record::dealt(n);
    for bad in [row(t, t).0, Profile { scale: 320, ..p }] {
        assert!(
            Keygen::new(&bad, record.with(&keys[0]), &[0; 64], &[0; 32]).is_err()
                && Host::new(&bad, &keys[0].terms, &[0; 64]).is_err()
        );
    }
    let from =
        |dealer: Option<&[u8]>| Keygen::new(&p, (&keys[0], dealer, &record.kems), &[1; 64], &[0; 32]).err();
    assert_eq!([from(Some(&[5; 32])), from(None), from(Some(&[6; 32]))], [None, Some(Order), Some(Order)]);
    assert_eq!(one[2].report(&keys[2]).unwrap().shares, Origin::Run);
    // The same name, number and terms over another seed.
    let mut forged = keys[0].encode();
    forged[132 + 32 * (n - 1)] ^= 1;
    let (forged, fresh) = (Keys::forged(&forged), SEEDS.get::<96>("keygen", 0, 0));
    let party = || Keygen::new(&p, record.with(&keys[0]), fresh.first_chunk().unwrap(), &[0; 32]).unwrap().0;
    assert_eq!(party().step(&forged, &request[0]).err(), Some(Order));
    for (store, end) in [(&keys[0], Malformed), (&forged, Order)] {
        assert_eq!(party().step(&keys[0], &request[0]).unwrap().0.step(store, &[]).err(), Some(end));
    }
}

#[test]
fn a_holder_passes_alone_on_its_own_verdict_and_never_early() {
    for cell in SLOTS {
        let mut seen = None;
        let ends = play(cell, GOOD, 0, &mut |host, _, replies| {
            seen = host.group();
            replies[1][0] ^= seen.is_some() as u8;
        });
        let ends = ends.unwrap();
        assert!(ends.iter().zip(0..).all(|(e, j)| e.as_ref().err() == (j == 1).then_some(&Test)));
        assert!(ends[0].as_ref().unwrap().group().encode() == seen.unwrap().encode());
    }
    let (p, keys) = row(3, 4);
    let party = || Keygen::new(&p, Record::dealt(4).with(&keys[0]), &[0; 64], &[0; 32]).unwrap().0;
    assert_eq!(
        [party().finish(&[0; 101]).err(), party().step(&keys[0], &[]).err()],
        [Some(Order), Some(Malformed)]
    );
    let salts = |sizes: &[usize]| {
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        host.round(&sizes.iter().map(|&n| vec![0; n]).collect::<Vec<_>>()).err()
    };
    assert_eq!(
        [salts(&[64; 4]), salts(&[64; 3]), salts(&[64, 64, 64, 63])],
        [None, Some(Order), Some(Malformed)]
    );
}
