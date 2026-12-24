//! Rime on a ramp above f: fewer than T stores take the key from the public record, with no session.
//!
//! A store is a party's lasting seed with its parcel. The stores add up the pieces that they hold. The record shows the
//! sum of all pieces modulo 2^10, so it shows the sum of the missing pieces modulo 2^10, and where these are few and narrow
//! this fixes the second part of the key at most places. Then t = A s1 + s2 gives s1 by elimination, on the 1,280 of 1,536
//! places at which the guess is surest. No lattice reduction and no search runs, so a failure shows that this attack
//! fails, and no more. A dealer makes the keys. Its record has the fields of a generated key, and no key check runs. At 17
//! of 25 with all holder sets steps 2 to 6 of Deal run here on four threads, and a test holds them to the crate's call on
//! a small row. There one draw of a piece serves the dealer's sum and that of the stores, whose opened seeds must fit it.
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::algebra;
use mldsa::{Poly, ring};
use params::{K, L};
use piece::Long;

#[track_caller]
fn compare(name: &str, outcomes: &[String]) {
    attacks_earned::compare(name, outcomes, include_str!("../results/ramp-above.txt"));
}

const THREADS: usize = 4;

/// A dealt key with the stores of all parties.
struct Dealt {
    g: Group,
    record: Vec<u8>,
    seeds: Vec<[u8; 64]>,
    parcels: Vec<Vec<u8>>,
}

fn on_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    let thread = std::thread::Builder::new().stack_size(16 << 20);
    std::thread::scope(|s| thread.spawn_scoped(s, work).unwrap().join().unwrap())
}

fn dealt(t: u16, n: u16, family: usize, number: u64) -> Dealt {
    let row = Row::find(t, n, family).unwrap();
    let seeds: Vec<[u8; 64]> =
        (0..row.parties()).map(|i| attacks_earned::source("above", i, number)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let bytes = attacks_earned::source("dealer", 0, number);
    let (record, parcels) = on_large_stack(|| deal(&row, &keys, &bytes)).unwrap();
    Dealt { g: Group::read(&record).unwrap(), record, seeds, parcels }
}

/// The same key, with the sum of step 3 of Deal spread over threads, and the part of this sum that some stores hold.
fn dealt_on_threads(t: u16, n: u16, number: u64, stores: Parties) -> (Dealt, Long) {
    let row = Row::find(t, n, 0).unwrap();
    let seeds: Vec<[u8; 64]> =
        (0..row.parties()).map(|i| attacks_earned::source("above", i, number)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let origin = dealer::origin(&keys);
    let dk = hash::deal_key(&attacks_earned::source("dealer", 0, number), &row.digest(), &origin);
    let draw = |purpose: u8, x: usize| -> [u8; 32] {
        hash::deal(&dk.0, purpose, x as u64, 32).0[..].try_into().unwrap()
    };
    let (holders, rho) = (family::holders(&row), draw(0, 0));
    let salt: Digest = hash::deal(&dk.0, 4, 0, 64).0[..].try_into().unwrap();
    let all: Vec<_> = (0..holders.len()).map(|m| Some(draw(1, m))).collect();
    let part =
        |held: bool| holders.iter().zip(&all).map(move |(u, a)| a.filter(|_| (u & stores != 0) == held));
    let held = sum(&row, &salt, &part(true).collect::<Vec<_>>());
    let mut total = sum(&row, &salt, &part(false).collect::<Vec<_>>());
    total.as_flattened_mut().iter_mut().zip(held.as_flattened()).for_each(|(a, b)| *a += b);
    let phi: Vec<Poly> = total.iter().map(|p| p.map(|x| (x & 1023) as u32)).collect();
    let key: Vec<Poly> = total.iter().map(|p| p.map(|x| ring::reduce_signed(x >> 10))).collect();
    let image = piece::image(&labels::matrix(&rho).0, &key);
    let record = |digests: &[u8]| group::record(&row, &rho, &image.0, &phi, &salt, &origin, digests);
    let head = hash::head(&record(&[]));
    let parcel = |i: Party| {
        let mut held: Vec<u8> =
            sets::holding(&holders, sets::one(i)).iter().flat_map(|&m| all[m].unwrap()).collect();
        held.extend(hash::seeds_tag(&head, i, &held));
        let (ct, shared) = ext::encaps(&keys[usize::from(i) - 1][keygen::IDENTITY..], &draw(3, i.into()));
        let pad = hash::parcel_pad(&shared.0, held.len());
        wipe::xor(&mut held, &pad.0);
        ([ct, held].concat(), shared)
    };
    let (mut parcels, shared): (Vec<_>, Vec<_>) = (1..=n).map(parcel).unzip();
    let record = record(&parcels.iter().flat_map(|p| hash::parcel_digest(p)).collect::<Vec<u8>>());
    for (j, parcel) in parcels.iter_mut().enumerate() {
        parcel.extend(labels::record_tag(&shared[j].0, j as Party + 1, &hash::group(&record)));
    }
    let d = Dealt { g: Group::read(&record).unwrap(), record, seeds, parcels };
    assert!(opened(&d, stores).into_iter().eq(part(true)));
    (d, held)
}

/// The seeds of pieces that these stores hold, by place.
fn opened(d: &Dealt, stores: Parties) -> Vec<Option<[u8; 32]>> {
    let mut out = vec![None; d.g.holders.len()];
    for i in sets::members(stores) {
        let at = usize::from(i) - 1;
        let held = party::opened(&d.g, &d.seeds[at], i, &d.parcels[at]).unwrap();
        for (a, place) in sets::holding(&d.g.holders, sets::one(i)).into_iter().enumerate() {
            out[place] = Some(held.0[32 * a..32 * a + 32].try_into().unwrap());
        }
    }
    out
}

/// Draws the pieces at these places on some threads, and folds each into a value of its thread.
fn each_piece<T: Send>(
    row: &Row,
    salt: &Digest,
    seeds: &[Option<[u8; 32]>],
    start: impl Fn() -> T + Sync,
    fold: impl Fn(&mut T, &piece::Vector) + Sync,
) -> Vec<T> {
    let shape = piece::piece_shape(row);
    let part = |w: usize| {
        let mut sum = start();
        for m in (w..seeds.len()).step_by(THREADS) {
            if let Some(seed) = &seeds[m] {
                let (x, good) = piece::piece(&shape, seed, salt, m);
                assert!(good);
                fold(&mut sum, &x.0);
            }
        }
        sum
    };
    let part = &part;
    std::thread::scope(|s| {
        let all: Vec<_> = (0..THREADS).map(|w| s.spawn(move || part(w))).collect();
        all.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

fn sum(row: &Row, salt: &Digest, seeds: &[Option<[u8; 32]>]) -> Long {
    let parts = each_piece(row, salt, seeds, || vec![[0i64; 256]; L + K], |x, p| piece::add_small(x, p));
    (0..L + K).map(|l| std::array::from_fn(|j| parts.iter().map(|x| x[l][j]).sum())).collect()
}

fn centred(x: i64) -> i64 {
    (x + 512).rem_euclid(1024) - 512
}

/// The 1,280 places of the second part at which the sum of the missing pieces lies nearest to 0 modulo 2^10.
fn surest(near: &[i64]) -> Vec<usize> {
    let mut at: Vec<usize> = (0..256 * K).collect();
    at.sort_by_key(|&p| near[p].abs());
    at.truncate(256 * L);
    at
}

/// The attack, which reads the record and the sum of the held pieces.
fn attack(record: &[u8], held: &Long) -> Option<Vec<Poly>> {
    let g = Group::read(record).unwrap();
    let from = 5 + 64 + group::KEY + group::LOW;
    let phi = pack::take(&record[from..from + g.row.fraction_len()], 10, L + K);
    let (phi, held) = (phi[L..].as_flattened(), held[L..].as_flattened());
    let near: Vec<i64> = (0..256 * K).map(|p| centred(i64::from(phi[p]) - held[p])).collect();
    let (_, t1, t0) = parts::key(&g);
    let mut a = g.key.a.rows;
    a.as_flattened_mut().iter_mut().for_each(ring::intt);
    let equation = |p: usize| {
        let (r, j) = (p / 256, p % 256);
        let s2 = (held[p] + near[p] - i64::from(phi[p])) >> 10;
        let factor = |x: usize| {
            let (a, i) = (&a[r][x / 256], x % 256);
            if i <= j { a[j - i] } else { ring::sub(0, a[256 + j - i]) }
        };
        let right = ring::reduce_signed(8192 * t1[r][j] + t0[r][j] - s2);
        (0..256 * L).map(factor).chain([right]).collect()
    };
    let s1 = algebra::solve(surest(&near).into_iter().map(equation).collect())?;
    Some(s1.chunks(256).map(|p| p.try_into().unwrap()).collect())
}

/// The judge's count of false guesses among the surest places, for a true sum of missing pieces.
fn false_guesses(missing: &[i64]) -> usize {
    let near: Vec<i64> = missing.iter().map(|&x| centred(x)).collect();
    surest(&near).into_iter().filter(|&p| near[p] != missing[p]).count()
}

/// Plays the attack with these stores, whose pieces add up to held. For stores that lack no piece the sum alone must forge too.
/// The judge, who has all seeds, counts the false guesses.
fn play_on(d: &Dealt, all: &[Option<[u8; 32]>], stores: Parties, held: &Long) -> String {
    let (k, lack) = (sets::size(stores), d.g.holders.iter().filter(|&u| u & stores == 0).count());
    let whole = || held[..L].iter().map(|p| p.map(|x| ring::reduce_signed(x >> 10))).collect();
    let forges = |s1: Vec<Poly>| judge::forges(d.g.public_key(), &s1);
    let forged = attack(&d.record, held).is_some_and(forges) && (lack > 0 || forges(whole()));
    let lacked: Vec<_> = d.g.holders.iter().zip(all).map(|(u, a)| a.filter(|_| u & stores == 0)).collect();
    let wrong = false_guesses(sum(&d.g.row, &d.g.salt, &lacked)[L..].as_flattened());
    format!("{k} stores, missing pieces {lack}, false guesses {wrong}, forgery {forged}")
}

fn play(d: &Dealt, all: &[Option<[u8; 32]>], stores: Parties) -> String {
    play_on(d, all, stores, &sum(&d.g.row, &d.g.salt, &opened(d, stores)))
}

fn first(k: usize) -> Parties {
    (1 << k) - 1
}

/// The number of pieces on which a set of stores that lacks this piece alone makes a false guess.
fn failing(d: &Dealt, all: &[Option<[u8; 32]>]) -> usize {
    let second = |p: &piece::Vector| p[L..].as_flattened().iter().map(|&x| i64::from(x)).collect::<Vec<_>>();
    let count = |n: &mut usize, p: &piece::Vector| *n += usize::from(false_guesses(&second(p)) > 0);
    each_piece(&d.g.row, &d.g.salt, all, || 0, count).iter().sum()
}

#[test]
fn twelve_stores_open_the_key_at_13_of_19() {
    let d = dealt(13, 19, 0, 1);
    let all = opened(&d, first(19));
    // Each set of twelve lacks the one piece of the other seven.
    let each = format!("of all {} sets of 12 stores, {} make a false guess", all.len(), failing(&d, &all));
    compare("13 of 19", &[play(&d, &all, first(12) << 7), play(&d, &all, first(11) << 7), each]);
}

#[test]
fn the_deal_on_threads_is_the_crate_s() {
    let (a, (b, held)) = (dealt(7, 10, 0, 1), dealt_on_threads(7, 10, 1, 31));
    assert!(a.record == b.record && a.parcels == b.parcels);
    assert!(held == sum(&a.g.row, &a.g.salt, &opened(&a, 31)));
}

#[test]
#[ignore = "about six minutes on four cores"]
fn fifteen_stores_open_the_key_at_17_of_25() {
    let (d, mut held) = dealt_on_threads(17, 25, 1, first(14) << 10);
    let all = opened(&d, first(17));
    let (fourteen, fifteen) = (opened(&d, first(14) << 10), opened(&d, first(15) << 10));
    let control = play_on(&d, &all, first(14) << 10, &held);
    // One more store adds the pieces that only it holds.
    let more: Vec<_> =
        fifteen.iter().zip(&fourteen).map(|(a, b)| if b.is_none() { *a } else { None }).collect();
    let more = sum(&d.g.row, &d.g.salt, &more);
    held.as_flattened_mut().iter_mut().zip(more.as_flattened()).for_each(|(a, b)| *a += b);
    compare("17 of 25", &[play_on(&d, &all, first(15) << 10, &held), control]);
}

/// The judge's count on further sets of the same key, each named by its other parties.
#[test]
fn drawn_sets_of_fifteen_make_no_false_guess() {
    let row = Row::find(17, 25, 0).unwrap();
    let keys: Vec<Vec<u8>> = (0..25).map(|i| enrol(&attacks_earned::source("above", i, 1))).collect();
    let dk = hash::deal_key(&attacks_earned::source("dealer", 0, 1), &row.digest(), &dealer::origin(&keys));
    let salt: Digest = hash::deal(&dk.0, 4, 0, 64).0[..].try_into().unwrap();
    let place: std::collections::HashMap<Parties, usize> =
        family::holders(&row).into_iter().zip(0..).collect();
    let shape = piece::piece_shape(&row);
    let fails = |others: u16, x: u64| {
        let (mut rest, mut y): (Parties, usize) = (0, 0);
        while rest.count_ones() < others.into() {
            rest |= 1 << (u16::from_le_bytes(attacks_earned::source("set", y, x)) % 25);
            y += 1;
        }
        let (members, mut missing) = (sets::members(rest), vec![[0i64; 256]; L + K]);
        for inner in sets::all(others, 9) {
            let m =
                place[&sets::members(inner).iter().map(|&a| sets::one(members[usize::from(a) - 1])).sum()];
            let seed = hash::deal(&dk.0, 1, m as u64, 32);
            piece::add_small(&mut missing, &piece::piece(&shape, &seed.0, &salt, m).0.0);
        }
        false_guesses(missing[L..].as_flattened()) > 0
    };
    let line = |(others, count): (u16, u64)| {
        let failed = (0..count).filter(|&x| fails(others, x)).count();
        format!("of {count} sets of {} stores, {failed} make a false guess", 25 - others)
    };
    compare("17 of 25, drawn sets", &[(10, 2000), (11, 40)].map(line));
}

#[test]
fn smaller_rows_keep_the_key_from_this_attack() {
    let mut out = Vec::new();
    for (t, n) in [(7, 10), (9, 13)] {
        let d = dealt(t, n, 0, 1);
        let all = opened(&d, first(n.into()));
        out.extend(
            [usize::from(t) - 1, t.into()].map(|k| format!("{t} of {n}, {}", play(&d, &all, first(k)))),
        );
    }
    compare("smaller rows", &out);
}

/// For each set of parties among 25, the number of holder sets inside it, up to 255.
fn inside(holders: &[Parties]) -> Vec<u8> {
    let mut count = vec![0u8; 1 << 25];
    holders.iter().for_each(|&u| count[u as usize] += 1);
    for i in 0..25 {
        for pair in count.chunks_mut(2 << i) {
            let (without, with) = pair.split_at_mut(1 << i);
            with.iter_mut().zip(without.iter()).for_each(|(a, b)| *a = a.saturating_add(*b));
        }
    }
    count
}

#[test]
fn some_sets_of_twelve_hold_each_piece_of_the_family() {
    let d = dealt(17, 25, 30_000, 1);
    let lack = inside(&d.g.holders);
    let (mut count, mut found) = ([[0u64; 3]; 26], [[0; 2]; 26]);
    for (others, &x) in lack.iter().enumerate() {
        let k = 25 - others.count_ones() as usize;
        count[k][usize::from(x.min(2))] += 1;
        if x < 2 {
            found[k][usize::from(x)] = first(25) ^ others as Parties;
        }
    }
    let mut out = Vec::new();
    for k in 9..17 {
        let ([none, one, more], share) =
            (count[k], |x: u64| 100. * x as f64 / count[k].iter().sum::<u64>() as f64);
        let all = none + one + more;
        let line = format!(
            "of {all} sets of {k}, {none} lack no piece ({:.1}%), {one} one ({:.1}%)",
            share(none),
            share(one)
        );
        out.push(line);
    }
    let all = opened(&d, first(25));
    out.extend([found[12][0], found[12][1], first(12)].map(|stores| play(&d, &all, stores)));
    // A piece whose holder set stands twice in the family is never missing alone.
    let alone: Vec<_> =
        d.g.holders.iter().zip(&all).map(|(&u, a)| a.filter(|_| lack[u as usize] == 1)).collect();
    let (failed, count) = (failing(&d, &alone), alone.iter().flatten().count());
    out.push(format!("stores that lack one piece make a false guess on {failed} of {count} pieces"));
    compare("family at 17 of 25", &out);
}
