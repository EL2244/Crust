//! What stores give: reads of many stores, a false store, blind writes and planted seeds.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/keys.rs"]
mod dealer;
use attacks_pingo::fit::rms;
use attacks_pingo::keys::*;
use attacks_pingo::{expect, forges, say};
use harness::seed::fixed;
use pingo::bound::Form;
use pingo::key::{self, Store};
use pingo::ramp::SIZE;
use pingo::{Abort, params};
use rayon::prelude::*;

fn made(row: (usize, usize, usize), form: Option<Form>) -> (Setting, Tape) {
    let hosts = hosts("stores", row.1);
    let s = Setting::new(params::row(row.0, row.1, row.2).unwrap(), form, &hosts);
    let t = faithful(&s, &hosts, &[], &|_| [0; 64]);
    (s, t)
}

/// Whether a guess of the sum of all pieces gives a forgery through the fraction. Other ways are not tried.
fn opens(pk: &[u8], r: &Record, guess: &[i64]) -> bool {
    from_the_fraction(r, guess).is_some_and(|s1| forges(pk, &s1))
}

/// Generated keys. The reader adds up the pieces of the seeds in the last stores. All sets of one size are alike, since
/// each set of holders has one piece.
#[test]
fn the_stores_of_the_active_count_give_the_key() {
    let rows = [(5, 5, 3), (5, 7, 3), (5, 7, 5), (7, 10, 4), (7, 10, 7)];
    let one = |&row: &(usize, usize, usize)| {
        let (s, t) = made(row, Some(Form::Late));
        let (g, r) = (t.certified(&s, 0).unwrap(), Record::read(t.record(0)));
        let read = |count| t.seeds(&s, &(row.1 - count..row.1).collect::<Vec<_>>());
        [row.2 - 1, row.2].map(|count| opens(&g.public.pk, &r, &s.sum(&r.sid, &r.salt, &read(count))))
    };
    for (row, forged) in rows.iter().zip(rows.par_iter().map(one).collect::<Vec<_>>()) {
        let ((t, n, a), [less, enough]) = (row, forged.map(yes));
        say!(
            "{t} of {n}, T' = {a}: a forgery from T' stores {enough}, from T' - 1 through the fraction {less}"
        );
        expect(forged == [false, true]);
    }
}

/// A dealt key with no key check, since key generation on these rows takes minutes and gigabytes for each party. The
/// reader takes the stores one by one, and tries the fraction on the sum of the pieces that it has.
fn fewer_stores(t: usize, n: usize, enough: usize) {
    let d = dealer::pieces(&params::row(t, n, t).unwrap(), &[], &[1; 64]).unwrap();
    let (g, fraction) = (&d.group, d.total.iter().map(|&x| x as u32 & 1023).collect());
    let all = g
        .public
        .t1
        .iter()
        .zip(&g.public.t0)
        .flat_map(|(h, l)| (0..256).map(|c| i64::from(h[c] << 13) + l[c]));
    let (rho, t_all) = (g.public.rho, all.map(mldsa::ring::reduce_signed).collect());
    let r = Record { sid: g.sid, salt: g.salt, rho, fraction, t: t_all };
    let (mut sum, mut read, mut have) = (vec![0; SIZE], 0u64, 0);
    for count in 1..enough + 1 {
        let party = 7 * count % n;
        let store = d.store(party);
        let seeds = store.held().iter().zip(store.bytes().as_chunks::<32>().0);
        let (new, seeds): (Vec<u64>, Vec<[u8; 32]>) = seeds.filter(|x| x.0 & read == 0).unzip();
        let some = |(u, x): (&[u64], &[[u8; 32]])| {
            let (mut out, mut pieces) = (vec![0; SIZE], vec![[0; 256]; 11 * u.len()]);
            assert!(g.ramp.pieces(
                &g.sid,
                &g.salt,
                u,
                x.as_flattened(),
                &mut g.ramp.lanes().unwrap(),
                &mut pieces
            ));
            pieces.as_flattened().iter().enumerate().for_each(|(c, &y)| out[c % SIZE] += i64::from(y));
            out
        };
        let add = |a: Vec<i64>, b: Vec<i64>| a.iter().zip(b).map(|(x, y)| x + y).collect();
        let more = new.par_chunks(64).zip(seeds.par_chunks(64)).map(some).reduce(|| vec![0; SIZE], add);
        sum.iter_mut().zip(more).for_each(|(x, y)| *x += y);
        (read, have) = (read | 1 << party, have + new.len());
        if count + 2 > enough {
            let forged = opens(&g.public.pk, &r, &sum);
            let lack = d.holders.len() - have;
            say!(
                "{t} of {n}: {count} stores, pieces that they lack {lack}, a forgery through the fraction {}",
                yes(forged)
            );
            expect(forged == (count == enough));
        }
    }
}

#[test]
#[ignore = "under a minute on four cores"]
fn twelve_stores_at_13_of_19() {
    fewer_stores(13, 19, 12);
}

#[test]
#[ignore = "about four minutes on four cores"]
fn fifteen_stores_at_17_of_25() {
    fewer_stores(17, 25, 15);
}

/// An outsider writes a string for party 2 from the public record and seeds of its own.
#[test]
fn a_false_store_loads_and_stops_a_pool() {
    cases(&both(&[None, Some(Form::Late)]), |&(form, true_one)| {
        let ((s, t), set) = (made((5, 5, 3), form), [0, 1, 2, 3, 4]);
        let seeds = s.held(2).into_iter().map(|u| (u, fixed("false", u))).collect();
        let (what, string) = if true_one {
            ("the true", t.stored[2].clone())
        } else {
            ("a false", s.string(2, t.record(0), &seeds))
        };
        let (mut stores, loaded) = (t.load(&s, &set), s.load((&t.kid(0), 2), &string, t.certificate()));
        let passed = loaded.is_ok();
        stores[2] = loaded.unwrap();
        let signed = signs(&stores, &t.certified(&s, 0).unwrap(), &set, &|_, _, _| {});
        let line = format!(
            "{}, {what} store at party 2: loads {}; signatures {}",
            s.name(),
            yes(passed),
            told(signed)
        );
        (
            line,
            signed.is_ok_and(|n| n > 0) == true_one
                && signed.err().is_none_or(|e| e == Stop("Roots", Abort::Test)),
        )
    });
}

/// Parties 0 and 1 are corrupt at 5 of 5, and lack one seed. The adversary cannot read the file of party 3. It writes
/// one byte at a time and sees whether the party's next load passes. In the control the host lets no write through.
#[test]
#[ignore = "about a minute on four cores"]
fn blind_writes_read_a_store() {
    let (s, t) = made((5, 5, 3), Some(Form::Late));
    let (g, hidden) = (t.certified(&s, 0).unwrap(), 0b11100);
    let from = 2 + RECORD + 32 * s.held(3).iter().position(|&u| u == hidden).unwrap();
    for writes in [true, false] {
        let byte = |at: usize| {
            let mut file = t.stored[3].clone();
            let mut passes = |x: &u8| {
                file[at] = if writes { *x } else { file[at] };
                s.load((&g.kid, 3), &file, t.certificate()).is_ok()
            };
            (0..=255).find(&mut passes).unwrap()
        };
        let seed: Vec<u8> = (from..from + 32).into_par_iter().map(byte).collect();
        let (loads, mut held) = (seed.iter().map(|&x| u32::from(x) + 1).sum::<u32>(), t.seeds(&s, &[0, 1]));
        held.insert(hidden, seed.try_into().unwrap());
        let forged = forges(&g.public.pk, &s.key(t.record(0), &held));
        say!("writes reach the file: {}; {loads} loads; a forgery {}", yes(writes), yes(forged));
        expect(forged == writes);
    }
}

/// Parties 0 and 1 are corrupt at 5 of 5, and lack one piece. The play hands them the estimates of all honest pairs, as
/// the proof does. Party 0 sends party 2 a seed again, a new one each time, so the root and the noise of the pair 2, 3
/// change at party 2 while the hidden piece stays. In the control it sends the true seed.
#[test]
#[ignore = "under a minute on four cores"]
fn planted_seeds_give_further_noises() {
    let (s, t) = made((5, 5, 3), None);
    let (g, r, known) = (t.certified(&s, 0).unwrap(), Record::read(t.record(0)), t.seeds(&s, &[0, 1]));
    let common =
        |held: &Held, pair: u64| held.iter().filter(|x| x.0 & pair == pair).map(|x| (*x.0, *x.1)).collect();
    // The estimate of a pair at one of its parties: the pieces that both hold, and the noise.
    let estimate = |party: usize, pair: u64, held: &Held| {
        let store =
            Store::dealt(g.clone(), party, s.held(party).iter().flat_map(|u| held[u]).collect()).unwrap();
        let (noises, good) =
            key::noises_of(&s.ramp, [&r.sid, &r.salt], party, store.held(), store.bytes()).unwrap();
        let (noise, sum) =
            (&noises.iter().find(|x| x.0 == pair).unwrap().1, s.sum(&r.sid, &r.salt, &common(held, pair)));
        assert!(good);
        sum.iter().zip(noise.as_flattened()).map(|(x, &y)| x + i64::from(y)).collect::<Vec<i64>>()
    };
    let less =
        |x: Vec<i64>, held: &Held| x.iter().zip(s.sum(&r.sid, &r.salt, held)).map(|(x, y)| x - y).collect();
    let first: Vec<Vec<i64>> = [(2, 0b01100), (2, 0b10100), (3, 0b11000)]
        .map(|(p, pair)| less(estimate(p, pair, &s.read(&t.stored[p])), &common(&known, pair)))
        .into();
    let truth = s.sum(&r.sid, &r.salt, &common(&s.read(&t.stored[2]), 0b11100));
    let numbers = s.ramp.bytes();
    let number = |i: usize| u64::from_le_bytes(numbers[8 * i..8 * i + 8].try_into().unwrap()) as f64;
    let ratio = number(5) / number(3);
    say!("the estimates are handed out, as in the proof, whose widths are 7.2 and 1.475");
    for planted in [true, false] {
        let again = |x: u64| {
            let (mut store, mut seen) = (s.read(&t.stored[2]), common(&known, 0b01100));
            if planted {
                store.insert(0b01101, fixed("planted", x));
                seen.insert(0b01101, fixed("planted", x));
            }
            less(estimate(2, 0b01100, &store), &seen)
        };
        let more: Vec<Vec<i64>> = (0..1000).into_par_iter().map(again).collect();
        for count in [0, 1, 10, 100, 1000] {
            let mut all: Vec<&Vec<i64>> = first.iter().chain(&more[..count]).collect();
            all.sort();
            all.dedup();
            let mean = |c: usize| all.iter().map(|x| x[c] as f64).sum::<f64>() / (all.len() as f64 + ratio);
            let piece: Vec<f64> = (0..SIZE).map(mean).collect();
            let left = |a: usize, b: usize| rms((a..b).map(|c| (piece[c] - truth[c] as f64) / 1024.0));
            let rule = |i: usize| (number(i + 2) / (all.len() as f64 + ratio)).sqrt() / 1024.0;
            let guess: Vec<i64> =
                s.sum(&r.sid, &r.salt, &known).iter().zip(&piece).map(|(x, y)| x + *y as i64).collect();
            let forged = opens(&g.public.pk, &r, &guess);
            let (one, two) = (left(0, 1280), left(1280, SIZE));
            let by = format!("{:.2} and {:.3} by the rule", rule(3), rule(4));
            let (what, key) = (if planted { "new seeds" } else { "the true seed" }, yes(forged));
            say!("{what}, repairs {count}: deviations left {one:.2} and {two:.3} ({by}); the key {key}");
            let under = one < 0.95 * 7.2 && two < 0.95 * 1.475;
            expect(under == (planted && count > 0) && (one / rule(3) - 1.0).abs() < 0.06);
            expect(forged == (planted && count == 1000));
        }
    }
}
