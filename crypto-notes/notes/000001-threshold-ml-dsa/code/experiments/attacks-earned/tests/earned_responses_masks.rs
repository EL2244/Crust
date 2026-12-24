//! Masks that open, shares under other weights and changed shares, beside T - 1 stores of a key on small groups.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::report;
use base::leaks::*;
use base::table::*;
use fractions::*;
use rime_earned::groups::probe::{Bend, bent_string};

/// The deviation of the first part of the key: each part has a noise of variance 8, a rounding and a small copy.
const TEN: f64 = 9.3;
const TWENTY_FIVE: f64 = 14.6;

fn first(n: u64) -> Vec<u64> {
    (0..n).collect()
}

#[test]
fn a_leaked_pair_key_gives_the_key_beside_six_of_ten() {
    let row = base::Key::new(205, 0);
    report(
        format!("row 205: {}", leaks(&row, &first(8), TEN, true, 8)),
        "row 205: 7 of 8 cases have a plan; the key 5 in 3, 1 in 4, 1 in 6, 0 not in 8",
    );
    report(
        format!("row 205, a false key: {}", leaks(&row, &first(4), TEN, false, 5)),
        "row 205, a false key: 3 of 4 cases have a plan; the key 3 not in 5",
    );
}
#[test]
#[ignore = "time"]
fn the_count_of_releases_over_many_pairs() {
    for (row, key, expected) in [
        (
            205,
            1,
            "row 205: 94 of 128 cases have a plan; the key 24 in 2, 56 in 3, 12 in 4, 1 in 5, 1 in 6, 0 not in 10",
        ),
        (
            206,
            2,
            "row 206: 94 of 128 cases have a plan; the key 13 in 2, 60 in 3, 17 in 4, 1 in 5, 3 in 6, 0 not in 10",
        ),
    ] {
        report(
            format!("row {row}: {}", leaks(&base::Key::new(row, key), &first(128), TEN, true, 10)),
            expected,
        );
    }
}
/// Row 110, which is row 14 for tests: the first four cases, and the first four that need denominators of 11 to 13.
#[test]
#[ignore = "time"]
fn a_leaked_pair_key_gives_the_key_beside_sixteen_of_twenty_five() {
    let key = base::Key::new(110, 0);
    let row = leaks(&key, &first(4), TWENTY_FIVE, true, 9);
    report(format!("row 110: {row}"), "row 110: 3 of 4 cases have a plan; the key 3 in 3, 0 not in 9");
    let more = leaks(&key, &harder(TWENTY_FIVE), TWENTY_FIVE, true, 9);
    report(
        format!("row 110, harder: {more}"),
        "row 110, harder: 4 of 4 cases have a plan; the key 1 in 4, 1 in 6, 2 not in 9",
    );
}
/// Over drawn choices of cheaters and pair: those whose denominators reach the modulus that fixes the key, in steps up
/// to 10 or up to 13, those left to least squares, with the median and the largest count by the law, and the others.
#[test]
fn most_pairs_meet_enough_denominators() {
    for (all, t, dev, expected) in [
        (
            10,
            7,
            TEN,
            "7 of 10, 10000 cases: [7638, 7647] reach the modulus; 2330 for least squares, median 3669, most 90684; 23 left",
        ),
        (
            25,
            17,
            TWENTY_FIVE,
            "17 of 25, 10000 cases: [7679, 9084] reach the modulus; 14 for least squares, median 13, most 395948; 902 left",
        ),
    ] {
        let cases: Vec<_> = (0..10_000).map(|n| case(all, t, n)).collect();
        let fits =
            |x: &(u64, usize, usize), cap| reach(&options(x.0, x.1, x.2).1, cap) >= (SPAN * dev) as i64;
        let few = CAPS.map(|cap| cases.iter().filter(|x| fits(x, cap)).count());
        let others = cases.iter().filter(|x| !fits(x, CAPS[1])).filter_map(|x| widest(x.0, x.1, x.2));
        let mut more: Vec<f64> = others.map(|x| needed(NONCE / 2f64.sqrt(), x.1)).collect();
        more.sort_by(f64::total_cmp);
        let (count, left) = (more.len(), 10_000 - few[1] - more.len());
        let law =
            format!("{count} for least squares, median {:.0}, most {:.0}", more[count / 2], more[count - 1]);
        report(format!("{t} of {all}, 10000 cases: {few:?} reach the modulus; {law}; {left} left"), expected);
    }
}
/// A pair whose denominators reach 28 alone. The rest of the key follows by least squares on one set.
#[test]
#[ignore = "time"]
fn least_squares_finish_a_pair_with_few_denominators() {
    let (key, cheaters, i, l) = (base::Key::new(205, 0), 0b00_1111_1001, 8, 9);
    let ((sets, dens), (wide, a)) = (options(cheaters, i, l), widest(cheaters, i, l).expect("a set"));
    let parts = spread(4, |n| {
        let mut t = Table::seated(&key, &format!("few {n}"), 1 << i | 1 << l, cheaters);
        let (known, pair) = (Known::of(&t, cheaters, i), leaked(&t, i, l));
        let mut read = |set| {
            let (x, z) = release(&mut t, set);
            [pair, [1; 32]].map(|key| mean(&t, &known, &x, z.clone(), (i, l), &key))
        };
        let small: Vec<_> = (0..6).filter(|&x| dens[x] > 1).map(|x| read(sets[x])[0].clone()).collect();
        (small, (0..30).map(|_| read(wide)).collect::<Vec<_>>())
    });
    let (r, m) = residues(&[&parts[0].0[..], &parts[1].0].concat(), CAPS[1]).expect("residues");
    let all =
        [0, 1].map(|k| parts.iter().flat_map(|x| &x.1).map(|x| beside(&x[k], &r, m)).collect::<Vec<_>>());
    let (truth, t, law) = (true_key(&key, 0x7f), Table::new(&key, ""), needed(all[0][0].dev, a));
    let line = format!("denominators {dens:?}, modulus {m}, factor {a}, by the law {law:.0} releases");
    report(line, "denominators [1, 2, 1, 1, 7, 4], modulus 28, factor -2254, by the law 87 releases");
    for (k, n, expected) in [
        (0, 10, "the pair key, 10 releases: error 0.38, law 0.37, forges false"),
        (0, 30, "the pair key, 30 releases: error 0.21, law 0.21, forges false"),
        (0, 60, "the pair key, 60 releases: error 0.15, law 0.15, forges true"),
        (0, 120, "the pair key, 120 releases: error 0.10, law 0.11, forges true"),
        (1, 120, "a false key, 120 releases: error 5.83, law 0.11, forges false"),
    ] {
        let real = estimate(&all[k][..n], a, 5);
        let off = |p: usize| {
            real[p / 256][p % 256] - (truth[p / 256][p % 256] - r[p / 256][p % 256]) as f64 / m as f64
        };
        let error = ((0..1792).map(|p| off(p).powi(2)).sum::<f64>() / 1792.).sqrt();
        let forges = nearest(t.c.group().public_key(), &real, &r, m).is_some_and(|s| t.forges(&s));
        let (name, law) = (["the pair key", "a false key"][k], 0.125 * (law / n as f64).sqrt());
        report(format!("{name}, {n} releases: error {error:.2}, law {law:.2}, forges {forges}"), expected);
    }
}
/// The exchanges of one or two parties in the set of a weight: those with a denominator from 2 to 7, and those whose
/// factor spreads c' s1 over 0.01 to 0.3 of p', as -3/256 does over 0.28 at 7 of 10.
#[test]
fn exchanges_by_their_factor() {
    for (all, dev, expected) in [
        (10, TEN, "10 parties: single of 720, 326 small and 0 wide; double of 7560, 2050 small and 111 wide"),
        (
            25,
            TWENTY_FIVE,
            "25 parties: single of 13800, 2794 small and 108 wide; double of 1593900, 118262 small and 19996 wide",
        ),
    ] {
        let sets = |size: u32| (0..1u64 << all).filter(move |s| s.count_ones() == size).collect::<Vec<_>>();
        let share = |size: u32| {
            let (sets, mut count) = (sets(size), [0; 3]);
            for (i, out) in
                (0..all).flat_map(|i| sets.iter().map(move |s| (i, *s))).filter(|x| x.1 >> x.0 & 1 == 0)
            {
                for new in sets.iter().filter(|&&s| s & (out | 1 << i) == 0) {
                    let (num, den) = fraction(&points(new | 1 << i), &points(out), i + 1);
                    let a = mid(num.rem_euclid(P) * inverse(den, P), P).abs() as f64;
                    count[0] += 1;
                    count[1] += usize::from((2..8).contains(&den));
                    count[2] += usize::from((0.01..0.3).contains(&(a * 59f64.sqrt() * dev / P as f64)));
                }
            }
            format!("of {}, {} small and {} wide", count[0], count[1], count[2])
        };
        report(format!("{all} parties: single {}; double {}", share(1), share(2)), expected);
    }
}
#[test]
fn a_response_with_no_mask_shows_a_residue_and_a_few_give_the_key() {
    let row = base::Key::new(206, 0);
    let one = |n| opened(&row, 100 + n as u64, TEN);
    let line = |x: (i64, usize, Option<usize>)| {
        format!("one shows s1 modulo {} at {} of 1792 places; the key after {:?}", x.0, x.1, x.2)
    };
    spread(4, one)
        .into_iter()
        .zip([3, 4, 4, 4])
        .for_each(|(x, d)| report(line(x), &line((d, 1792, Some(3)))));
    // Computed: what Gaussian noise modulo p' lets through, beside the entropy of a Gaussian coefficient of the key.
    let bits = |x: f64| (x * (2. * std::f64::consts::PI * std::f64::consts::E).sqrt()).log2();
    let (one, two) = ((P as f64).log2() - bits(NONCE), (P as f64).log2() - bits(NONCE / 2f64.sqrt()));
    let line = format!(
        "bits at a place: {one:.1} in a response, {two:.1} in the mean of two, {:.1} in the key",
        bits(TEN)
    );
    report(line, "bits at a place: 3.1 in a response, 3.6 in the mean of two, 5.3 in the key");
}
/// The stated power: the share of one party is overwritten with known values, and a party that the adversary does not
/// read, such as the host, forms both tags anew. The sum of its response and that of a second honest signer then shows
/// a fraction of the key. With the old tags the load fails.
#[test]
fn a_changed_share_under_true_tags_loads_and_gives_the_key() {
    let sound = base::Key::new(205, 0);
    let common::Keys::Dealt(k) = &sound.keys else { panic!("a deal") };
    let bent = |i: usize| {
        let step = |s: Vec<u8>, l| bent_string(&k.description, i, &s, &k.host_keys[i], Bend::Lone(l, 0));
        (0..7).fold(k.strings[i].clone(), step)
    };
    let counts = spread(8, |n| {
        let cheaters = case(10, 7, 200 + n as u64 % 6).0;
        let (i, mut keys) = (ids(!cheaters)[0], k.clone());
        if n < 6 {
            keys.strings[i] = bent(i);
        }
        let key = base::Key { keys: common::Keys::Dealt(keys), sized: None };
        let mut t = Table::seated(&key, "changed", 0x3ff ^ cheaters, cheaters);
        let (known, (sets, dens)) = (Known::of(&t, cheaters, i), pairs(0x3ff, cheaters, Some(i)));
        let Some(chosen) = plan(&dens, 5, (SPAN * TEN) as i64) else { return "no plan".to_string() };
        let sets: Vec<_> = chosen.iter().map(|&a| sets[a]).collect();
        let count = until_key(&mut t, &sets, (5, TEN), 8, |t, set| {
            let ((x, mut z), w) = (release(t, set), weight(&points(set), i as i64 + 1, 0));
            let own = z.remove(0);
            add(&mut z[0], &own);
            z[0].iter_mut().for_each(|p| (0..256).for_each(|j| p[j] -= w * x.c()[j]));
            Reading { dev: NONCE * 2f64.sqrt(), ..known.reading(&z[0], &x, ids(set & !cheaters)[1], set) }
        });
        count.map_or("none in 8".to_string(), |n| n.to_string())
    });
    let line = format!(
        "releases up to the key: {}; on the true share in the first two cases: {}",
        counts[..6].join(", "),
        counts[6..].join(", ")
    );
    report(
        line,
        "releases up to the key: 6, 5, no plan, 6, 6, 6; on the true share in the first two cases: none in 8, none in 8",
    );
    let (new, old, tags) = (bent(0), &k.strings[0], k.strings[0].len() - 80);
    let untagged = [&new[..tags], &old[tags..]].concat();
    let load = |s: &[u8]| rime_earned::groups::load(&k.description, &k.kid, 0, s, &k.host_keys[0]).err();
    report(
        format!("load under new tags {:?}, under the old {:?}", load(&new), load(&untagged)),
        "load under new tags None, under the old Some(Fault)",
    );
}
/// Party 6 answers beside six cheaters. The adversary looks for the set whose weight its share bears.
#[test]
#[ignore = "time"]
fn a_share_under_the_weight_of_another_set() {
    let key = base::Key::new(205, 0);
    let truth = true_key(&key, 0x7f);
    let lines = spread(2, |n| {
        let set: u64 = [0b11_1110_0110, 0b01_1111_1010][n];
        let mut t = Table::seated(&key, "weight", 1 << 6, set ^ 1 << 6);
        let known = Known::of(&t, set ^ 1 << 6, 6);
        let first = release(&mut t, set);
        let sets = (0..1u64 << 10).filter(|s| s.count_ones() == 7 && s >> 6 & 1 == 1);
        let leans = sets.map(|s| (lean(&known.reading(&first.1[0], &first.0, 6, s)), s));
        let borne = leans.max_by(|a, b| a.0.total_cmp(&b.0)).expect("a set").1;
        let mut all = vec![known.reading(&first.1[0], &first.0, 6, borne)];
        let (num, d) = all[0].a;
        let shown = (2..8).contains(&d).then_some(&all[0]).and_then(modulo).map_or(0, |found| {
            (0..1792).filter(|&p| found[p / 256][p % 256] == truth[p / 256][p % 256].rem_euclid(d)).count()
        });
        let count = (2..=80).find(|n| {
            let (x, z) = release(&mut t, set);
            all.push(known.reading(&z[0], &x, 6, borne));
            let a = mid(num.rem_euclid(P) * inverse(d, P), P) as f64;
            let near = || nearest(t.c.group().public_key(), &estimate(&all, a, 25), &vec![[0; 256]; 7], 1);
            n % 10 == 0 && near().is_some_and(|s| t.forges(&s))
        });
        format!(
            "factor {num}/{d}: s1 modulo {d} at {shown} places from one response, key after {count:?} of 80"
        )
    });
    let expected = "factor 1/1: s1 modulo 1 at 0 places from one response, key after None of 80";
    lines.iter().for_each(|line| report(line, expected));
}
