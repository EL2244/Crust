//! The single calls of vectors/shaped.jsonl: KeyCheck, HalfLogDet, Short, Digits, Shape and line 1 of Accept.
use super::math;
use crate::arith::{Pair, times};
use crate::fips::{Poly, sample_in_ball};
use crate::frame::NONCE;
use crate::params::{Row, Suite};
use crate::sample::gaussian;
use crate::tests::json;
use json::{Json, digest, shake};

/// The share L u, scaled: value p is the 32-bit integer at byte 4 p of SHAKE256(HEX), mod M, less LESS, and the
/// second part is four times that; then the first peak values of the second part take the largest.
fn share(row: &Row, spec: &Json, peak: usize) -> Pair {
    let [seed, modulus, less] = spec.list() else { panic!("an input has three fields") };
    let count = 256 * (row.level.l + row.level.k);
    let bytes = shake(&seed.bytes(), 4 * count);
    let mut v: Vec<i32> = (0..count)
        .map(|p| {
            (i64::from(u32::from_le_bytes(bytes[4 * p..4 * p + 4].try_into().unwrap())) % modulus.number()
                - less.number()) as i32
        })
        .collect();
    let n1 = 256 * row.level.l;
    for p in n1..count {
        v[p] *= 4;
    }
    for p in n1..n1 + peak {
        v[p] = 4 * less.number() as i32;
    }
    let poly = |p: usize| -> Poly { std::array::from_fn(|j| v[256 * p + j]) };
    Pair {
        one: (0..row.level.l).map(poly).collect(),
        two: (row.level.l..row.level.l + row.level.k).map(poly).collect(),
    }
}
fn digested(values: &[i128]) -> String {
    let bytes: Vec<u8> = values.iter().flat_map(|&x| (x as i32).to_le_bytes()).collect();
    digest(&bytes)
}

/// The results of one line, in the order of the file's fields.
fn results(c: &Json) -> Vec<(String, String)> {
    let byte = c.at("suite").number() as u8;
    let mut row =
        Row::find(Suite::of(byte % 32).unwrap(), c.at("t").number() as u16, c.at("n").number() as u16)
            .unwrap();
    row.bound = true;
    let (key, label): ([u8; 32], [u8; 64]) =
        (c.at("key").bytes().try_into().unwrap(), c.at("label").bytes().try_into().unwrap());
    let s = share(&row, c.at("share"), c.get("peak").map_or(0, Json::number) as usize);
    let gram = math::gram_of(&s);
    let kappa = math::half_log_det(&row, &gram.0);
    let a = math::short(&math::short_table(&row), &key, &label);
    let d = math::digits(&key, &label, row.d, 256 * (row.level.l + row.level.k));
    let v = row.places[0].v;
    let nonce = gauss::Shape::new((32 * v, 1), (v, 1), row.level.l, row.level.k);
    let y0 = gaussian(&row.level, &nonce, &key, NONCE, &label).0;
    let (y, ahead) = math::shaped(&row, &s, &gram.0, kappa, &y0.0, &a.0, &d.0);
    let c_poly = sample_in_ball(&c.at("ctilde").bytes(), row.level.tau);
    let w = times(&row.level, &c_poly, &s);
    let e = math::exponent(&row, &w.0, &y.0, ahead);
    let flat: Vec<i128> =
        y.0.one.iter().chain(y.0.two.iter()).flat_map(|p| p.iter().map(|&x| i128::from(x))).collect();
    vec![
        ("check".into(), math::key_check(&row, &s).to_string()),
        ("kappa".into(), kappa.to_string()),
        ("a".into(), digested(&a.0[..])),
        ("d".into(), digested(&d.0)),
        ("y".into(), digested(&flat)),
        ("ahead".into(), ahead.to_string()),
        ("e".into(), e.to_string()),
    ]
}

#[test]
fn the_crate_meets_each_vector_of_shaped_nonces() {
    let lines: Vec<Json> =
        json::lines("shaped.jsonl").into_iter().filter(|c| c.get("key").is_some()).collect();
    let mut missed = Vec::new();
    for (at, c) in lines.iter().enumerate() {
        for (field, got) in results(c) {
            let want = match c.at(&field) {
                Json::Bool(b) => b.to_string(),
                other => other.text().to_string(),
            };
            if got != want {
                missed.push(format!("line {at}, {field}: {got} against {want}"));
            }
        }
    }
    assert!(lines.len() == 11 && missed.is_empty(), "{} lines; {missed:#?}", lines.len());
}

/// A line's e passes 2^63. In 64 bits it would wrap below zero, which the test accepts whatever the coins.
#[test]
fn the_exponent_needs_more_than_64_bits() {
    let lines: Vec<Json> =
        json::lines("shaped.jsonl").into_iter().filter(|c| c.get("key").is_some()).collect();
    let wide: Vec<i128> = lines
        .iter()
        .map(|c| c.at("e").text().parse::<i128>().unwrap())
        .filter(|&e| e > i128::from(i64::MAX))
        .collect();
    assert!(!wide.is_empty());
    let trials = [0u64; math::BITS];
    for e in wide {
        assert!(!math::accept(&trials, e, &[u64::MAX; math::BITS]));
        assert!(math::accept(&trials, i128::from(e as i64), &[u64::MAX; math::BITS]));
    }
}

/// Each clause of the key check refuses alone, beside a twin that passes. The Python reference gives the same verdicts.
#[test]
fn each_clause_of_the_key_check_refuses_alone() {
    let line = json::lines("shaped.jsonl").into_iter().find(|c| c.get("key").is_some()).unwrap();
    let row = Row::find(Suite::Shaped65, 2, 2).unwrap();
    let (s, zero) = (share(&row, line.at("share"), 0), crate::arith::zero(&row.level));
    let [order, b2, ln_m, mean, worst] = row.shape;
    let check = |s: &Pair, nb: u32, shape: [i64; 5]| {
        let mut row = row.clone();
        (row.places[0].nb, row.shape) = (nb, shape);
        math::key_check(&row, s)
    };
    let wide = |order, b2| [order, b2, ln_m, 1 << 60, 1 << 60];
    assert!(check(&s, 5, row.shape));
    assert!(!check(&s, 4, row.shape), "the range");
    assert_eq!([check(&s, 5, wide(order, 116)), check(&s, 5, wide(order, 117))], [true, false], "the cap");
    assert_eq!([check(&s, 5, wide(order, b2)), check(&s, 5, wide(500, b2))], [true, false], "LogMGF fails");
    assert_eq!(
        [check(&zero.0, 5, wide(1000, b2)), check(&zero.0, 5, wide(2000, b2))],
        [true, false],
        "the inverse"
    );
    assert!(!check(&s, 5, [order, b2, ln_m, -(1 << 40), worst]), "the mean");
    assert!(!check(&s, 5, [order, b2, ln_m, mean, mean]), "the worst case");
    assert!(!check(&s, 5, [order, b2, ln_m, mean, -(1 << 60)]), "no room");
}

#[test]
fn the_test_reads_70_bits_and_the_table_is_the_references() {
    let row = Row::find(Suite::Shaped65, 2, 2).unwrap();
    let t = math::powers(u128::from(row.z(0)) << math::up(&row));
    let pinned = [18446744073709551613, 18446741423077454855, 5526307500977547232, 1196857144343215, 0];
    assert_eq!([t[0], t[40], t[63], t[66], t[69]], pinned);
    let coins = |at: usize, x: u64| std::array::from_fn::<u64, 70, _>(|j| if j == at { x } else { 0 });
    let accept = |e: i128, coins: [u64; 70]| math::accept(&t, e, &coins);
    assert_eq!([accept(1 << 60, [0; 70]), accept(1 << 70, [0; 70])], [true, false]);
    assert_eq!([accept(1 << 66, coins(66, t[66] - 1)), accept(1 << 66, coins(66, t[66]))], [true, false]);
    assert_eq!([accept(0, [u64::MAX; 70]), accept(1, [u64::MAX; 70])], [true, false]);
}

#[test]
fn the_rows_are_those_of_the_reference() {
    let text = include_str!("../../reference/suites.py");
    for (name, masked, flags) in [
        ("SHAPED_65", Suite::Shaped65, Suite::ShapedFlags65),
        ("SHAPED_87", Suite::Shaped87, Suite::ShapedFlags87),
    ] {
        let table = text.split(&format!("{name} = \"\"\"\n")).nth(1).unwrap().split("\"\"\"").next().unwrap();
        assert_eq!(table.lines().count(), 10);
        for line in table.lines() {
            let x: Vec<i64> = line.split(' ').map(|x| x.parse().unwrap()).collect();
            let row = |suite| Row::find(suite, x[0] as u16, x[1] as u16).unwrap();
            let (a, b) = (row(masked), row(flags));
            let (p, [order, b2, ln_m, mean, worst]) = (a.places[0], a.shape);
            let sizes =
                [a.attempts as i64, b.attempts as i64, p.v as i64, a.hidden as i64, ln_m, p.nom as i64];
            assert_eq!([&sizes[..], &[order, b2, mean, worst, p.nb.into()]].concat(), x[2..]);
            assert!(b.shape == a.shape && b.places[0].v == p.v && math::up(&a) <= 41);
        }
    }
}
