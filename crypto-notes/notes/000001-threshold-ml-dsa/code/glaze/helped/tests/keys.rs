//! Keys: rows, descriptions, rounds, Load, verifiers and what a party derives (Table 4 of the specification).
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use glaze_helped::key::{Group, Outside, Store};
use glaze_helped::keygen::{KeyGen, Next, Relay};
use glaze_helped::rows::Kind::{Ramp, Teams, Triangle};
use glaze_helped::rows::{Kind, Plan, ROWS, Row, find};
use glaze_helped::{Abort, keygen};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::ring;
use pingo::params::derive;
use pingo::wire::Reader;

const REFUSED: Option<Abort> = Some(Abort::Refused);
const MALFORMED: Option<Abort> = Some(Abort::Malformed);
const TEST: Option<Abort> = Some(Abort::Test);

fn row(kind: Kind, stock: bool, n: usize, active: usize) -> Row {
    find(kind, stock, n, active).unwrap()
}

fn plan(kind: Kind, stock: bool, n: usize, active: usize) -> Plan {
    keys::plan(&row(kind, stock, n, active))
}

/// The ramp and the stock triangle for five holders.
fn small() -> [Plan; 2] {
    [plan(Ramp, false, 5, 3), plan(Triangle, true, 5, 3)]
}

/// A variance in units of a hard key's, as a fraction, in squared steps and rounded up.
fn steps(num: u64, den: u64) -> [u64; 2] {
    [((5184 * num) << 20).div_ceil(100 * den), ((2_175_625 * num) << 20).div_ceil(1_000_000 * den)]
}

/// Table 2 of proofs/glaze-helpers-whole.md: variances, weights, L, the level and the seeds that a party holds.
#[test]
fn keys_are_those_of_the_proof() {
    type Line = (usize, usize, (u64, u64), &'static [((u64, u64), &'static [i64])], i64, usize);
    let ramps: [Line; 8] = [
        (5, 3, (3648, 1000), &[((4134, 1000), &[356_553, 133_444])], 6, 3),
        (7, 4, (3357, 1000), &[((8547, 1000), &[217_641, 64_269])], 12, 4),
        (
            9,
            5,
            (4628, 1000),
            &[((2731, 100), &[77_583, 28_739]), ((2395, 100), &[72_595, 11_905, 16_898])],
            60,
            5,
        ),
        (9, 7, (3846, 10_000), &[((1217, 1000), &[297_691, 145_132])], 6, 5),
        (11, 9, (2161, 10_000), &[((7807, 10_000), &[298_289, 147_796])], 6, 6),
        (9, 9, (1, 5), &[], 1, 5),
        (13, 13, (1, 7), &[], 1, 7),
        (17, 17, (1, 9), &[], 1, 9),
    ];
    for (n, active, v, sizes, lcm, level) in ramps {
        let r = row(Ramp, false, n, active);
        assert_eq!(
            (r.piece, r.lcm(), r.scale(), keys::plan(&r).level()),
            (steps(v.0, v.1), lcm, lcm << 10, level)
        );
        for (s, e) in r.estimates.iter().enumerate() {
            let (w, beta) = sizes.get(s).map_or(([0; 2], &[][..]), |x| (steps(x.0.0, x.0.1), x.1));
            assert_eq!((e.size, e.noise, &e.beta[..e.size]), (beta.len(), w, beta));
            assert!(e.beta[e.size..].iter().all(|&b| b == 0));
        }
    }
    for r in ROWS.iter().filter(|r| r.kind != Ramp) {
        let (b, p) = (r.base, keys::plan(r));
        let v = if r.kind == Teams { steps(1, (b.active - b.f) as u64) } else { steps(1, 1) };
        let lcm = if r.kind == Teams { 1 } else { 2 };
        assert_eq!((r.piece, r.lcm(), p.level()), (if r.stock { [0; 2] } else { v }, lcm, b.f + 1));
        assert_eq!(
            (r.scale(), p.pieces().unwrap().len()),
            (lcm << if r.stock { 0 } else { 10 }, r.lists() + 2 * (lcm as usize - 1))
        );
        assert!(
            r.estimates.iter().all(|e| e.size == 0) && (r.kind == Teams || (b.n, b.active) == (b.t, b.f + 1))
        );
    }
    let held = |p: Plan| p.seeded().unwrap().iter().filter(|&&g| g & 1 == 1).count();
    let counts =
        [(5, 3, 6), (7, 4, 20), (9, 5, 70), (9, 7, 70), (11, 9, 252), (13, 13, 924), (17, 17, 12_870)];
    counts.into_iter().for_each(|(n, a, count)| assert_eq!(held(plan(Ramp, false, n, a)), count));
    let counts = [(25, 6, 10_626), (19, 9, 18_564), (25, 12, 735_471)];
    counts.into_iter().for_each(|(n, a, count)| assert_eq!(held(plan(Teams, false, n, a)), count));
}

/// Table 1 of the specification, line by line, with the derived numbers.
#[test]
fn rows_are_those_of_the_specification() {
    let text = include_str!("../../../../specs/glaze-helped.md");
    let table = text.split("**Table 1.**").nth(1).unwrap().split("**Table 2.**").next().unwrap();
    let lines: Vec<_> = table.lines().filter(|l| l.starts_with('|')).skip(2).collect();
    assert_eq!(lines.len(), ROWS.len());
    for (line, r) in lines.iter().zip(&ROWS) {
        let cells: Vec<_> = line.trim_matches('|').split('|').map(str::trim).collect();
        let numbers: Vec<i64> =
            cells[1..].iter().map(|c| c.replace([',', '.'], "").parse().unwrap()).collect();
        let name = [["ramp", "teams", "triangle"][r.kind as usize], "stock triangle"][r.stock as usize];
        let (b, d) = (r.base, derive(&r.base));
        let row = [b.n as i64, b.f as i64, b.active as i64, b.dev1, b.dev2, b.b, b.level, b.chain as i64];
        let derived = [d.b, d.low as i64, d.high as i64, d.far as i64, d.extra as i64];
        assert_eq!(
            (cells[0], &numbers[..8], &numbers[8..], b.t),
            (name, &row[..], &derived[..], 2 * b.f + 1)
        );
    }
}

/// The bytes of the busiest party in key generation, in kB, as Table 2 of the proof prints them, and five rounds.
#[test]
fn key_generation_takes_the_printed_bytes() {
    let lines = [
        (Ramp, false, 5, 3, 20, 71),
        (Ramp, false, 7, 4, 23, 100),
        (Ramp, false, 9, 7, 29, 130),
        (Ramp, false, 11, 9, 37, 164),
        (Ramp, false, 13, 13, 64, 213),
        (Ramp, false, 17, 17, 424, 612),
        (Teams, false, 25, 6, 404, 656),
        (Triangle, false, 5, 3, 20, 71),
        (Triangle, true, 5, 3, 16, 53),
        (Triangle, true, 7, 4, 20, 75),
        (Triangle, true, 9, 5, 25, 99),
        (Triangle, true, 13, 7, 60, 167),
    ];
    for (kind, stock, n, active, sent, received) in lines {
        let one = |run| {
            let mut meter = Meter::new(n);
            keys::make(&mut meter, &plan(kind, stock, n, active), Seeds::Fixed("bytes"), run)
                .ok()
                .map(|_| meter)
        };
        let meter = (0..4).find_map(one).unwrap();
        let (x, most) = (meter.of(Phase::Keygen), |v: &[u64]| (v.iter().max().unwrap() + 500) / 1000);
        assert_eq!(
            (most(&x.sent), most(&x.received), x.rounds),
            (sent, received, 5),
            "{kind:?} {n} {active}"
        );
    }
}

fn enrolled(n: usize) -> Vec<Vec<u8>> {
    (0..n).map(|i| keygen::enrol(&[i as u8; 64])).collect()
}

/// What a run says of a description. A relay says the same, and so do a verifier and Load, which refuse a certificate
/// of no bytes once the description has passed. named reads the head alone.
fn read(d: &[u8]) -> Option<Abort> {
    let (run, head) =
        (KeyGen::start(&[1; 64], &keygen::digest(d), 1, d, &[9; 64]).err(), Plan::read(&mut Reader::new(d)));
    let record = head.as_ref().map_or(0, |p| glaze_helped::key::record_len(p.row()));
    let string = vec![0; 2 + record + 32];
    let kid = pingo::key::kid(&string[..record]);
    let loaded = keygen::load(d, (&kid, 0), &string, &[]).err();
    let others = [keygen::verify(d, &kid, &string[..record], &[]).err(), loaded];
    assert_eq!((Relay::new(d).err(), others), (run, [run.or(MALFORMED); 2]));
    assert_eq!(keygen::named(d, &string).err(), head.err());
    run
}

/// (G0) (a): each byte of the head before the lists, but for T_0, has one value on a row.
#[test]
fn version_form_and_numbers_are_one_row() {
    for p in small() {
        let good = keygen::describe(&p, &enrolled(5)).unwrap();
        assert_eq!((read(&good), &good[..2], &good[6..10]), (None, &[4, 1][..], &[0, 0, 10, 0][..]));
        for at in (0..354).filter(|at| !(4..6).contains(at)) {
            let mut other = good[..354].to_vec();
            other[at] ^= 1;
            assert_eq!(
                Plan::read(&mut Reader::new(&[&other[..], &good[354..]].concat())).err(),
                REFUSED,
                "{at}"
            );
        }
        for (at, value) in [(0, 1), (0, 2), (0, 3), (0, 5), (1, 0), (1, 2), (2, 1), (6, 4), (8, 11)] {
            let mut other = good.clone();
            other[at] = value;
            assert_eq!(read(&other), REFUSED, "{at} {value}");
        }
        let mut r = Reader::new(&good);
        assert!(Plan::read(&mut r).unwrap() == p && r.take(5 * 4160).is_ok() && r.done().is_ok());
    }
    // A row that differs from the table in one number, and a row that no line has.
    let mut other = row(Ramp, false, 5, 3);
    other.base.level -= 1;
    assert_eq!(Plan::new(&other, 3, &[]).err(), REFUSED);
    assert!(find(Ramp, true, 5, 3).is_none() && find(Teams, false, 5, 3).is_none());
    assert!(find(Ramp, false, 5, 4).is_none() && find(Ramp, false, 7, 3).is_none());
}

/// The head holds the fields of section 4 in their order, on a ramp with two sizes of estimates and on a triangle.
#[test]
fn the_head_has_the_printed_fields() {
    let words = |all: &[&[u64]]| all.concat().iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let row = [9, 9, 4, 5, 120_000, 21_500, 908, 192, 15];
    let first = [2, 1_484_521_892, 62_302_526, 77_583, 28_739, 0, 0, 0, 0, 0];
    let second = [3, 1_301_878_408, 54_637_331, 72_595, 11_905, 16_898, 0, 0, 0, 0];
    let numbers = words(&[&row, &[251_569_657, 10_557_895, 0, 0], &first, &second, &[0; 10]]);
    assert_eq!(plan(Ramp, false, 9, 5).bytes(), [&[4, 1, 0, 0, 5, 0, 0, 0, 10, 0][..], &numbers].concat());
    let row = [7, 7, 3, 4, 105_000, 21_750, 935, 177, 14];
    let numbers = words(&[&row, &[0; 34], &[0b11, 0b1100, 0b111_0000]]);
    assert_eq!(plan(Triangle, true, 7, 4).bytes(), [&[4, 1, 2, 1, 4, 0, 0, 0, 10, 0][..], &numbers].concat());
}

/// Neither code reads a description of the other, and a store of this protocol does not load under the base's.
#[test]
fn no_step_of_the_base_runs_on_this_key() {
    use pingo::keygen as base;
    let (p, keys) = (plan(Ramp, false, 5, 3), enrolled(5));
    let (own, theirs) = (keygen::describe(&p, &keys).unwrap(), base::describe(&p.row().base, &keys).unwrap());
    assert!(base::Relay::new(&theirs).is_ok() && base::Relay::new(&own).is_err());
    assert_eq!((read(&own), read(&theirs)), (None, REFUSED));
    let made = keys::generated(&mut Meter::new(5), &p, Seeds::Fixed("base"));
    let theirs = base::describe(&p.row().base, &[made.description[354..].to_vec()][..0]).unwrap();
    let theirs = [&theirs[..], &made.description[354..]].concat();
    assert!(keys::load(&made.description, &made.disks[0], &made.certificate).is_ok());
    let kid = base::named(&made.disks[0]).unwrap().1;
    assert_eq!(base::load(&theirs, (&kid, 0), &made.disks[0], &made.certificate).err(), REFUSED);
    assert!(base::load(&made.description, (&kid, 0), &made.disks[0], &made.certificate).is_err());
}

/// This crate runs parts of the base, so new rules there take new bytes here. A line holds the three bytes of the base
/// and the bytes with helpers online and ahead. A change adds a line, and the list TAKEN of the base gains its bytes.
#[test]
fn new_rules_of_the_base_take_new_bytes() {
    use pingo::bound::Form::{Bound, Late};
    const BYTES: [[u8; 5]; 1] = [[1, 2, 3, 4, 5]];
    let r = row(Ramp, false, 5, 3);
    let base = pingo::keygen::describe(&r.base, &[]).unwrap();
    let (online, ahead) = (keys::plan(&r), Plan::ahead(&r, 3, &keys::lists(&r)).unwrap());
    let last = BYTES[BYTES.len() - 1];
    assert_eq!([base[0], Bound.byte(), Late.byte(), online.bytes()[0], ahead.bytes()[0]], last);
    // The own bytes stand nowhere else, unless lines above have them beside the same plain byte.
    let others = BYTES.iter().flat_map(|line| &line[..if line[0] == last[0] { 3 } else { 5 }]);
    assert!(last[3] != last[4] && others.filter(|x| last[3..].contains(x)).count() == 0);
}

/// A description on a row with these approvers and lists, written with no test.
fn written(r: &Row, approvers: usize, lists: &[u64]) -> Vec<u8> {
    let mut out = keys::plan(r).bytes()[..354].to_vec();
    out[4..6].copy_from_slice(&(approvers as u16).to_le_bytes());
    lists.iter().for_each(|x| out.extend_from_slice(&x.to_le_bytes()));
    [out, enrolled(r.base.n).concat()].concat()
}

/// What Plan::new and a reader of the description say, which must agree.
fn listed(r: &Row, approvers: usize, lists: &[u64]) -> Option<Abort> {
    let (new, bytes) = (Plan::new(r, approvers, lists).err(), written(r, approvers, lists));
    let from_bytes = Relay::new(&bytes).err();
    assert_eq!(new.is_some(), from_bytes.is_some());
    new
}

/// (G0) (b).
#[test]
fn approvers_number_from_f_plus_one_to_n() {
    for r in [row(Ramp, false, 5, 3), row(Triangle, true, 7, 4), row(Teams, false, 19, 9)] {
        let (b, lists) = (r.base, keys::lists(&r));
        for t0 in [b.f + 1, b.t, b.n] {
            assert_eq!(listed(&r, t0, &lists), None);
            assert_eq!(Plan::read(&mut Reader::new(&written(&r, t0, &lists))).unwrap().approvers(), t0);
        }
        for t0 in [0, b.f, b.n + 1, 256 + b.f + 1] {
            assert_eq!(listed(&r, t0, &lists), REFUSED, "{t0}");
        }
        let p = Plan::new(&r, b.f + 1, &lists).unwrap();
        let (low, top) = ((1u64 << (b.f + 1)) - 1, 1u64 << (b.n - 1));
        assert!(p.approving(low, p.all()) && p.approving(low >> 1 | top, p.all()));
        assert!(
            !p.approving(low >> 1, p.all())
                && !p.approving(low | top, p.all())
                && !p.approving(low >> 1 | top << 1, p.all())
        );
    }
}

/// (G0) (b) under the form 129: a closed key needs T_0 <= T < N, has one encoding, and differs from the open key in
/// the form alone.
#[test]
fn a_closed_key_needs_holders_outside_and_few_approvers() {
    let closed = |r: &Row, t0: usize| {
        let mut bytes = written(r, t0, &keys::lists(r));
        bytes[1] = 129;
        let (made, read) =
            (Plan::new(r, t0, &keys::lists(r)).and_then(Plan::close), Plan::read(&mut Reader::new(&bytes)));
        assert!(made == read && Relay::new(&bytes).err() == read.as_ref().err().copied());
        read.inspect(|p| assert!(bytes.starts_with(&p.bytes()) && !p.is_open() && p.approvers() == t0)).err()
    };
    for r in &ROWS {
        let (b, outside) = (r.base, r.base.t < r.base.n);
        assert_eq!(keys::plan(r).is_open(), outside);
        if b.t < 17 {
            assert_eq!(
                [closed(r, b.f + 1), closed(r, b.t)],
                [if outside { None } else { REFUSED }; 2],
                "{r:?}"
            );
            assert_eq!([closed(r, b.f), closed(r, b.t + 1), closed(r, b.n + 1)], [REFUSED; 3], "{r:?}");
        }
    }
    let (open, keys) = (plan(Teams, false, 19, 9), enrolled(19));
    let shut = open.clone().close().unwrap();
    let (one, two) = (keygen::describe(&open, &keys).unwrap(), keygen::describe(&shut, &keys).unwrap());
    let differ: Vec<_> = (0..one.len()).filter(|&at| one[at] != two[at]).collect();
    assert!(differ == [1] && (one[1], two[1]) == (1, 129) && keygen::digest(&one) != keygen::digest(&two));
    assert!(shut != open && shut.clone().close() == Ok(shut.clone()));
    for form in (0..=255).filter(|&x| x != 1 && x != 129) {
        let other = [&two[..1], &[form], &two[2..]].concat();
        assert_eq!(Plan::read(&mut Reader::new(&other)).err(), REFUSED, "{form}");
    }
    // (A2): approvers of a closed key are signers.
    let (signers, inside, away) = ((1 << 13) - 1, 0b111_1111 << 6, 0b111_1111 << 7);
    assert!(shut.approving(inside, signers) && open.approving(inside, signers));
    assert!(!shut.approving(away, signers) && open.approving(away, signers));
    assert!(!shut.approving(inside >> 7, signers) && !shut.approving(inside | 1, signers));
}

/// A record and a string of a closed key are refused under the open description and the other way round, and a store
/// of a closed key approves nothing from outside (A5).
#[test]
fn a_closed_key_loads_under_its_own_description() {
    let open = plan(Teams, false, 19, 9);
    let both = [open.clone(), open.close().unwrap()];
    let made = both.map(|p| keys::generated(&mut Meter::new(19), &p, Seeds::Fixed("closed")));
    for (own, other, shut) in [(&made[0], &made[1], false), (&made[1], &made[0], true)] {
        let store = keys::load(&own.description, &own.disks[18], &own.certificate).unwrap();
        let approval = Outside {
            did: own.group.did,
            kid: own.group.kid,
            party: 18,
            ctx: Vec::new(),
            message: Vec::new(),
        };
        assert_eq!(store.group().plan.is_open(), !shut);
        assert_eq!(store.approve(&1u64.to_le_bytes(), &approval).err(), if shut { REFUSED } else { None });
        assert_eq!(
            keygen::verify(&other.description, &own.group.kid, &own.record, &own.certificate).err(),
            REFUSED
        );
        assert_eq!(keys::load(&other.description, &own.disks[18], &own.certificate).err(), REFUSED);
    }
}

/// (G0) (c): the count of teams, none empty, members below N, no two meet, and each party lies in one.
#[test]
fn teams_part_the_holders() {
    let r = row(Teams, false, 19, 9);
    let good = keys::lists(&r);
    let change = |f: &dyn Fn(&mut Vec<u64>)| {
        let mut lists = good.clone();
        f(&mut lists);
        listed(&r, 7, &lists)
    };
    assert_eq!(change(&|_| {}), None);
    assert_eq!(change(&|l| l.swap(0, 8)), None);
    assert_eq!(change(&|l| (l[0], l[1]) = (0b1, 0b1110)), None);
    assert_eq!(change(&|l| (l[0], l[1]) = (0, 0b1111)), REFUSED);
    assert_eq!(change(&|l| (l[7], l[8]) = (l[7] | l[8], 0)), REFUSED);
    assert_eq!(change(&|l| l[8] |= 1 << 19), REFUSED);
    assert_eq!(change(&|l| l[8] ^= 3 << 18), REFUSED);
    assert_eq!(change(&|l| l[0] |= 1 << 63), REFUSED);
    assert_eq!(change(&|l| l[1] |= 1), REFUSED);
    assert_eq!(change(&|l| l[8] |= 1), REFUSED);
    assert_eq!(change(&|l| l[8] ^= 1 << 18), REFUSED);
    assert_eq!(change(&|l| l[0] ^= 1), REFUSED);
    assert_eq!(change(&|l| l[7] |= l.pop().unwrap()), REFUSED);
    assert_eq!(change(&|l| l.splice(0..1, [1, 2]).for_each(drop)), REFUSED);
    assert_eq!(change(&|l| l.clear()), REFUSED);
    assert_eq!(listed(&row(Ramp, false, 5, 3), 3, &[0b11111]), REFUSED);
    // The level follows the largest team once it passes T - f.
    for (first, level) in [(7, 7), (8, 8), (11, 11)] {
        let mut lists: Vec<u64> = (0..8).map(|m| 1 << (first + m)).collect();
        lists[7] |= (1 << 19) - (1 << (first + 7));
        lists.push((1 << first) - 1);
        let p = Plan::new(&r, 7, &lists).unwrap();
        assert_eq!((p.widest(), p.level()), (first, level));
    }
}

/// (G0) (d).
#[test]
fn pairs_and_a_triangle_part_the_holders() {
    for stock in [false, true] {
        let r = row(Triangle, stock, 7, 4);
        assert_eq!(listed(&r, 4, &[0b11, 0b1100, 0b111_0000]), None);
        assert_eq!(listed(&r, 4, &[0b100_0001, 0b1_0010, 0b10_1100]), None);
        let bad: [&[u64]; 9] = [
            &[0b111, 0b1_1000, 0b110_0000],
            &[0b1, 0b1110, 0b111_0000],
            &[0b11, 0b1_1100, 0b110_0000],
            &[0b1, 0b110, 0b111_1000],
            &[0b11, 0b110, 0b111_0000],
            &[0b11, 0b1100, 0b11_1000],
            &[0b11, 0b1100, 0b1011_0000],
            &[0b1111, 0b111_0000],
            &[0b11, 0b1100, 0b11_0000, 0b100_0000],
        ];
        bad.iter().for_each(|lists| assert_eq!(listed(&r, 4, lists), REFUSED, "{lists:?}"));
    }
    let p = Plan::new(&row(Triangle, false, 7, 4), 4, &[0b100_0001, 0b1_0010, 0b10_1100]).unwrap();
    let pieces = [(0b100_0001, 0), (0b1_0010, 1), (0b1100, 2), (0b10_0100, 2), (0b10_1000, 3)];
    assert_eq!((p.pieces().unwrap(), p.widest(), p.level()), (pieces.to_vec(), 2, 4));
}

/// (G0) (e), (G1) and the lengths of keys.
#[test]
fn lasting_keys_are_tested() {
    for p in small() {
        let keys = enrolled(5);
        let change = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
            let mut other = keys.clone();
            f(&mut other);
            keygen::describe(&p, &other)
        };
        for (j, l) in (0..5).flat_map(|j| (0..5).map(move |l| (j, l))).filter(|(j, l)| j != l) {
            for part in [0..2592, 2592..4160] {
                let copy = |k: &mut Vec<Vec<u8>>| k[j][part.clone()].copy_from_slice(&keys[l][part.clone()]);
                assert_eq!(Relay::new(&change(&copy).unwrap()).err(), REFUSED, "{j} {l}");
            }
        }
        for j in 0..5 {
            assert_eq!(read(&change(&|k| k[j][2592..2594].fill(0xff)).unwrap()), REFUSED);
        }
        let start =
            |d: Vec<u8>, i: usize| KeyGen::start(&[1; 64], &keygen::digest(&d), i, &d, &[9; 64]).err();
        let other = keygen::enrol(&[7; 64]);
        assert_eq!(start(change(&|_| {}).unwrap(), 1), None);
        // The did beside the seed is that of another description, or differs in its first or last byte.
        let (d, second) = (change(&|_| {}).unwrap(), change(&|k| k.swap(3, 4)).unwrap());
        let under = |served: [u8; 64], d: &[u8]| KeyGen::start(&[1; 64], &served, 1, d, &[9; 64]).err();
        let (did, next) = (keygen::digest(&d), keygen::digest(&second));
        assert_eq!([under(did, &d), under(next, &second)], [None; 2]);
        assert_eq!([under(did, &second), under(next, &d)], [REFUSED; 2]);
        for at in [0, 63] {
            assert_eq!(under(core::array::from_fn(|b| did[b] ^ u8::from(b == at)), &d), REFUSED);
        }
        assert_eq!([start(change(&|_| {}).unwrap(), 2), start(change(&|_| {}).unwrap(), 5)], [REFUSED; 2]);
        assert_eq!(start(change(&|k| k.swap(1, 2)).unwrap(), 1), REFUSED);
        assert_eq!(start(change(&|k| k[1][..2592].copy_from_slice(&other[..2592])).unwrap(), 1), REFUSED);
        assert_eq!(start(change(&|k| k[1][2592..].copy_from_slice(&other[2592..])).unwrap(), 1), REFUSED);
        assert_eq!(start(change(&|k| k[1][4159] ^= 1).unwrap(), 1), REFUSED);
        // One byte moves from the keys of one party to those of the next, a party lacks, and one is too many.
        let moved = |k: &mut Vec<Vec<u8>>| {
            let last = k[3].pop().unwrap();
            k[4].insert(0, last);
        };
        assert_eq!(change(&moved).err(), MALFORMED);
        assert_eq!(
            [change(&|k| drop(k.pop())).err(), change(&|k| k.push(other.clone())).err()],
            [MALFORMED; 2]
        );
        let good = change(&|_| {}).unwrap();
        for len in [0, 353, good.len() - 4160, good.len() - 1, good.len() + 1] {
            let mut cut = good.clone();
            cut.resize(len, 0);
            assert_eq!(read(&cut), MALFORMED, "{len}");
        }
    }
}

/// A run in which one bit of the reply after a step changes, at one party or at all. It gives the refusal, and the
/// last step at which party 2 sent a message.
fn changed(p: &Plan, step: usize, only: Option<usize>, at: isize) -> (Option<String>, usize) {
    flipped(p, step, only, at, 1)
}

/// The same for another bit of the byte.
fn flipped(p: &Plan, step: usize, only: Option<usize>, at: isize, bit: u8) -> (Option<String>, usize) {
    let last = std::rc::Rc::new(std::cell::Cell::new(0));
    let (mut meter, seen) = (Meter::new(p.row().base.n), last.clone());
    meter.tamper(move |hop, mut bytes| {
        if hop.step == step && only.is_none_or(|i| i == hop.party) && !hop.from_party {
            let place = at.rem_euclid(bytes.len() as isize) as usize;
            bytes[place] ^= bit;
        }
        if hop.party == 2 && hop.from_party {
            seen.set(hop.step);
        }
        Some(bytes)
    });
    (keys::make(&mut meter, p, Seeds::Fixed("changed"), 0).err(), last.get())
}

/// (G2) to (G8): one changed bit in any part of a reply ends the run, at the receiver's next test or, for a padded
/// value of another party, at Load.
#[test]
fn a_changed_reply_ends_the_run() {
    let (test, refused) = (Some("Aborted(Test)".to_string()), Some("Aborted(Refused)".to_string()));
    for p in small() {
        let entry = if p.row().stock { 4480 } else { 8000 };
        assert_eq!(changed(&p, 9, None, 0), (None, 4));
        // Another's cm, the own cm at both ends, a ciphertext, a sealed seed and a tag.
        let first = [
            (0, &test),
            (128, &refused),
            (191, &refused),
            (320, &test),
            (320 + 1568, &test),
            (-32, &test),
            (-1, &test),
        ];
        for (at, why) in first {
            assert_eq!(changed(&p, 1, Some(2), at), (why.clone(), 0), "{at}");
        }
        // A coin, the own coin and a same; another's com and both ends of its cov; the first, the own and the last sd;
        // signatures. The party signs only where the change passes its own tests.
        let coins = [
            (2, 0, 1),
            (2, 128, 1),
            (2, -32, 1),
            (2, -1, 1),
            (3, 0, 3),
            (3, 30, 3),
            (3, 63, 3),
            (3, 64, 4),
            (3, entry - 2, 4),
        ];
        let later = [(4, 0, 3), (4, 128, 3), (4, -1, 3), (5, 0, 4), (5, 2 * 4627, 4), (5, -100, 4)];
        for (step, at, last) in coins.into_iter().chain(later) {
            assert_eq!(changed(&p, step, Some(2), at), (test.clone(), last), "{step} {at}");
        }
        for (step, last) in [(1, 0), (2, 1)] {
            assert_eq!(flipped(&p, step, Some(2), -9, 0x80), (test.clone(), last), "the top bit of a tag");
        }
        for at in [0, 30, 63, 64, 2000, entry - 1].map(|at| 2 * entry + at) {
            assert_eq!(changed(&p, 3, Some(2), at), (refused.clone(), 2), "{at}");
        }
    }
}

/// The same tests at each place. A change in a list goes to all parties alike, so that only the named test can stop
/// the run.
#[test]
fn the_tests_reach_each_place() {
    let (test, refused) = (Some("Aborted(Test)".to_string()), Some("Aborted(Refused)".to_string()));
    let p = plan(Triangle, false, 7, 4);
    let groups = p.seeded().unwrap();
    let dealer = |m: usize| keys::members(groups[m])[m % 4];
    assert_eq!(changed(&p, 9, None, 0).0, None);
    for to in [0, 3, 6] {
        let mut end = 448;
        for (a, j) in (0..7).filter(|&j| j != to).enumerate() {
            let count = (0..groups.len()).filter(|&m| dealer(m) == j && (groups[m] >> to) & 1 == 1).count();
            end += 1568 + 32 * count as isize + 32;
            assert_eq!(changed(&p, 1, Some(to), end - 1 - 10 * (a as isize % 4)).0, test, "tag {to} {j}");
            assert_eq!(changed(&p, 2, Some(to), 448 + 38 * a as isize).0, test, "same {to} {j}");
        }
    }
    for j in 0..7 {
        for (step, at) in [(2, 64 * j + 63), (4, 64 * j + 63), (5, 4627 * j + 100)] {
            assert_eq!(changed(&p, step, None, at).0, test, "{step} {j}");
        }
        for (step, at) in [(1, 64 * j), (3, 8000 * j), (3, 8000 * j + 7999)] {
            assert_eq!(changed(&p, step, Some(j as usize), at).0, refused, "{step} {j}");
        }
    }
}

/// One party holds a description with other lists or another T_0. Its digests and tags name its did, so the run ends
/// before any coin opens.
#[test]
fn parties_on_two_descriptions_make_no_key() {
    let (r, keys) = (row(Triangle, false, 5, 3), enrolled(5));
    let describe = |t0, lists: &[u64]| keygen::describe(&Plan::new(&r, t0, lists).unwrap(), &keys).unwrap();
    let first = describe(3, &[0b11, 0b11100]);
    for (other, ends) in [
        (first.clone(), false),
        (describe(4, &[0b11, 0b11100]), true),
        (describe(3, &[0b101, 0b11010]), true),
    ] {
        let of = |i: usize| if i == 4 { &other } else { &first };
        let start =
            |i: usize| KeyGen::start(&[i as u8; 64], &keygen::digest(of(i)), i, of(i), &[3; 64]).unwrap();
        let (runs, sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
        let replies = Relay::new(&first).unwrap().round(&sent).unwrap();
        for (k, reply) in runs.into_iter().zip(replies) {
            assert_eq!(k.reply(&reply).err(), if ends { TEST } else { None });
        }
    }
}

/// Each call of round 1 starts a new run on its bytes, and a reply for one run fails at another.
#[test]
fn a_reply_serves_one_run_and_round() {
    let description = keygen::describe(&plan(Ramp, false, 5, 3), &enrolled(5)).unwrap();
    let start = |i: usize, fresh: u8| {
        KeyGen::start(&[i as u8; 64], &keygen::digest(&description), i, &description, &[fresh; 64]).unwrap()
    };
    let sent: Vec<_> = (0..5).map(|i| start(i, 1).1).collect();
    let replies = Relay::new(&description).unwrap().round(&sent).unwrap();
    assert!(start(0, 1).1 == sent[0] && start(0, 2).1[..64] != sent[0][..64]);
    assert_eq!(start(0, 2).0.reply(&replies[0]).err(), REFUSED);
    let Ok(Next::Send(second, _)) = start(0, 1).0.reply(&replies[0]) else { panic!("round 2") };
    assert_eq!(second.reply(&replies[0]).err(), MALFORMED);
}

/// Recorded digests and parcels pass (G2) at a new run on the same description, and (G4) stops them. Under another
/// description around the same holder they fail at once.
#[test]
fn recorded_parcels_give_no_key() {
    let (p, keys) = (plan(Ramp, false, 5, 3), enrolled(5));
    let description = keygen::describe(&p, &keys).unwrap();
    let start = |d: &[u8], i: usize, fresh: u8| {
        KeyGen::start(&[i as u8; 64], &keygen::digest(d), i, d, &[fresh; 64]).unwrap()
    };
    let (runs, sent): (Vec<_>, Vec<_>) = (0..5).map(|i| start(&description, i, 1)).unzip();
    let mut relay = Relay::new(&description).unwrap();
    let first = relay.round(&sent).unwrap();
    let step = |(k, m): (KeyGen, &Vec<u8>)| match k.reply(m) {
        Ok(Next::Send(_, out)) => out,
        _ => panic!("round 2"),
    };
    let second = relay.round(&runs.into_iter().zip(&first).map(step).collect::<Vec<_>>()).unwrap();
    let replay = |d: &[u8], fresh: u8| {
        let (k, sent) = start(d, 0, fresh);
        let Next::Send(k, out) = k.reply(&[&sent[..64], &first[0][64..]].concat()).map_err(|e| (2, e))?
        else {
            panic!()
        };
        k.reply(&[&out[..64], &second[0][64..]].concat()).map(|_| ()).map_err(|e| (3, e))
    };
    let others = [&keys[..1], &(5..9).map(|i| keygen::enrol(&[i; 64])).collect::<Vec<_>>()].concat();
    assert_eq!(replay(&description, 1), Ok(()));
    assert_eq!(replay(&description, 2), Err((3, Abort::Test)));
    assert_eq!(replay(&keygen::describe(&p, &others).unwrap(), 1), Err((2, Abort::Test)));
}

/// (G8) and (G9) at Load and at a verifier. A failure changes nothing, and a second Load gives the same values.
#[test]
fn load_and_verify_test_record_string_and_certificate() {
    for p in small() {
        let made = keys::generated(&mut Meter::new(5), &p, Seeds::Fixed("load"));
        let second = keys::make(&mut Meter::new(5), &p, Seeds::Fixed("load"), 9).unwrap();
        let (d, record, certificate) = (&made.description, &made.record, &made.certificate);
        let len = if p.row().stock { 4704 } else { 8224 };
        assert_eq!((record.len(), made.disks[0].len()), (len, 2 + len + 6 * 32 + 32));
        for (i, named) in made.named.iter().enumerate() {
            assert_eq!((named.0, named.1, &named.2), (i, made.group.kid, record));
            let store = keys::load(d, &made.disks[i], certificate).unwrap();
            assert!(store.party() == i && store.group().kid == made.group.kid);
            assert!(store.held() == made.stores[i].held());
        }
        let verify = |r: &[u8], c: &[u8]| keygen::verify(d, &pingo::key::kid(r), r, c).err();
        assert_eq!([verify(record, certificate), verify(&second.record, &second.certificate)], [None; 2]);
        // A second certified key is refused under the kid of the first, and so is a key under another first or last byte.
        assert_eq!(keygen::verify(d, &made.group.kid, &second.record, &second.certificate).err(), REFUSED);
        for at in [0, 63] {
            let mut other = made.group.kid;
            other[at] ^= 1;
            assert_eq!(keygen::verify(d, &other, record, certificate).err(), REFUSED);
        }
        assert_eq!([verify(record, &second.certificate), verify(&second.record, certificate)], [TEST; 2]);
        assert_eq!(keys::load(d, &made.disks[0], &second.certificate).err(), TEST);
        assert_eq!(
            [verify(&record[1..], certificate), verify(&[record, &[0][..]].concat(), certificate)],
            [MALFORMED; 2]
        );
        for at in [0, 64, 128, 192, 256, 288, len - 1] {
            let (mut other, mut string) = (record.clone(), made.disks[1].clone());
            other[at] ^= 1;
            string[2 + at] ^= 1;
            assert_eq!([verify(&other, certificate), keys::load(d, &string, certificate).err()], [TEST; 2]);
        }
        // The same keys under another T_0: all signatures verify, and the record names another description.
        let mut other = d.clone();
        other[4] = 4;
        assert_eq!(keygen::verify(&other, &made.group.kid, record, certificate).err(), REFUSED);
        assert_eq!(keys::load(&other, &made.disks[0], certificate).err(), REFUSED);
        // The string of another run or party under the name of this file, and this string under a kid that differs in
        // its first or last byte.
        let filed =
            |kid, i, m: &keys::Made, j: usize| keygen::load(d, (kid, i), &m.disks[j], &m.certificate).err();
        let (first, other) = (&made.group.kid, &second.group.kid);
        assert_eq!(
            [filed(first, 0, &made, 0), filed(first, 1, &made, 1), filed(other, 0, &second, 0)],
            [None; 3]
        );
        assert_eq!(
            [filed(first, 0, &second, 0), filed(first, 0, &made, 1), filed(first, 256, &made, 0)],
            [REFUSED; 3]
        );
        let near = [0, 63].map(|at| core::array::from_fn(|b| first[b] ^ u8::from(b == at)));
        assert_eq!([filed(&near[0], 0, &made, 0), filed(&near[1], 0, &made, 0)], [REFUSED; 2]);
        // A string that is cut, or has the seeds of another run.
        for cut in [0, 1, len + 1, len + 33, len + 2 + 6 * 32 + 31] {
            assert!(keygen::load(d, (first, 0), &made.disks[0][..cut], certificate).is_err());
        }
        let mixed = [&made.disks[0][..2 + len], &second.disks[0][2 + len..]].concat();
        assert_eq!(keys::load(d, &mixed, certificate).err(), TEST);
        assert_eq!(keygen::named(d, &made.disks[0][..len + 1]).err(), MALFORMED);
    }
}

/// A record names did, has its length on each law and holds t below q.
#[test]
fn a_record_names_its_description() {
    for p in small() {
        let steps = vec![0; if p.row().stock { 0 } else { 2816 }];
        let names = [&[1; 64], &[2; 64], &[3; 64], &[4; 64]];
        let record = |t| pingo::key::record(names, &[5; 32], &steps, &[[t; 256]; 6]);
        let g = Group::dealt(&p, &[1; 64], &record(ring::Q - 1)).unwrap();
        assert_eq!((g.sid, g.salt, g.public.rho), ([2; 64], [4; 64], [5; 32]));
        for at in [0, 30, 63] {
            let mut other = [1; 64];
            other[at] = 0x81;
            assert_eq!(Group::dealt(&p, &other, &record(0)).err(), REFUSED);
        }
        assert_eq!(Group::dealt(&p, &[1; 64], &record(ring::Q)).err(), MALFORMED);
        assert_eq!(Group::dealt(&p, &[1; 64], &[record(0), vec![0]].concat()).err(), MALFORMED);
        let g = std::sync::Arc::new(g);
        let new = |party, count: usize| Store::dealt(g.clone(), party, vec![0; 32 * count]).err();
        assert_eq!([new(4, 6), new(5, 6), new(4, 5), new(4, 7)], [None, REFUSED, MALFORMED, MALFORMED]);
    }
}

/// A store refuses these sets, and so does the rule on places, which the coordinator reads too.
fn refused(store: &Store, set: &[usize], active: &[usize]) {
    let both = [store.key(set, active).err(), store.group().places(set, active).err()];
    assert_eq!(both, [REFUSED; 2], "{set:?} {active:?}");
}

/// Section 5 and (A1): the signer set, the named set and the order of places.
#[test]
fn a_store_tests_signer_set_and_named_set() {
    let ramp = keys::deal(&plan(Ramp, false, 5, 3), &[3; 64]).unwrap().0;
    let all = [0, 1, 2, 3, 4];
    assert_eq!(ramp[2].key(&all, &[]).unwrap().order(), all);
    let g = ramp[2].group();
    assert_eq!(
        [g.slot(3, 0), g.slot(3, 2), g.slot(3, 5), g.slot(3, usize::MAX)],
        [Some(2), None, None, None]
    );
    assert_eq!([4, 5, 64].map(|i| g.plan.rests(i).unwrap().len()), [6, 0, 0]);
    let sets: [&[usize]; 6] = [
        &[0, 1, 2, 3],
        &[0, 1, 2, 3, 5],
        &[1, 0, 2, 3, 4],
        &[0, 2, 2, 3, 4],
        &[0, 1, 2, 3, 68],
        &[0, 1, 2, 3, 4, 5],
    ];
    sets.iter().for_each(|set| refused(&ramp[2], set, &[]));
    refused(&ramp[2], &all, &[0, 1, 2]);
    refused(&ramp[2], &all, &[0]);

    let triangle = keys::deal(&plan(Triangle, true, 5, 3), &[3; 64]).unwrap().0;
    let key = triangle[2].key(&all, &[1, 3, 4]).unwrap();
    assert_eq!((key.order(), key.place(), key.party()), (&[1, 3, 4, 0, 2][..], 4, 2));
    assert_eq!((key.set(), key.active(), key.turns().len()), (&all[..], &[1, 3, 4][..], 1));
    assert!(key.turns()[0].is_none() && triangle[4].key(&all, &[1, 3, 4]).unwrap().turns()[0].is_some());
    let named: [&[usize]; 8] =
        [&[], &[0, 1, 2], &[2, 3, 4], &[0, 2], &[0, 2, 3, 4], &[3, 1, 4], &[1, 3, 3, 4], &[1, 3, 68]];
    named.iter().for_each(|a| refused(&triangle[2], &all, a));

    // Teams of 4, 4, 4, 4, 4 and 5.
    let teams = keys::deal(&plan(Teams, false, 25, 6), &[3; 64]).unwrap().0;
    let (set, active) = ([0, 1, 5, 6, 8, 12, 16, 23, 24], [1, 5, 8, 12, 16, 24]);
    assert_eq!(teams[6].key(&set, &active).unwrap().order(), [1, 5, 8, 12, 16, 24, 0, 6, 23]);
    assert_eq!(teams[7].key(&set, &active).err(), REFUSED);
    let named: [&[usize]; 5] = [
        &[1, 5, 9, 12, 16, 24],
        &[0, 1, 8, 12, 16, 24],
        &[1, 5, 8, 12, 16],
        &[1, 5, 8, 12, 16, 23, 24],
        &[1, 5, 6, 12, 16, 24],
    ];
    named.iter().for_each(|a| refused(&teams[6], &set, a));
    refused(&teams[6], &[0, 1, 5, 6, 8, 12, 16, 24, 25], &active);
    refused(&teams[6], &set[1..], &active);
    refused(&teams[6], &[0, 1, 2, 5, 6, 8, 12, 16, 23, 24], &active);
}

/// A signer refuses a set in which its rest fails the key check, and an idle signer runs no check.
#[test]
fn a_store_runs_the_key_check() {
    let (p, all) = (plan(Triangle, true, 5, 3), [0, 1, 2, 3, 4]);
    let fails = |seed: &u8| {
        let stores = keys::deal(&p, &[*seed; 64]).unwrap().0;
        let sets = [[0, 2, 3], [0, 2, 4], [0, 3, 4]];
        let found = sets.iter().flat_map(|a| a[1..].iter().map(move |&i| (i, a)));
        let (i, a) = found.clone().find(|&(i, a)| stores[i].key(&all, a).is_err())?;
        let idle = sets.iter().find(|a| !a.contains(&i)).unwrap();
        Some((stores[i].key(&all, a).err(), stores[i].key(&all, idle).err()))
    };
    assert_eq!((0..255).find_map(|s| fails(&s)), Some((Some(Abort::Own), None)));
}
