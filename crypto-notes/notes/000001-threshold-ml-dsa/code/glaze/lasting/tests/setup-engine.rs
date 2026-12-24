//! The set-up: honest runs give the store of Lemma T, and each test of the table refuses beside a twin that passes.
#[allow(dead_code)]
#[path = "common/setup.rs"]
mod common;
use common::{Stop, changed, run};
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::{COLUMNS, DEGREE, Form};
use glaze_lasting::setup::shape::Shape;
use glaze_lasting::setup::{Coordinator, DESIGN, Party, Request, Spot, links, view};
use glaze_lasting::store::{Loaded, Store};
use glaze_lasting::zq::{self, Zq, lagrange};
use glaze_lasting::{code, deal};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_core::field::{Fp, P};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort as Engines;
use moulin_mpc::parties::Parties;
use moulin_mpc::ring::I192;
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::wire::{common_to, len, private_to, sent_by};
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

const SEEDS: Seeds = Seeds::Fixed("glaze-lasting/set-up");
/// The form of the runs that always take the lattice engine.
const WHOLE: Form = Form::small(2, 4);

/// The engine of the runs: the plain one, or the lattice engine in a build where SETUP_LATTICE is set.
trait Picks {
    type Engine: glaze_lasting::setup::Allowed + Send;
}
impl Picks for [(); 0] {
    type Engine = Plain;
}
impl Picks for [(); 1] {
    type Engine = Lattice;
}
type Used = <[(); option_env!("SETUP_LATTICE").is_some() as usize] as Picks>::Engine;

struct Desk {
    members: Vec<Member>,
    request: Request,
    crs: Crs,
    form: Form,
}

fn desk(t: usize, n: usize, form: Form) -> Desk {
    let members = deal::members(t, n, &[3; 32]);
    let (request, mut crs) = (Request::new(members[0].key(), t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    Desk { members, request, crs, form }
}

/// The value at x of the polynomial through the shares of a set.
fn at(stores: &[Box<Store>], set: &[usize], x: i64) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; view(&stores[0]).0.len()];
    for (place, &j) in set.iter().enumerate() {
        let weight = lagrange(set, place, x);
        out.iter_mut().zip(view(&stores[j]).0).for_each(|(a, b)| *a += weight * *b);
    }
    out
}

/// Parts (b), (c) and (d) of Lemma T. It gives v.
fn sound(d: &Desk, stores: &[Box<Store>]) -> Vec<i64> {
    let (t, n, rank) = (d.members[0].threshold(), stores.len(), d.form.rank());
    let first = Vec::from_iter(0..t);
    for j in t..n {
        assert!(at(stores, &first, j as i64 + 1) == view(&stores[j]).0, "the degree is below T");
    }
    let v: Vec<i64> = at(stores, &first, 0).iter().map(|x| x.centred().low_i64()).collect();
    assert!(at(stores, &first, 0).iter().zip(&v).all(|(x, &y)| *x == Zq::from_i64(y)));
    let zeros = v[..d.form.keyed()].iter().filter(|x| **x == 0).count();
    assert!(v[..d.form.keyed()].iter().all(|x| x.abs() <= 1) && zeros.abs_diff(128 * rank) < 40 * rank);
    let mut entry = rank;
    for a in 0..rank {
        for b in a..rank {
            let mut product = [0i64; DEGREE];
            for x in 0..DEGREE * DEGREE {
                let (i, j) = (x / DEGREE, x % DEGREE);
                let term = v[DEGREE * a + i] * v[DEGREE * b + j];
                product[(i + j) % DEGREE] += if i + j < DEGREE { term } else { -term };
            }
            assert!(product == v[DEGREE * entry..DEGREE * (entry + 1)], "tr is the product");
            entry += 1;
        }
    }
    let roots: HashSet<&[u8]> =
        stores.iter().flat_map(|s| view(s).1.iter().flat_map(|p| p.roots.chunks(32))).collect();
    assert_eq!(roots.len(), COLUMNS * n * (n - 1));
    for j in 0..n {
        let rows = code::encode(&view(&stores[j]).0[..d.form.keyed()]);
        for h in (0..n).filter(|&h| h != j) {
            let (p, q) =
                (&view(&stores[j]).1[h - (h > j) as usize], &view(&stores[h]).2[j - (j > h) as usize]);
            assert!(p.tags.rows == d.form.rows() && q.keys.rows == d.form.rows());
            for x in 0..COLUMNS * rows.rows {
                let digit = Zq::from_u64(q.held.digits[x / rows.rows] as u64);
                assert!(q.keys.data[x] == digit * rows.data[x] - p.tags.data[x], "key = digit value - tag");
            }
        }
    }
    v
}

fn honest<E: glaze_lasting::setup::Allowed + Send>(t: usize, n: usize, form: Form) -> Meter {
    let (d, mut meter) = (desk(t, n, form), Meter::new(n));
    meter.begin(Phase::Keygen);
    let (stores, name) = run::<E>(&mut meter, &d.crs, &d.members, &d.request, SEEDS, 0).expect("a store");
    sound(&d, &stores);
    assert_eq!(meter.of(Phase::Keygen).rounds, 24);
    for (store, member) in stores.into_iter().zip(&d.members) {
        assert_eq!(*store.name(), name);
        let (bytes, marks) = store.write();
        assert_eq!(Loaded::settled(member, &bytes, &marks).expect("it loads").marked(), Ok(Vec::new()));
    }
    meter
}

#[test]
fn honest_runs_give_the_store() {
    honest::<Used>(3, 5, Form::small(2, 3));
    honest::<Used>(4, 4, Form::small(1, 2));
    honest::<Used>(2, 6, Form::small(3, 1));
}

#[test]
fn the_lattice_engine_gives_the_store() {
    honest::<Lattice>(3, 4, WHOLE);
}

type Cheat<'a, E = Used> = &'a mut dyn FnMut(&mut [Party<E>]);

/// The round at which a play ends and the reasons of the parties that refuse, or None if all store.
fn play<E: glaze_lasting::setup::Allowed + Send>(
    d: &Desk,
    cheat: Cheat<E>,
    change: common::Change,
) -> Option<(usize, Vec<Abort>)> {
    let mut meter = Meter::new(d.members.len());
    let end = changed::<E>(&mut meter, &d.crs, &d.members, &d.request, SEEDS, 0, cheat, change);
    let (round, why): Stop = end.err()?;
    Some((round, why.into_iter().map(|x| x.1.expect("an abort")).collect()))
}

/// A play of the coordinator in one round, on the replies by party.
fn lie(d: &Desk, at: usize, change: impl Fn(usize, &mut Vec<u8>)) -> Option<(usize, Vec<Abort>)> {
    let mut each = |round, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        replies.iter_mut().enumerate().filter(|_| round == at).for_each(|(h, reply)| change(h, reply));
    };
    play::<Used>(d, &mut |_| (), &mut each)
}

/// A play of party 1.
fn cheat(d: &Desk, change: impl Fn(Spot, &mut [Zq]) + Send + Clone + 'static) -> Option<(usize, Vec<Abort>)> {
    play::<Used>(d, &mut |parties| parties[1].bend(Box::new(change.clone())), &mut |_, _, _| ())
}

/// Adds 1 to one value at one spot.
fn bump(at: Spot, place: usize) -> impl Fn(Spot, &mut [Zq]) + Send + Clone {
    move |spot, x| {
        if spot == at {
            x[place] += Zq::ONE;
        }
    }
}

/// Adds to value x of a vector of this many bits a value, from byte at on.
fn add(bytes: &mut [u8], at: usize, bits: usize, x: usize, by: u64) {
    let (start, mut carry) = (8 * at + bits * x, by as u128);
    carry <<= start % 8;
    for b in bytes[start / 8..].iter_mut() {
        carry += *b as u128;
        *b = carry as u8;
        carry >>= 8;
    }
}

/// Sets value x of such a vector.
fn set(bytes: &mut [u8], at: usize, bits: usize, x: usize, to: u64) {
    for e in 0..bits {
        let place = 8 * at + bits * x + e;
        bytes[place / 8] = bytes[place / 8] & !(1 << (place % 8)) | ((to >> e & 1) as u8) << (place % 8);
    }
}

/// Adds a residue to residue x of the sums of step 3.
fn shift(d: &Desk, reply: &mut [u8], x: usize, by: Zq) {
    let size = zq::bytes(d.form.dealt());
    let (mut sums, mut out) = (zq::unpack(&reply[..size], d.form.dealt()).expect("sums"), Vec::new());
    sums[x] += by;
    zq::pack(&sums, &mut out);
    reply[..size].copy_from_slice(&out);
}

fn small() -> Desk {
    desk(3, 5, Form::small(1, 4))
}

#[test]
fn a_start_tests_task_member_count_and_bytes() {
    let d = small();
    let task = |r: &Request| Coordinator::<Used>::new(r).1;
    let start = |crs, m, task: &[u8], count, byte| {
        Party::<Used>::start(crs, m, &d.request, task, count, &[byte; 64]).err()
    };
    let (own, key) = (task(&d.request), d.members[0].key());
    assert_eq!(start(&d.crs, &d.members[0], &own, 1023, 1), None);
    assert_eq!(start(&d.crs, &d.members[0], &own, 1024, 1), Some(Abort::Task));
    assert_eq!(start(&d.crs, &d.members[0], &own, 0, 0), Some(Abort::Bytes));
    let bare = Crs::new();
    assert_eq!(start(&bare, &d.members[0], &own, 0, 1), Some(Abort::Task));
    let mut other = Crs::new();
    Request::new(&[9; 64], 3, 5, d.form).expect("a request").expand(&mut other);
    assert_eq!(start(&other, &d.members[0], &own, 0, 1), Some(Abort::Task));
    for (key, t, n, form) in [
        (&[9; 64], 3, 5, d.form),
        (key, 2, 5, d.form),
        (key, 3, 6, d.form),
        (key, 3, 5, Form::small(2, 4)),
        (key, 3, 5, Form::small(1, 3)),
    ] {
        let other = task(&Request::new(key, t, n, form).expect("a request"));
        assert_eq!(start(&d.crs, &d.members[0], &other, 0, 1), Some(Abort::Task));
    }
    let pairs = |n: u8| Vec::from_iter((1..=n).map(|j| [j; 32]));
    let made = |key, t, n| Member::made(key, 0, t, &pairs(n)).expect("a member");
    assert_eq!(start(&d.crs, &made(*key, 3, 5), &own, 0, 1), None);
    for other in [made([9; 64], 3, 5), made(*key, 2, 5), made(*key, 3, 6)] {
        assert_eq!(
            Party::<Used>::start(&d.crs, &other, &d.request, &own, 0, &[1; 64]).err(),
            Some(Abort::Task)
        );
    }
    for (t, n, fits) in
        [(1, 4, false), (2, 3, false), (5, 4, false), (2, 33, false), (2, 4, true), (32, 32, true)]
    {
        assert_eq!(Request::new(key, t, n, d.form).is_ok(), fits);
    }
    let nonce =
        |count, byte| Party::<Used>::start(&d.crs, &d.members[0], &d.request, &own, count, &[byte; 64]);
    let nonces = [(0, 1), (1, 1), (0, 2)].map(|(count, byte)| nonce(count, byte).expect("a start").1);
    assert!(nonces[0] != nonces[1] && nonces[0] != nonces[2]);
}

#[test]
fn a_refusal_ends_the_run() {
    let d = small();
    let task = Coordinator::<Used>::new(&d.request).1;
    let start =
        || Party::<Used>::start(&d.crs, &d.members[0], &d.request, &task, 0, &[1; 64]).expect("a start");
    let (mut party, nonce) = start();
    let reply = [nonce, vec![7; 256]].concat();
    assert_eq!(party.round(&d.crs, &reply[1..]).err(), Some(Abort::Form));
    assert_eq!(party.round(&d.crs, &reply).err(), Some(Abort::Engine(Engines::OutOfTurn)));
    assert_eq!(start().0.round(&Crs::new(), &reply).err(), Some(Abort::Task));
    assert!(start().0.round(&d.crs, &reply).is_ok());
}

#[test]
fn each_reply_has_its_length_and_the_own_entries() {
    let d = small();
    for round in [0, 3, 10, 11, 15, 20] {
        assert_eq!(
            lie(&d, round, |h, r| r.extend(&[0][..(h == 2) as usize])),
            Some((round, vec![Abort::Form]))
        );
    }
    let (own, lifted) = (vec![Abort::Engine(Engines::OwnEntry)], 44 * d.form.dealt() / 8);
    let only = |round, byte: usize| lie(&d, round, move |h, r| r[byte] ^= (h == 0) as u8);
    for (round, byte) in [(0, 0), (10, lifted), (10, lifted + 128), (20, 0), (22, 405)] {
        assert_eq!(only(round, byte), Some((round, own.clone())), "{round}");
    }
}

#[test]
fn the_engine_comes_first() {
    let d = small();
    for at in [0, 550] {
        assert_eq!(lie(&d, 3, |_, r| r[at..at + 6].fill(0)), Some((3, vec![Abort::Square; 5])));
    }
    // 7 has no root.
    for x in [0, 300, 511] {
        assert_eq!(lie(&d, 3, |_, r| set(r, 0, 44, x, 7)), Some((3, vec![Abort::Square; 5])), "{x}");
    }
    // The reference string is tested again in later rounds.
    let (replies, task) =
        ([0, 1].map(|round| seen::<Used>(&d, round, &mut |_| ())), Coordinator::<Used>::new(&d.request).1);
    let fresh = SEEDS.get("set-up", 0, 0);
    let mut party =
        Party::<Used>::start(&d.crs, &d.members[0], &d.request, &task, 0, &fresh).expect("a start").0;
    assert!(party.round(&d.crs, &replies[0][1][0]).is_ok());
    assert_eq!(party.round(&Crs::new(), &replies[1][1][0]).err(), Some(Abort::Task));
    for x in [0, 256, 256 + 3 * 267] {
        let (round, why) = lie(&d, 4, |_, r| add(r, 0, 44, x, 1)).expect("a refusal");
        assert!(round < 10 && why == [Abort::Engine(Engines::Openings); 5], "{round} {why:?}");
    }
}

/// A play of the coordinator on the lattice engine at 3 of 4. It flips one bit of the first value of a field, in the
/// replies to all parties or to party 0 alone. Numbers below zero count fields and bits from the end.
fn flip(round: usize, field: isize, bit: isize, all: bool) -> Option<(usize, Vec<Abort>)> {
    let (d, shape) = (desk(3, 4, WHOLE), Shape { form: WHOLE, threshold: 3, parties: 4 });
    let parties = Parties { kind: Kind::Batch, signers: vec![1, 2, 3, 4], new: 0 };
    let fields = shape.fields::<Lattice>(round, &shape.layout());
    let field = field.rem_euclid(fields.len() as isize) as usize;
    let bits = fields[field].common_in(&parties)[0].bits as isize;
    let at = 8 * len(&common_to(&fields[..field], &parties, 0)) + bit.rem_euclid(bits) as usize;
    let mut each = |now, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        let told = &mut replies[..if all { 4 } else { 1 }];
        told.iter_mut().filter(|_| now == round).for_each(|r| r[at / 8] ^= 1 << (at % 8));
    };
    play::<Lattice>(&d, &mut |_| (), &mut each)
}

#[test]
fn the_lattice_engine_tests_uploads_key_and_projections() {
    use Engines::{Echo, JointKey, OwnEntry, Projection};
    let all = |round, why| Some((round, vec![Abort::Engine(why); 4]));
    // The reply to the upload lists commitments and Ua, and sums the ciphertexts, Ka, Kb, Ub, Ca, Cb and Cm.
    assert_eq!(flip(1, 1, 0, false), Some((1, vec![Abort::Engine(OwnEntry)])));
    assert_eq!(flip(1, 2, 0, false), all(2, Echo));
    assert_eq!([flip(1, -6, 0, true), flip(1, -5, 0, true)], [all(2, JointKey), all(2, JointKey)]);
    // The joint key bears a small error, if all parties get it.
    assert_eq!([flip(2, 1, -1, true), flip(2, 1, 0, true)], [all(2, JointKey), None]);
    assert_eq!(flip(2, 1, 0, false), all(5, Echo));
    for projection in 1..4 {
        assert_eq!(flip(3, projection, -1, true), all(3, Projection), "{projection}");
    }
    assert_eq!(flip(3, 0, 0, true), Some((3, vec![Abort::Square; 4])));
}

#[test]
fn the_lattice_engine_finds_false_sums_in_its_final_check() {
    use Engines::{Claim, Link, Openings, Response};
    // A ciphertext, Ub, a projection and an opened value.
    for (round, field, why) in [(1, 2, Claim), (1, -4, Response), (3, 1, Link), (4, 0, Openings)] {
        assert_eq!(flip(round, field, 0, true), Some((8, vec![Abort::Engine(why); 4])), "{round} {field}");
    }
}

#[test]
fn the_lattice_engine_tests_claims_and_responses() {
    use Engines::{Claim, MacCheck, Response};
    let all = |round, why| Some((round, vec![Abort::Engine(why); 4]));
    // The 36 claims come first, and the first move of the joint key is field 40. It bears a small error.
    assert_eq!(flip(6, 0, 0, true), all(8, Claim));
    assert_eq!([flip(6, 40, -3, true), flip(6, 40, 0, true)], [all(8, Response), None]);
    assert_eq!(flip(8, 1, 0, true), all(8, Response));
    // The MAC key of this engine finds a false lift.
    assert_eq!(flip(10, 0, 0, true), all(23, MacCheck));
}

#[test]
fn false_sums_of_the_hand_over_end_the_first_run() {
    let (d, at) = (small(), 44 * 512 / 8 + 5 * 256);
    assert_eq!(
        lie(&d, 10, |h, r| r[at..at + 6 * (h == 0) as usize].fill(255)),
        Some((10, vec![Abort::Form]))
    );
    // Party 0 is the holder toward party 1 and the grower toward party 2.
    for x in [0, 216, 1296 + 7] {
        assert_eq!(
            lie(&d, 10, |h, r| add(r, at, 44, x, (h == 0) as u64)),
            Some((12, vec![Abort::Transfer])),
            "{x}"
        );
    }
}

#[test]
fn the_tie_holds_the_lift_and_the_deal() {
    let d = small();
    let all = |why| vec![why; 5];
    // One o at all parties: the MAC finds it on sk, and nothing tests tr.
    assert_eq!(lie(&d, 10, |_, r| add(r, 0, 44, 5, 1)), Some((23, all(Abort::Engine(Engines::MacCheck)))));
    assert_eq!(lie(&d, 10, |_, r| add(r, 0, 44, 300, 1)), None);
    assert_eq!(lie(&d, 10, |h, r| add(r, 0, 44, 300, (h == 0) as u64)), Some((11, vec![Abort::Tag; 3])));
    assert_eq!(lie(&d, 11, |h, r| r[..17 * (h == 0) as usize].fill(255)), Some((11, vec![Abort::Form])));
    let (set, e) = ([0, 1, 2, 3, 4], &d);
    let over = |j| lagrange(&set, j, 0).inverse();
    let one = |by: Zq| move |h, r: &mut Vec<u8>| shift(e, r, 5, if h == 0 { by } else { Zq::ZERO });
    assert_eq!(lie(&d, 11, one(over(0) * Zq::from_u64(P))), Some((20, all(Abort::LaneBound))));
    assert_eq!(lie(&d, 11, one(over(0))), Some((22, all(Abort::Tie))));
    // Two errors that cancel at 0 leave all claims true, and the dual word finds them.
    let two = |h, r: &mut Vec<u8>| shift(e, r, 5, [over(0), -over(1), Zq::ZERO][usize::min(h, 2)]);
    assert_eq!(lie(&d, 11, two), Some((22, all(Abort::Tie))));
    // A polynomial of degree below T with a small value at 0 passes all but the MAC, and with 0 there it passes.
    let line = |zero: u64| move |h, r: &mut Vec<u8>| shift(e, r, 5, Zq::from_u64(zero + 9 * (h as u64 + 1)));
    assert_eq!(lie(&d, 11, line(1)), Some((23, all(Abort::Engine(Engines::MacCheck)))));
    assert_eq!(lie(&d, 11, line(0)), None);
}

/// An offset x^T on all shares meets the last of the N - T coefficients alone.
#[test]
fn the_dual_word_finds_each_degree_from_the_threshold_on() {
    for (t, n) in [(2, 5), (3, 7)] {
        let d = desk(t, n, Form::small(1, 1));
        let e = &d;
        let power = |x: u32| move |h, r: &mut Vec<u8>| shift(e, r, 5, Zq::from_u64((h as u64 + 1).pow(x)));
        assert_eq!(lie(&d, 11, power(t as u32 - 1)), None);
        for degree in t as u32..n as u32 {
            assert_eq!(lie(&d, 11, power(degree)), Some((22, vec![Abort::Tie; n])), "{t} {n} {degree}");
        }
    }
}

#[test]
fn links_are_tested_before_they_are_read() {
    let d = small();
    for round in [11, 12, 15, 18] {
        let change = |h, r: &mut Vec<u8>| *r.last_mut().expect("bytes") ^= (h == 4 - round % 2) as u8;
        assert_eq!(lie(&d, round, change), Some((round, vec![Abort::Tag])), "{round}");
    }
}

#[test]
fn trees_and_differences_are_tested_under_a_true_tag() {
    // Party 0 proves toward party 1 in round 15, as holder, and toward party 2 in round 18, as grower. The play seals
    // its changed message anew.
    let d = small();
    let (shape, all) = (Shape { form: d.form, threshold: 3, parties: 5 }, [0, 1, 2, 3, 4]);
    let with = |when: usize, h: usize, at: usize, count: usize| {
        let (mut shadow, task) = Coordinator::<Used>::new(&d.request);
        let (mut sid, size) = ([0; 64], shape.linked(when, 0, h));
        let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            messages.iter().enumerate().for_each(|(i, m)| shadow.take(i, m).expect("a message"));
            shadow.close().expect("replies");
            if round == 0 {
                sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]);
            } else if round == when {
                let (ends, digest) = ([0, h].map(|i| Pairs::new(&d.members[i], &all)), shadow.digest());
                let inner = links::open(&ends[1], &sid, &digest, 0, when as u8, &replies[h][..size]);
                let mut inner = inner.expect("a true tag");
                inner[at..at + count].fill(255);
                let sealed = links::seal(&ends[0], &sid, &digest, h, when as u8, &inner);
                replies[h][..size].copy_from_slice(&sealed);
            }
        };
        play::<Used>(&d, &mut |_| (), &mut each)
    };
    for (when, h) in [(15, 1), (18, 2)] {
        let rows = shape.turn(when, when == 18) + shape.trees();
        assert_eq!(with(when, h, 0, 0), None);
        assert_eq!(with(when, h, rows - 4, 4), Some((when, vec![Abort::Transfer])));
        assert_eq!(with(when, h, rows, 17), Some((when, vec![Abort::Form])));
        assert_eq!(with(when, h, rows, 4), Some((20, vec![Abort::Column])));
    }
}

#[test]
fn rows_are_words_and_alike_toward_all() {
    let d = small();
    let (places, others) = (d.form.rows() + 3, vec![Abort::Column; 4]);
    for (row, column) in [(0, 30), (places - 4, 0), (places - 3, 11), (places - 2, 12)] {
        let at = column * places + row;
        let change = bump(Spot::Rows(12), at);
        assert_eq!(cheat(&d, change), Some((20, others.clone())), "{row} {column}");
    }
    let last = play::<Used>(
        &d,
        &mut |parties| parties[4].bend(Box::new(bump(Spot::Rows(12), 0))),
        &mut |_, _, _| (),
    );
    assert_eq!(last, Some((20, others.clone())));
    let at = 31 * places - 1;
    let change = bump(Spot::Rows(12), at);
    assert_eq!(cheat(&d, change), Some((22, others.clone())));
    // Another word toward those who are served second: the tags no longer fit at those served first.
    let change = move |spot, x: &mut [Zq]| {
        (0..31).filter(|_| spot == Spot::Rows(16)).for_each(|c| x[c * places] += Zq::ONE);
    };
    assert_eq!(cheat(&d, change), Some((20, vec![Abort::Column; 2])));
    assert_eq!(cheat(&d, bump(Spot::Sums, 30)), Some((20, vec![Abort::Column; 2])));
    for round in [20, 22] {
        let change = bump(Spot::Listed(round), 3);
        let (at, mut why) = cheat(&d, change).expect("a refusal");
        why.retain(|x| *x != Abort::Tie);
        assert_eq!((at, why), (round, others.clone()));
    }
}

#[test]
fn claims_meet_rows_bound_and_mac() {
    let d = small();
    let (places, all) = (d.form.rows() + 3, |why| vec![why; 5]);
    let mask = |claimed: u64, held: u64| {
        let mut word = vec![Zq::ZERO; 12];
        word[2] = Zq::from_u64(held);
        let word = code::encode(&word).row(0);
        move |spot, x: &mut [Zq]| match spot {
            Spot::Mask => x[2] += Zq::from_u64(claimed),
            Spot::Rows(12) => (0..31).for_each(|c| x[c * places + places - 3] += word[c]),
            _ => (),
        }
    };
    assert_eq!(cheat(&d, mask(1, 0)), Some((22, all(Abort::Tie))));
    assert_eq!(cheat(&d, mask(0, P)), Some((22, all(Abort::Tie))));
    assert_eq!(cheat(&d, mask(1, 1)), Some((23, all(Abort::Engine(Engines::MacCheck)))));
    assert_eq!(cheat(&d, mask(P, P)), None);
    assert_eq!(cheat(&d, mask(P << 14, P << 14)), Some((20, all(Abort::LaneBound))));
    let under = |spot, x: &mut [Zq]| x[2] -= Zq::from_u64(if spot == Spot::Mask { P << 14 } else { 0 });
    assert_eq!(cheat(&d, under), Some((20, all(Abort::LaneBound))));
    let tied = bump(Spot::Tied, 0);
    assert_eq!(cheat(&d, tied), Some((22, all(Abort::Tie))));
    // The sums of the claims follow five lists of 198 bytes, at 47 bits a limb.
    assert_eq!(lie(&d, 20, |_, r| add(r, 990, 47, 3, 1)), Some((22, all(Abort::Tie))));
    assert_eq!(lie(&d, 20, |_, r| add(r, 990, 47, 5, 1)), Some((20, all(Abort::LaneBound))));
    assert_eq!(
        lie(&d, 20, |h, r| add(r, 990, 47, 3, (h == 0) as u64)),
        Some((21, all(Abort::Engine(Engines::Echo))))
    );
}

#[test]
fn the_bound_on_claims_holds_at_its_edge() {
    let (d, all) = (small(), |why| vec![why; 5]);
    let bound = Shape { form: d.form, threshold: 3, parties: 5 }.bound();
    let (inside, past) = (Some((22, all(Abort::Tie))), Some((20, all(Abort::LaneBound))));
    for (lane, w, end) in
        [(0, bound, &inside), (11, -bound, &inside), (11, bound + 1, &past), (0, -bound - 1, &past)]
    {
        let limb = |i: usize| Zq::from_i128(w).value().shr(44 * i as u32).0[0] & ((1 << 44) - 1);
        let claim = |_, r: &mut Vec<u8>| (0..3).for_each(|i| set(r, 990, 47, 3 * lane + i, limb(i)));
        assert_eq!(lie(&d, 20, claim), *end, "{lane} {w}");
    }
}

#[test]
fn openings_have_their_form_tags_and_commitments() {
    let d = small();
    for (round, list) in [(20, 2 * 198), (20, 4 * 198), (22, 405 + 2 * 380), (22, 405 + 4 * 380)] {
        let wide = |h, r: &mut Vec<u8>| r[list..list + 17 * (h == 3) as usize].fill(255);
        assert_eq!(lie(&d, round, wide), Some((round, vec![Abort::Form])));
    }
    for (round, list) in [(20, 0), (22, 405)] {
        for back in [1, 1 + 3 * 96] {
            let tag = |h, r: &mut Vec<u8>| *r.iter_mut().nth_back(back - 1).expect("bytes") ^= (h == 0) as u8;
            assert_eq!(lie(&d, round, tag), Some((round, vec![Abort::Tag])));
        }
        let wide = |h, r: &mut Vec<u8>| r[list..list + 17 * (h == 3) as usize].fill(255);
        assert_eq!(lie(&d, round, wide), Some((round, vec![Abort::Form])));
        assert_eq!(lie(&d, round, |h, r| r[list] ^= (h == 3) as u8), Some((round, vec![Abort::Column])));
    }
    for round in [19, 21, 23] {
        let last = |h, r: &mut Vec<u8>| *r.last_mut().expect("bytes") ^= (h == 0) as u8;
        assert_eq!(lie(&d, round, last), Some((round, vec![Abort::Engine(Engines::Echo)])));
    }
    for (byte, round) in [(0, 19), (128, 21)] {
        let end = play::<Used>(&d, &mut |parties| parties[1].spoil(byte), &mut |_, _, _| ());
        assert_eq!(end, Some((round, vec![Abort::Engine(Engines::Opening); 5])));
    }
}

#[test]
fn the_coordinator_refuses_other_forms() {
    let d = small();
    let (mut hub, _) = Coordinator::<Used>::new(&d.request);
    assert_eq!([hub.take(5, &[0; 64]), hub.take(0, &[0; 65])], [Err(Abort::State), Err(Abort::Form)]);
    assert_eq!(hub.take(0, &[0; 64]), Ok(()));
    assert_eq!(hub.take(0, &[0; 64]), Err(Abort::Engine(Engines::Message)));
    assert_eq!(hub.close().err(), Some(Abort::State));
    // The part for the last partner ends where the links begin.
    let shape = Shape { form: d.form, threshold: 3, parties: 5 };
    let links = |step| (1..5).map(|h| shape.linked(step, 0, h)).sum::<usize>();
    let first = [(10, 44 * 512 / 8 + 256), (11, 0), (20, 0), (22, 81 + 128)].map(|(step, at)| (step, Ok(at)));
    for (step, at) in first.into_iter().chain([10, 11].map(|step| (step, Err(links(step))))) {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut bytes| {
            if hop.from_party && hop.party == 0 && hop.step == step {
                let byte = at.unwrap_or_else(|links| bytes.len() - links - 17);
                bytes[byte..byte + 17].fill(255);
            }
            Some(bytes)
        });
        let end = run::<Used>(&mut meter, &d.crs, &d.members, &d.request, SEEDS, 0).err();
        assert_eq!(end, Some((step, vec![(usize::MAX, Some(Abort::Form))])));
    }
}

/// The messages and replies of one round of a run.
fn seen<E: glaze_lasting::setup::Allowed + Send>(d: &Desk, at: usize, cheat: Cheat<E>) -> [Vec<Vec<u8>>; 2] {
    let mut out = [Vec::new(), Vec::new()];
    let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        if round == at {
            out = [messages.to_vec(), replies.to_vec()];
            replies[0].clear();
        }
    };
    play(d, cheat, &mut each);
    out
}

fn values(bytes: &[u8], count: usize) -> Vec<i64> {
    let all = moulin_core::pack::read_values::<Fp>(&bytes[..(44 * count).div_ceil(8)]);
    all[..count].iter().map(|x| x.centred()).collect()
}

#[test]
fn pads_and_covers_move_what_they_hide() {
    // The key of parties 1 and 2 changes, which leaves all digests of the plain engine as they are. The lattice engine
    // pads its joint key before it cuts the low bits, so its digests move.
    let with = |pair: u8| {
        let key =
            |i: usize, j: usize| [if i * j == 2 { pair } else { (1 + 8 * i.min(j) + i.max(j)) as u8 }; 32];
        let member =
            |i| Member::made([5; 64], i, 3, &Vec::from_iter((0..5).map(|j| key(i, j)))).expect("a member");
        let (request, mut crs) =
            (Request::new(&[5; 64], 3, 5, Form::small(1, 4)).expect("a request"), Crs::new());
        request.expand(&mut crs);
        let d = Desk { members: (0..5).map(member).collect(), request, crs, form: Form::small(1, 4) };
        seen::<Plain>(&d, 10, &mut |_| ())
    };
    let (a, b, shape) = (with(200), with(201), Shape { form: Form::small(1, 4), threshold: 3, parties: 5 });
    assert!(a[1][0] == b[1][0] && a[0][0] == b[0][0], "the sums stay");
    let moved = |at: usize, count| {
        let (x, y) = (values(&a[0][1][at..], count), values(&b[0][1][at..], count));
        Vec::from_iter(x.iter().zip(&y).map(|(x, y)| x != y))
    };
    assert!(moved(0, 512).iter().all(|x| *x), "the pad of the lift");
    let mut at = 44 * 512 / 8 + 256;
    for h in [0, 2, 3, 4] {
        let (found, mut x) = (moved(at, shape.handed(h)), 0);
        for j in (0..5).filter(|&j| j != h) {
            let plain = if shape.grows(h, j) { 270 } else { 216 };
            let part = &found[x..x + shape.handed_for(h, j)];
            assert!(part.iter().enumerate().all(|(y, moved)| *moved == (h == 2 || y >= plain)), "{h} {j}");
            x += part.len();
        }
        at += (44 * shape.handed(h)).div_ceil(8);
    }
    // The covers of the two directions move apart. Both vectors begin with values under no pad.
    let step = |from: usize, at: usize| {
        let (x, y) = (values(&a[0][from][at..], 200), values(&b[0][from][at..], 200));
        Vec::from_iter(x.iter().zip(&y).map(|(x, y)| (x - y).rem_euclid(P as i64)))
    };
    let second = 44 * 512 / 8 + 256 + (44 * shape.handed(0)).div_ceil(8);
    assert!(step(1, second).iter().zip(step(2, second)).all(|(x, y)| *x != y));
    // T dealers add a mask of Chain(13) to each value.
    let o = values(&a[1][1], 512);
    let spread = (o.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / 512.0 / 3.0).sqrt();
    assert!((spread / 125_171_899_005.0 - 1.0).abs() < 0.12, "{spread}");
}

#[test]
fn points_are_new_in_each_run() {
    // At N = T a share is o, the points of all other dealers and the own value. With old points, two shares would
    // differ by o and a known multiple of the short masks.
    let d = desk(4, 4, Form::small(1, 2));
    let share = |count| {
        let mut o = Vec::new();
        let mut each = |round, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if round == 10 {
                o = values(&replies[0], 512);
            }
        };
        let made = changed::<Used>(
            &mut Meter::new(4),
            &d.crs,
            &d.members,
            &d.request,
            SEEDS,
            count,
            &mut |_| (),
            &mut each,
        );
        let stores = made.expect("a store").0;
        Vec::from_iter(view(&stores[0]).0.iter().zip(o).map(|(f, o)| *f - Zq::from_i64(o)))
    };
    // The weight of the point 0 at 1, among 0, 2, 3 and 4, is 1/4.
    let apart = share(0)
        .iter()
        .zip(share(1))
        .map(|(a, b)| ((*a - b) * Zq::from_u64(4)).centred())
        .collect::<Vec<_>>();
    assert!(apart.iter().all(|x| x.above(I192::pow2(100)) != 0));
}

#[test]
fn masks_stand_in_rows_and_claims() {
    let (d, kept) = (small(), Arc::new(Mutex::new(Vec::new())));
    let places = d.form.rows() + 3;
    let mut watch = |parties: &mut [Party<Used>]| {
        for (i, party) in parties.iter_mut().enumerate() {
            let kept = kept.clone();
            party.bend(Box::new(move |spot, x| match spot {
                Spot::Tied if i == 1 => x.fill(Zq::ZERO),
                Spot::Rows(12) if i == 2 => {
                    (0..x.len()).filter(|y| y % places < places - 2).for_each(|y| x[y] = Zq::ZERO)
                }
                Spot::Rows(13) | Spot::Mask => kept.lock().expect("a lock").push((i, spot, x.to_vec())),
                _ => (),
            }));
        }
    };
    let (sent, kept) = (seen::<Used>(&d, 20, &mut watch)[0].clone(), kept.lock().expect("a lock"));
    let of = |i, spot| &kept.iter().find(|x| x.0 == i && x.1 == spot).expect("kept").2;
    let row = |i, r| Vec::from_iter((0..31).map(|c| of(i, Spot::Rows(13))[c * places + r]));
    let totals = Vec::from_iter((0..5).map(|i| code::total(&row(i, places - 1)[..23])));
    assert!(totals.iter().all(|x| x.any() != 0) && totals.iter().fold(Zq::ZERO, |a, b| a + *b) == Zq::ZERO);
    assert!(
        code::extend(&row(0, places - 1)[..23])[..] == row(0, places - 1)[..]
            && row(0, places - 2) != row(1, places - 2)
    );
    assert!(code::extend_row(&row(0, places - 1)[..12])[..] != row(0, places - 1)[..]);
    assert!(
        zq::unpack(&sent[2][..198], 12).expect("a list") == row(2, places - 2)[..12],
        "M_0 has the weight 1"
    );
    let (claims, y) = (zq::unpack(&sent[1][198..396], 12).expect("claims"), of(1, Spot::Mask));
    assert!(claims.iter().zip(y).all(|(a, b)| a != b), "the pad on the claims");
    let sizes = Vec::from_iter(y.iter().map(|x| x.centred().low_i128().abs()));
    assert!(sizes.iter().all(|x| *x < 1 << 54) && sizes.iter().any(|x| *x > 1 << 50));
}

#[test]
fn the_tie_opens_under_its_mask() {
    // With all other rows at zero, R is M.
    let (d, kept) = (small(), Arc::new(Mutex::new(Vec::new())));
    let (places, seen_by) = (d.form.rows() + 3, kept.clone());
    let bend = move |spot, x: &mut [Zq]| {
        if spot == Spot::Rows(12) {
            (0..x.len()).filter(|y| y % places < places - 1).for_each(|y| x[y] = Zq::ZERO);
            *seen_by.lock().expect("a lock") = Vec::from_iter((0..23).map(|c| x[c * places + places - 1]));
        }
    };
    let sent = seen::<Used>(&d, 22, &mut |parties| parties[1].bend(Box::new(bend.clone())));
    let (r, m) = (zq::unpack(&sent[0][1][209..209 + 380], 23).expect("a list"), kept.lock().expect("a lock"));
    assert!(r == *m && m.iter().all(|x| x.any() != 0));
}

/// Bytes sent and received by the mean party, from the lengths that each run enforces.
fn bytes(t: usize, n: usize) -> [f64; 2] {
    let shape = Shape { form: Form::LATE, threshold: t, parties: n };
    let parties = Parties { kind: Kind::Batch, signers: (1..=n as u8).collect(), new: 0 };
    let (layout, mut sum) = (shape.layout(), [0, 0]);
    for (round, i) in (0..24).flat_map(|r| (0..n).map(move |i| (r, i))) {
        let fields = shape.fields::<Lattice>(round, &layout);
        sum[0] += len(&sent_by(&fields, &parties, i));
        sum[1] += len(&common_to(&fields, &parties, i)) + len(&private_to(&fields, &parties, i));
        for h in (0..n).filter(|&h| h != i) {
            sum[0] += shape.linked(round, i, h) + (round == 10) as usize * (44 * shape.handed(h)).div_ceil(8);
            sum[0] += if round == 11 && !shape.near(i, h) { zq::bytes(shape.dealt_by(i).len()) } else { 0 };
            sum[1] += shape.linked(round, h, i);
        }
        sum[1] +=
            [(44 * shape.handed(i)).div_ceil(8), zq::bytes(shape.sums()), 0][round.wrapping_sub(10).min(2)];
    }
    sum.map(|x| x as f64 / n as f64 / 1e6)
}

#[test]
fn layouts_bounds_and_bytes_are_those_of_the_proof() {
    let shape = |t, n| Shape { form: Form::LATE, threshold: t, parties: n };
    let size = |n| (shape(2, n).layout().ciphertexts(), shape(2, n).layout().pairs());
    assert_eq!([size(4), size(25), size(26), size(32)], [(23, 33), (23, 33), (32, 53), (32, 53)]);
    let wide = shape(2, 32);
    let pairs = (0..32).flat_map(|h| (0..h).map(move |j| (j, h)));
    let places = pairs.flat_map(|(j, h)| (0..54 * 9).map(move |x| (j, h, x / 9, x % 9)));
    let places: HashSet<usize> = places.map(|(j, h, s, c)| wide.grouped(j, h, s, c)).collect();
    let (first, end) = (wide.source(2 * 8192 + wide.triangle()), wide.layout().fresh().end);
    assert!(places.len() == 496 * 54 * 9 && places.iter().all(|x| first <= *x && *x < end));
    for (n, bits) in [(19, 55.7), (25, 55.9)] {
        assert!(((shape(2, n).bound() as f64).log2() - bits).abs() < 0.05);
    }
    for (t, n, printed) in [(17, 25, [37.4, 24.3]), (13, 19, [30.8, 21.2]), (17, 32, [52.0, 30.1])] {
        let counted = bytes(t, n);
        println!("{t} of {n}: {counted:?}");
        assert!((0..2).all(|x| (counted[x] / printed[x] - 1.0).abs() < 0.01), "{counted:?}");
    }
}
