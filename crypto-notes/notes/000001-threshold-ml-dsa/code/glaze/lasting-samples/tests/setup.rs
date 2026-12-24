//! The set-up: honest runs give the store of Lemma X8, and each test of the table refuses beside a twin that passes.
#[allow(dead_code)]
#[path = "common/setup.rs"]
mod common;
use common::{Stop, changed, fit, run};
use glaze::draw::Draw;
use glaze_lasting_samples::deal;
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::error::Abort;
use glaze_lasting_samples::inner::{Label, Use, Vectors, inner};
use glaze_lasting_samples::lanes::prefix_bytes;
use glaze_lasting_samples::member::Member;
use glaze_lasting_samples::params::{COLUMNS, DEGREE, Form};
use glaze_lasting_samples::samples::unpack;
use glaze_lasting_samples::setup::leaves::{Sums, label, residue, sums};
use glaze_lasting_samples::setup::shape::{OPENED, Shape};
use glaze_lasting_samples::setup::{Allowed, Coordinator, DESIGN, Party, Request, Spot, view};
use glaze_lasting_samples::store::{Loaded, Store};
use glaze_lasting_samples::trees::{Names, leaves};
use glaze_lasting_samples::wide::{self, Modulus, Q2};
use glaze_lasting_samples::zq::{self, Zq, lagrange};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_core::gauss::tables::WIDE;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort as Engines;
use moulin_mpc::parties::Parties;
use moulin_mpc::ring::I192;
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::wire::{common_to, len, private_to, sent_by};
use num_bigint::{BigInt, Sign};
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

const SEEDS: Seeds = Seeds::Fixed("glaze-samples/set-up");
const SMALL: Form = Form::small(1, 1, [2, 2]);
/// The form of the runs that always take the lattice engine.
const WHOLE: Form = Form::small(2, 1, [2, 2]);
/// The places of Y, M and the masks at the small form.
const Y: usize = 256;
const M: usize = Y + 12;

/// The engine of the runs: the plain one, or the lattice engine in a build where SETUP_LATTICE is set.
trait Picks {
    type Engine: Allowed + Send;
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

/// Parts (b), (c) and (d) of Lemma X8.
fn sound(d: &Desk, stores: &[Box<Store>]) {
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
    fit(d.form, stores);
    let tags: HashSet<&[i32]> =
        stores.iter().flat_map(|s| view(s).2.iter().flat_map(|p| p.long.chunks(d.form.long()))).collect();
    let digits: HashSet<&[i32]> =
        stores.iter().flat_map(|s| view(s).3.iter().map(|q| &q.digits[..])).collect();
    assert!(tags.len() == COLUMNS * n * (n - 1) && digits.len() == n * (n - 1));
    let own = Vec::from_iter(stores.iter().flat_map(|s| view(s).1.iter().map(|&x| x as f64)));
    assert!((spread(&own) / 13.2 - 1.0).abs() < 0.1 && view(&stores[0]).1 != view(&stores[1]).1);
}

fn spread(x: &[f64]) -> f64 {
    (x.iter().map(|x| x * x).sum::<f64>() / x.len() as f64).sqrt()
}

fn honest<E: Allowed + Send>(t: usize, n: usize, form: Form) -> Meter {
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
    honest::<Used>(3, 5, Form::small(2, 2, [3, 1]));
    honest::<Used>(4, 4, Form::small(1, 1, [6, 5]));
    honest::<Used>(2, 6, Form::small(3, 1, [1, 1]));
}

#[test]
fn the_lattice_engine_gives_the_store() {
    honest::<Lattice>(3, 4, WHOLE);
}

type Cheat<'a, E = Used> = &'a mut dyn FnMut(&mut [Party<E>]);

/// The round at which a play ends and the reasons of the parties that refuse, or None if all store.
fn play(d: &Desk, cheat: Cheat, change: common::Change) -> Option<(usize, Vec<Abort>)> {
    play_after(d, 0, cheat, change)
}

/// The same after so many earlier starts.
fn play_after<E: Allowed + Send>(
    d: &Desk,
    count: u64,
    cheat: Cheat<E>,
    change: common::Change,
) -> Option<(usize, Vec<Abort>)> {
    let mut meter = Meter::new(d.members.len());
    let end = changed::<E>(&mut meter, &d.crs, &d.members, &d.request, SEEDS, count, cheat, change);
    let (round, why): Stop = end.err()?;
    Some((round, why.into_iter().map(|x| x.1.expect("an abort")).collect()))
}

/// The draws of party 1 in its first start.
fn draws_of_one(d: &Desk, task: &[u8], sid: &[u8; 64]) -> Draws {
    let (mut parts, fresh) = ([0; 192], SEEDS.get::<64>("set-up", 1, 0));
    Draw::new("glaze-samples/setup-start", &[d.members[1].own(), &[1], task, &[0; 8], &fresh])
        .fill(&mut parts);
    Draws::new(&parts[128..].try_into().expect("64 bytes"), sid)
}

/// A play of the coordinator in one round, on the replies by party.
fn lie(d: &Desk, at: usize, change: impl Fn(usize, &mut Vec<u8>)) -> Option<(usize, Vec<Abort>)> {
    let mut each = |round, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        replies.iter_mut().enumerate().filter(|_| round == at).for_each(|(h, reply)| change(h, reply));
    };
    play(d, &mut |_| (), &mut each)
}

/// A play of party 1, which proves to parties 2 and 4 in round 15, and to parties 0 and 3 in round 18.
fn cheat(d: &Desk, change: impl Fn(Spot) + Send + Clone + 'static) -> Option<(usize, Vec<Abort>)> {
    play(d, &mut |parties| parties[1].bend(Box::new(change.clone())), &mut |_, _, _| ())
}

/// Adds to one value before its sample, and again, or only, before the claims.
fn bump(place: usize, sampled: u64, claimed: u64) -> impl Fn(Spot) + Send + Clone {
    move |spot| match spot {
        Spot::Values(12, x) => x[place] += Zq::from_u64(sampled),
        Spot::Values(20, x) => x[place] += Zq::from_u64(claimed),
        _ => (),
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

/// Adds a residue to residue x of the sums of step 3.
fn shift(d: &Desk, reply: &mut [u8], x: usize, by: Zq) {
    let size = zq::bytes(d.form.dealt());
    let (mut sums, mut out) = (zq::unpack(&reply[..size], d.form.dealt()).expect("sums"), Vec::new());
    sums[x] += by;
    zq::pack(&sums, &mut out);
    reply[..size].copy_from_slice(&out);
}

fn small() -> Desk {
    desk(3, 5, SMALL)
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
        (key, 3, 5, Form::small(2, 1, [2, 2])),
        (key, 3, 5, Form::small(1, 1, [2, 1])),
        (key, 3, 5, Form::small(1, 2, [2, 2])),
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
    for round in [0, 3, 10, 11, 12, 15, 18, 20] {
        assert_eq!(
            lie(&d, round, |h, r| r.extend(&[0][..(h == 2) as usize])),
            Some((round, vec![Abort::Form]))
        );
    }
    assert_eq!(
        lie(&d, 15, |h, r| r.truncate(if h == 2 { 1 } else { r.len() })),
        Some((15, vec![Abort::Form]))
    );
    let (own, lifted) = (vec![Abort::Engine(Engines::OwnEntry)], 44 * d.form.dealt() / 8);
    let only = |round, byte: usize| lie(&d, round, move |h, r| r[byte] ^= (h == 0) as u8);
    for (round, byte) in [(0, 0), (10, lifted), (10, lifted + 128), (12, 0), (20, 0), (22, 405)] {
        assert_eq!(only(round, byte), Some((round, own.clone())), "{round}");
    }
}

#[test]
fn the_engine_comes_first() {
    let d = small();
    for at in [0, 550] {
        assert_eq!(lie(&d, 3, |_, r| r[at..at + 6].fill(0)), Some((3, vec![Abort::Square; 5])));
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
    play_after::<Lattice>(&d, 0, &mut |_| (), &mut each)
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
        let d = desk(t, n, Form::small(1, 1, [1, 1]));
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
fn listed_samples_enter_the_digest() {
    // The entry of party 1 follows one of 271 samples at 148 bits, whose last byte has four unused bits.
    let (d, size) = (small(), 5014);
    assert_eq!(lie(&d, 12, |h, r| r[size] ^= (h == 0) as u8).map(|x| x.1[0]), Some(Abort::Tag));
    assert_eq!(lie(&d, 12, |h, r| r[size + 4] ^= (h != 1) as u8).map(|x| x.1[0]), Some(Abort::Tag));
}

#[test]
fn unused_bits_of_samples_are_zero() {
    // Party 1 and the replies hold the bit, and the coordinator's own test is passed by.
    let (d, last) = (small(), 5013);
    let with = |bit: u8| {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut bytes| {
            if hop.from_party && hop.party == 1 && hop.step == 12 {
                bytes[last] ^= bit;
            }
            Some(bytes)
        });
        let bend = move |spot: Spot| {
            if let Spot::Listed(12, x) = spot {
                x[last] ^= bit
            }
        };
        let mut each = |round, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            replies.iter_mut().filter(|_| round == 12).for_each(|r| r[2 * last + 1] ^= bit)
        };
        let mut cheat = |parties: &mut [Party<Used>]| parties[1].bend(Box::new(bend));
        changed::<Used>(&mut meter, &d.crs, &d.members, &d.request, SEEDS, 0, &mut cheat, &mut each).err()
    };
    assert_eq!(with(0), None);
    assert_eq!(with(128), Some((15, vec![(2, Some(Abort::Form)), (4, Some(Abort::Form))])));
}

#[test]
fn keys_of_a_holder_are_tested_under_a_true_tag() {
    keys_are_tested(2, 15);
}

#[test]
fn keys_of_a_grower_are_tested_before_the_toss_opens() {
    keys_are_tested(3, 18);
}

fn keys_are_tested(h: usize, round: usize) {
    let (d, shape) = (small(), Shape { form: SMALL, threshold: 3, parties: 5 });
    let (turn, [deep, low], cut) = (shape.turn(round, round == 18), shape.trees(), shape.differences());
    let with = |change: fn(&mut Vec<u8>, usize), at: usize| {
        cheat(&d, move |spot| {
            if let Spot::Keys(j, message) = spot
                && j == h
            {
                change(message, at)
            }
        })
    };
    let (flip, fill) =
        (|m: &mut Vec<u8>, at| m[at] ^= 1, |m: &mut Vec<u8>, at| m[at..at + 22usize].fill(255));
    let one = |round, why| Some((round, vec![why]));
    assert_eq!(with(|_, _| (), 0), None);
    for end in [deep, deep + low] {
        assert_eq!(with(flip, turn + end - 1), one(round, Abort::Transfer));
    }
    let first = turn + deep + low;
    for tree in [0, 39] {
        assert_eq!(with(fill, first + (cut + 88) * tree + cut + 66), one(round, Abort::Form));
    }
    assert_eq!(with(|m, _| m.push(0), 0), one(round, Abort::Form));
    assert_eq!(with(|m, _| m.truncate(m.len() - 1), 0), one(round, Abort::Form));
    let (fixed, fills) = (turn + shape.keys(), |m: &mut Vec<u8>, to| m.resize(to, 0));
    assert_eq!(with(fills, fixed + 65_535), one(round, Abort::Form));
    assert_eq!(with(fills, fixed + 65_536), one(round - 1, Abort::Nobody));
    // A false difference moves a key by the number of the missing leaf, so it passes where this number is 0.
    for kind in [0, 1] {
        let mut ends = Vec::new();
        for at in [cut - 1, cut + 66 * kind] {
            let all = move |spot: Spot| {
                if let Spot::Keys(j, m) = spot
                    && j == h
                {
                    (20 * kind..20 * kind + 20).for_each(|tree| m[first + (cut + 88) * tree + at] ^= 1)
                }
            };
            ends.push(cheat(&d, all));
        }
        assert!(ends.iter().all(|end| *end == one(20, Abort::Column)), "{ends:?}");
    }
    // Another counter moves the shift.
    let other = |m: &mut Vec<u8>, at: usize| {
        let mut counters = glaze_lasting_samples::samples::Counters::read(&m[at..], 271).expect("counters");
        counters.0.iter_mut().for_each(|x| *x += 1);
        m.truncate(at);
        counters.write(m);
    };
    assert_eq!(with(other, turn + shape.keys()), one(20, Abort::Column));
}

#[test]
fn differences_and_long_tags_keep_their_bits() {
    let d = desk(3, 4, Form::small(1, 1, [6, 5]));
    let own = |last: bool, by: i32| {
        cheat(&d, move |spot| {
            if let Spot::Own(2, x, _) = spot {
                x[if last { x.len() - 1 } else { 7 }] += by
            }
        })
    };
    assert_eq!(own(false, 0), None);
    for (last, by) in [(false, 12_000), (false, -12_000), (true, 12_000)] {
        assert_eq!(own(last, by), Some((14, vec![Abort::Nobody])));
    }
    let forced = |tree, part, value| {
        let set = move |spot: Spot| {
            if let Spot::Forced(x) = spot {
                *x = Some((tree, part, value))
            }
        };
        cheat(&d, set).expect("a refusal").0
    };
    // On low trees a long difference leaves the long key inside its bits.
    for tree in [20, 39] {
        assert_eq!([8191, 8192, -8192, -8193].map(|x| forced(tree, 0, x)), [20, 14, 20, 14]);
    }
    // A long tag is 32 times the tag of the deep tree plus that of the low tree, which is set toward party 2 alone.
    let (task, mut sid, mut roots) = (Coordinator::<Used>::new(&d.request).1, [0; 64], [0; 1280]);
    let mut named = |round, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        if round == 0 {
            sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]);
        }
    };
    let (mut meter, members) = (Meter::new(4), &d.members);
    let made = changed::<Used>(&mut meter, &d.crs, members, &d.request, SEEDS, 0, &mut |_| (), &mut named);
    let made = made.expect("a store").0;
    draws_of_one(&d, &task, &sid).bytes("root", 2, &mut roots);
    for c in [0, 19] {
        let root = roots[32 * (20 + c)..][..32].try_into().expect("a node");
        let (nodes, mut low) = (leaves(&Names::new(&sid, 1, 2, 3), 5, c, root), [Sums::empty()]);
        let names = Vec::from_iter((0..32).map(|y| (c + (5 << 8) + (y << 16)) as u64));
        sums(&label(&sid, 1, 2, 3), &nodes, &names, &Vec::from_iter((0..32).map(|y| [y])), 256, &mut low);
        let deep = view(&made[1]).2[1].long[256 * c] - low[0].long[0];
        let long = |value: i32| {
            let to = Arc::new(Mutex::new(0));
            let set = move |spot: Spot| match spot {
                Spot::Own(j, ..) => *to.lock().expect("a lock") = j,
                Spot::Forced(x) => {
                    *x = (*to.lock().expect("a lock") == 2).then_some((20 + c, 1, value - deep))
                }
                _ => (),
            };
            cheat(&d, set).expect("a refusal")
        };
        let (inside, past) = ((20, vec![Abort::Column]), (14, vec![Abort::Nobody]));
        assert!(deep % 32 == 0 && long((1 << 23) - 1) == inside && long(1 << 23) == past);
        assert!(long(-(1 << 23)) == inside && long(-(1 << 23) - 1) == past);
    }
}

#[test]
fn long_keys_keep_their_bits_in_each_column() {
    // The largest differences give a long key past its bits at a digit near the end, and else a false sum.
    let full = Form::small(1, 1, [6, 5]);
    let (d, shape) = (desk(3, 4, full), Shape { form: full, threshold: 3, parties: 4 });
    let (pairs, cut) =
        (Vec::from_iter((0..16).map(|x| (x / 4, x % 4)).filter(|x| x.0 != x.1)), shape.differences());
    for c in [0, 19] {
        // The first start that has a pair with a large digit and one with a small digit in this column.
        let fitting = |count| {
            let made = run::<Used>(&mut Meter::new(4), &d.crs, &d.members, &d.request, SEEDS, count).ok()?.0;
            let size = |&(j, h): &(usize, usize)| view(&made[h]).3[j - (j > h) as usize].digits[c].abs();
            let large = pairs.iter().find(|x| size(x) > 850)?;
            Some((count, [large, pairs.iter().find(|x| (1..500).contains(&size(x)))?]))
        };
        let (count, ends) = (0..16).find_map(fitting).expect("a start");
        for (&(j, h), long) in ends.into_iter().zip([true, false]) {
            let round = if shape.grows(j, h) { 18 } else { 15 };
            let first = shape.turn(round, round == 18) + shape.trees()[0] + shape.trees()[1];
            let fill = move |spot: Spot| match spot {
                Spot::Keys(to, m) if to == h => {
                    [c, 20 + c].iter().for_each(|tree| m[first + (cut + 88) * tree..][..cut].fill(0))
                }
                _ => (),
            };
            let mut cheat = |parties: &mut [Party<Used>]| parties[j].bend(Box::new(fill));
            let end = play_after::<Used>(&d, count, &mut cheat, &mut |_, _, _| ());
            assert_eq!(end, Some((if long { round } else { 20 }, vec![Abort::Column])));
        }
    }
}

#[test]
fn the_own_secret_and_its_masks_are_alike_toward_all() {
    let d = small();
    let toward = |h: usize, back: usize, mask: bool| {
        cheat(&d, move |spot| match spot {
            Spot::Own(j, x, m) if j == h || j == back => {
                let by = if j == h { 1 } else { -1 };
                if mask { m[3] = wide::reduce(m[3].add(I192::from_i64(by))) } else { x[255] += by as i32 }
            }
            _ => (),
        })
    };
    for mask in [false, true] {
        assert_eq!(toward(2, 4, mask), Some((20, vec![Abort::Column])));
        assert_eq!(toward(1, 9, mask), Some((20, vec![Abort::Column; 4])));
    }
    // Another mask toward all is a mask. Another secret than the one under the samples fails the column test.
    assert_eq!(toward(2, 9, true), None);
    assert_eq!(toward(2, 9, false), Some((20, vec![Abort::Column; 4])));
}

#[test]
fn openings_meet_all_trees_and_columns() {
    let (d, others) = (small(), vec![Abort::Column; 4]);
    for (round, at) in [(20, 0), (20, 66), (20, 88), (20, 105), (22, 0)] {
        let change = move |spot: Spot| match spot {
            Spot::Listed(r, x) if r == round => x[at] ^= 1,
            _ => (),
        };
        let (end, mut why) = cheat(&d, change).expect("a refusal");
        why.retain(|x| *x != Abort::Tie);
        assert_eq!((end, why), (round, others.clone()), "{at}");
    }
    for at in [0, 22 * 159, 22 * 160, 22 * 160 + 650] {
        let change = move |spot: Spot| match spot {
            Spot::Sums(x) if x.len() > at => x[at] ^= 1,
            _ => (),
        };
        assert_eq!(cheat(&d, change), Some((20, vec![Abort::Column; 5])), "{at}");
    }
    // Claims on other values than those under the samples.
    for place in [0, Y, M] {
        assert_eq!(cheat(&d, bump(place, 0, 1)).map(|x| (x.0, x.1[0])), Some((22, Abort::Column)), "{place}");
    }
}

#[test]
fn claims_meet_samples_bound_and_mac() {
    let (d, all) = (small(), |why| vec![why; 5]);
    assert_eq!(cheat(&d, bump(Y + 2, 1, 0)), Some((23, all(Abort::Engine(Engines::MacCheck)))));
    assert_eq!(cheat(&d, bump(Y + 2, P, 0)), None);
    assert_eq!(cheat(&d, bump(Y + 2, P << 14, 0)), Some((20, all(Abort::LaneBound))));
    assert_eq!(cheat(&d, bump(Y + 2, (P << 14).wrapping_neg(), 0)), Some((20, all(Abort::LaneBound))));
    assert_eq!(cheat(&d, bump(M, 1, 0)), Some((22, all(Abort::Tie))));
    assert_eq!(cheat(&d, bump(M + 1, 1, 0)), None);
    let below = |spot: Spot| {
        if let Spot::Values(12, x) = spot {
            x[Y] -= Zq::from_u64(P << 14)
        }
    };
    assert_eq!(cheat(&d, below), Some((20, all(Abort::LaneBound))));
    let share = |spot: Spot| {
        if let Spot::Share(x) = spot {
            x[0] += lagrange(&[0, 1, 2, 3, 4], 1, 0).inverse()
        }
    };
    assert_eq!(cheat(&d, share), Some((22, all(Abort::Tie))));
    // The sums of the claims follow five listed entries, at 47 bits a limb.
    let at = 5 * OPENED;
    assert_eq!(lie(&d, 20, |_, r| add(r, at, 47, 3, 1)), Some((22, all(Abort::Tie))));
    assert_eq!(lie(&d, 20, |_, r| add(r, at, 47, 5, 1)), Some((20, all(Abort::LaneBound))));
    assert_eq!(
        lie(&d, 20, |h, r| add(r, at, 47, 3, (h == 0) as u64)),
        Some((21, all(Abort::Engine(Engines::Echo))))
    );
}

#[test]
fn openings_have_their_form_tags_and_commitments() {
    let d = small();
    for (round, list) in [(20, 5), (20, 88), (22, 405)] {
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
        let end = play(&d, &mut |parties| parties[1].spoil(byte), &mut |_, _, _| ());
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
    let shape = Shape { form: SMALL, threshold: 3, parties: 5 };
    let links = |step| (1..5).map(|h| shape.linked(step, 0, h)).sum::<usize>();
    let first = [(10, 44 * 512 / 8 + 256), (11, 0), (12, 4997), (15, 0), (20, 5), (20, 88), (22, 81 + 128)];
    let last = [10, 11].map(|step| (step, Err(links(step))));
    for (step, at) in first.into_iter().map(|(step, at)| (step, Ok(at))).chain(last) {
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
fn seen<E: Allowed + Send>(d: &Desk, at: usize, cheat: Cheat<E>) -> [Vec<Vec<u8>>; 2] {
    let mut out = [Vec::new(), Vec::new()];
    let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        if round == at {
            out = [messages.to_vec(), replies.to_vec()];
            replies[0].clear();
        }
    };
    play_after(d, 0, cheat, &mut each);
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
        let (request, mut crs) = (Request::new(&[5; 64], 3, 5, SMALL).expect("a request"), Crs::new());
        request.expand(&mut crs);
        let d = Desk { members: (0..5).map(member).collect(), request, crs, form: SMALL };
        seen::<Plain>(&d, 10, &mut |_| ())
    };
    let (a, b, shape) = (with(200), with(201), Shape { form: SMALL, threshold: 3, parties: 5 });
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
    let d = desk(4, 4, Form::small(1, 1, [1, 1]));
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
fn masks_stand_in_openings_and_claims() {
    let (d, kept) = (small(), Arc::new(Mutex::new((Vec::new(), Vec::new()))));
    let mut watch = |parties: &mut [Party<Used>]| {
        for (i, party) in parties.iter_mut().enumerate() {
            let kept = kept.clone();
            party.bend(Box::new(move |spot| match spot {
                Spot::Values(12, x) => {
                    x[..[0, Y, M + 1, 0, 0][i]].fill(Zq::ZERO);
                    kept.lock().expect("a lock").0.push((i, x.to_vec()))
                }
                Spot::Own(j, x, m) if j == i => {
                    x.fill(0);
                    kept.lock().expect("a lock").1.push((i, m.to_vec()))
                }
                _ => (),
            }));
        }
    };
    let (sent, kept) = (seen::<Used>(&d, 20, &mut watch)[0].clone(), kept.lock().expect("a lock"));
    let of = |i| &kept.0.iter().find(|x| x.0 == i).expect("kept").1;
    let masks = |i| &kept.1.iter().find(|x| x.0 == i).expect("kept").1;
    assert!((0..5).all(|i| wide::unpack(&sent[i][..88], 4).expect("a list") == *masks(i)));
    assert!(masks(0) != masks(1) && masks(0)[0] != masks(0)[1] && masks(0).iter().all(|x| x.bits() > 160));
    assert!(
        zq::unpack(&sent[2][88..OPENED], 2).expect("a list") == of(2)[M + 1..],
        "each mask has the weight 1"
    );
    assert!(of(0)[M + 1..] != of(1)[M + 1..] && of(0)[M + 1] != of(0)[M + 2]);
    let (claims, y) = (zq::unpack(&sent[1][OPENED..OPENED + 198], 12).expect("claims"), &of(1)[Y..M]);
    assert!(claims.iter().zip(y).all(|(a, b)| a != b), "the pad on the claims");
    let sizes = Vec::from_iter(y.iter().map(|x| x.centred().low_i128().abs()));
    assert!(sizes.iter().all(|x| *x < 1 << 54) && sizes.iter().any(|x| *x > 1 << 50));
}

#[test]
fn the_tie_opens_under_pads_that_cancel() {
    let (d, kept) = (small(), Arc::new(Mutex::new(Vec::new())));
    let mut watch = |parties: &mut [Party<Used>]| {
        for (i, party) in parties.iter_mut().enumerate() {
            let kept = kept.clone();
            party.bend(Box::new(move |spot| match spot {
                Spot::Values(12, x) => kept.lock().expect("a lock").push((i, x[M])),
                // With all other values at zero after the claims are fixed, rho is M.
                Spot::Values(22, x) => x[..M].fill(Zq::ZERO),
                _ => (),
            }));
        }
    };
    let (sent, kept) = (seen::<Used>(&d, 22, &mut watch)[0].clone(), kept.lock().expect("a lock"));
    assert!(
        kept.iter().all(|&(i, m)| m.any() != 0 && zq::unpack(&sent[i][209..226], 1).expect("a list")[0] == m)
    );
    assert!(kept.iter().fold(Zq::ZERO, |a, b| a + b.1) == Zq::ZERO);
}

#[test]
fn samples_and_differences_are_formed_again_from_the_text() {
    let (d, shape) = (small(), Shape { form: SMALL, threshold: 3, parties: 5 });
    let (task, kept) =
        (Coordinator::<Used>::new(&d.request).1, Arc::new(Mutex::new((vec![], vec![], vec![]))));
    let seen_by = kept.clone();
    let watch = move |spot: Spot| match spot {
        Spot::Values(12, x) => seen_by.lock().expect("a lock").0 = x.to_vec(),
        Spot::Own(3, x, _) => seen_by.lock().expect("a lock").1 = x.to_vec(),
        Spot::Keys(3, m) => seen_by.lock().expect("a lock").2 = m.clone(),
        _ => (),
    };
    let (mut sid, mut listed) = ([0; 64], Vec::new());
    let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| match round {
        0 => sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]),
        12 => listed = messages[1][..5014].to_vec(),
        _ => (),
    };
    assert_eq!(play(&d, &mut |parties| parties[1].bend(Box::new(watch.clone())), &mut each), None);
    let (values, own, message) = &*kept.lock().expect("a lock");
    // A sample less [os] and P times the value is the noise, up to the 28 bits that are cut.
    let label = Label { setup: sid, prover: 1, run: sid, using: Use::Setup };
    let public = Vectors::new(&label, 1, 0, 271);
    let (masks, samples) = (inner(&public, &[public.all()], own), unpack::<Zq>(&listed, 271));
    let rest =
        |(v, sample): (usize, I192)| wide::reduce(masks[v].add(values[v].lifted()).sub(sample.shl(28)));
    let near = |x: I192| x.bits() <= 29 || Q2.sub(x).bits() <= 24;
    assert!(samples.expect("samples").into_iter().enumerate().map(rest).all(near));
    let (draws, mut roots) = (draws_of_one(&d, &task, &sid), [0; 1280]);
    draws.bytes("root", 3, &mut roots);
    let gauss = |b: &[u8]| {
        let x = u128::from_le_bytes(b.try_into().expect("16 bytes"));
        WIDE.iter().filter(|c| **c > x >> 1).count() as i32 * (1 - 2 * (x & 1) as i32)
    };
    for (tree, using) in [(1, 0), (39, 3)] {
        let root = roots[32 * tree..32 * tree + 32].try_into().expect("a node");
        let (nodes, mut sum) = (leaves(&Names::new(&sid, 1, 3, using), 2, tree % 20, root), own.clone());
        for (x, node) in nodes.chunks(32).enumerate() {
            let (name, mut stream) = ((tree % 20 + (2 << 8) + (x << 16)) as u64, vec![0; 192 + 32 * 256]);
            let prefix = prefix_bytes("glaze-samples/tree-leaf", &[&sid, &[1, 3, using]]);
            Xof::turbo_shake256(31)
                .with(&prefix)
                .with(&name.to_le_bytes())
                .with(node)
                .finish()
                .squeeze(&mut stream);
            sum.iter_mut()
                .zip(stream[192..].chunks(32))
                .for_each(|(s, b)| *s -= gauss(&b[..16]) + 10 * gauss(&b[16..]));
        }
        let at = shape.trees()[0] + shape.trees()[1] + (448 + 88) * tree;
        let sent = |i: usize| {
            (0..14).map(move |b| (message[at + (14 * i + b) / 8] as i32 >> ((14 * i + b) % 8) & 1) << b)
        };
        assert!((0..256).all(|i| sent(i).sum::<i32>() == sum[i] + 8192), "{tree}");
    }
}

#[test]
fn leaves_give_short_vectors_and_wide_residues() {
    let (nodes, big) = (Vec::from_iter((0..192).map(|x| x as u8)), |x: I192| {
        BigInt::from_bytes_le(Sign::Plus, &x.0.map(u64::to_le_bytes).concat())
    });
    let bytes = [[255; 48], core::array::from_fn(|i| (37 * i + 11) as u8)];
    assert!(bytes.iter().all(|b| big(residue(b)) == BigInt::from_bytes_le(Sign::Plus, b) % big(Q2)));
    let of = |using, names: &[u64], weights: &[[i32; 1]]| {
        let mut out = [Sums::empty()];
        sums(&label(&[1; 64], 0, 1, using), &nodes[..32 * names.len()], names, weights, 2048, &mut out);
        (out[0].long.to_vec(), out[0].masks.to_vec())
    };
    let names = [9, 8, 7, 6, 5, 4];
    let each = Vec::from_iter(
        (0..6).map(|y| of(0, &names, &core::array::from_fn::<_, 6, _>(|x| [(x == y) as i32]))),
    );
    let weights = [[-32], [31], [0], [5], [-1], [63]];
    let (long, masks) = of(0, &names, &weights);
    assert!((0..2048).all(|i| long[i] == (0..6).map(|y| weights[y][0] * each[y].0[i]).sum::<i32>()));
    for m in 0..4 {
        let sum = (0..6).map(|y| weights[y][0] * big(each[y].1[m])).sum::<BigInt>();
        assert_eq!(big(masks[m]), (sum % big(Q2) + big(Q2)) % big(Q2));
    }
    let all = Vec::from_iter(each.iter().flat_map(|x| x.0.iter().map(|&x| x as f64)));
    assert!((spread(&all) / (13.2 * 101f64.sqrt()) - 1.0).abs() < 0.03);
    // The stream of a leaf reads its node, its name and the use, and not its lane.
    assert!(
        of(0, &[9], &[[1]]) == each[0] && of(0, &[8], &[[1]]) != each[0] && of(3, &[9], &[[1]]) != each[0]
    );
}

/// Bytes sent and received by the mean party, from the lengths that each run enforces. Counters add 0.03 MB.
fn bytes(t: usize, n: usize) -> [f64; 2] {
    let shape = Shape { form: Form::SAMPLES, threshold: t, parties: n };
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
    let shape = |t, n| Shape { form: Form::SAMPLES, threshold: t, parties: n };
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
    for (t, n, printed) in [(17, 25, [45.9, 36.4]), (13, 19, [37.2, 30.3])] {
        let counted = bytes(t, n);
        println!("{t} of {n}: {counted:?}");
        assert!((0..2).all(|x| (counted[x] / printed[x] - 1.0).abs() < 0.01), "{counted:?}");
    }
}
