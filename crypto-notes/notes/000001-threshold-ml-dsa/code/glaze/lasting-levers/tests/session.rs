//! The session and Check: true values, the bytes of the proof's table, and each test refused beside a twin that passes.
#[allow(dead_code)]
#[path = "common/session.rs"]
mod common;
use common::{Honest, Play, Run, Seat, World, plan, run};
use glaze_lasting_levers::beside;
use glaze_lasting_levers::check::{self, Claim};
use glaze_lasting_levers::class::Class::{self, A, B, C, HashedA, HashedB, HashedC};
use glaze_lasting_levers::draws::{Draws, mod_p, near};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::inner::{Label, Part, Use, Vectors, inner};
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::pairs::Pairs;
use glaze_lasting_levers::params::{ERROR, Form};
use glaze_lasting_levers::ring;
use glaze_lasting_levers::samples::{self, Counters};
use glaze_lasting_levers::session::{self, Carries, Plan, Session, Sums, upload_context};
use glaze_lasting_levers::store::Loaded;
use glaze_lasting_levers::zq::{self, Zq};
use harness::seed::fixed;
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use moulin_mpc::wire::{Vector, read_long, write_long};

const SET: [usize; 3] = [0, 2, 3];
const SLOTS: usize = 512;
const SMALL: Form = Form::small(2, 1, [2, 1]);
/// Where the listed samples and the frames begin in a message of round 1 in class A, and the bytes of a message of Check.
const LISTED: usize = 128;
const SAMPLES: usize = LISTED + 870;
const RIDING: usize = SAMPLES + SLOTS * 73 / 8;
const CHECK: usize = check::BYTES;

fn world() -> World {
    World::new(SMALL, 3, 5, 1)
}

fn true_products(x: &Run) {
    let a = x.slots();
    for (i, [j, k]) in (0..256 * x.plan.products.len()).map(|i| (i, x.plan.products[i / 256])) {
        let held = x.seats.iter().fold(Fp::ZERO, |sum, s| sum + s.session().products()[i]);
        assert_eq!(held, a[256 * j + i % 256] * a[256 * k + i % 256], "product {i}");
    }
    let mut sorted: Vec<u64> = a.iter().map(|v| v.value()).collect();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), a.len());
}

fn accepted(x: &mut Run, w: &mut World, group: usize) {
    let claims = x.claims(40);
    assert!(x.check(w, group, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
}

#[test]
fn honest_sessions_give_true_products_and_accept_true_claims() {
    let mut w = World::new(Form::small(3, 2, [1, 1]), 2, 6, 3);
    let sets = [&[1, 4][..], &[0, 2, 5], &[0, 1, 2, 3], &[0, 1, 2, 3, 4, 5], &[0, 1, 2, 4, 5], &[2, 3, 4]];
    for (number, (set, class)) in sets.into_iter().zip([A, B, C, HashedA, HashedB, HashedC]).enumerate() {
        let mut x = run(&mut w, set, &plan(class, 7, 30), number as u64, 5, &mut Honest).expect("a session");
        true_products(&x);
        for group in [29, 0, 17] {
            accepted(&mut x, &mut w, group);
        }
        // Before the carries are off, the shares exceed the products by just the slots that the coordinator holds.
        let open = run(&mut w, set, &plan(class, 7, 30), number as u64, 4, &mut Honest).expect("a session");
        let sum = |x: &Run, i| x.seats.iter().fold(Fp::ZERO, |sum, s| sum + s.session().products()[i]);
        assert!((0..13 * 256).all(|i| sum(&open, i) - x.carried[i] == sum(&x, i)));
    }
    assert!((0..6).all(|j| w.marked(j).is_empty()));
}

#[test]
fn the_full_form_runs_on_the_bytes_of_the_table() {
    let mut w = World::new(Form::SAMPLES, 3, 5, 5);
    let mut x = run(&mut w, &[0, 1, 2, 3, 4], &plan(A, 11, 1), 0, 5, &mut Honest).expect("a session");
    true_products(&x);
    accepted(&mut x, &mut w, 0);
    let sent: Vec<usize> = x.bytes.iter().map(|b| b[0]).collect();
    let upload = 128 + 870 + 11 * 32 * 73 + 4 * (2 + 333 + 32);
    assert!((4 * 8..4 * 14).contains(&(sent[1] - upload)), "{} bytes of counters", sent[1] - upload);
    assert_eq!([sent[0], sent[2], sent[3], sent[4], sent[5]], [64, 64 + 128, 435, 4 * 179, 17 * 32 * 4]);
    // At 17 signers: samples, sums, quotients, bits and carries.
    let (p, at) = (Plan { last: 10, ..plan(A, 11, 2) }, |f: fn(&Plan, usize, usize) -> usize, r| {
        f(&plan(A, 11, 2), 17, r)
    });
    assert_eq!(
        [session::sent_samples(&p), session::summed(&p, 17), session::sent_bits(&p, 17)],
        [25_696, 25_856, 2_720]
    );
    assert_eq!(
        [at(session::quotients, 9), at(session::quotients, 10), at(session::carries, 16)],
        [160, 0, 160]
    );
}

/// A change of what the coordinator hands out beside the channel.
struct Hand<F>(F);

impl<F: FnMut(usize, &mut Vec<u8>, &mut [Vec<u8>])> Play for Hand<F> {
    fn handed(&mut self, round: usize, common: &mut Vec<u8>, private: &mut [Vec<u8>]) {
        (self.0)(round, common, private);
    }
}

/// A change of the last member's message, or of all replies, in one round.
struct Change<F, G>(F, G);

impl<F: FnMut(usize, &mut [Seat], &mut Vec<u8>), G: FnMut(usize, &mut Vec<u8>)> Play for Change<F, G> {
    fn messages(&mut self, round: usize, seats: &mut [Seat], messages: &mut [Vec<u8>]) {
        (self.0)(round, seats, messages.last_mut().expect("a message"));
    }

    fn replies(&mut self, round: usize, _: &[Seat], replies: &mut [Vec<u8>]) {
        replies.iter_mut().for_each(|r| (self.1)(round, r));
    }
}

/// Adds to the values of a vector at this place of the bytes.
fn add(bytes: &mut [u8], at: usize, form: Vector, by: impl Fn(usize) -> i128) {
    let old = read_long(form, &bytes[at..at + form.len()]);
    let (new, mut out): (Vec<u128>, _) =
        (old.iter().enumerate().map(|(i, &x)| (x as i128 + by(i)) as u128).collect(), vec![]);
    write_long(form, &mut out, &new);
    bytes[at..at + form.len()].copy_from_slice(&out);
}

/// The run ends in this round, with this refusal at the first two places, and marks as named.
fn ends(w: &World, x: Result<Run, common::Stop>, round: usize, why: Abort, marked: &[usize]) {
    let (at, said) = x.err().expect("the run ends");
    assert_eq!((at, said[0], said[1]), (round, Some(why), Some(why)));
    assert!(SET[..2].iter().all(|&j| w.marked(j) == marked));
}

/// The sum of samples moves by so many units at one place, and the sum z by its true projection if asked.
struct Shift(Class, usize, i128, bool);

impl Play for Shift {
    fn handed(&mut self, round: usize, sums: &mut Vec<u8>, _: &mut [Vec<u8>]) {
        let (at, bits) = if self.1 < 256 { (0, 73) } else { (32 * 73, 75) };
        if round == 1 {
            add(sums, at, Vector::integers(256, bits), |i| self.2 * (i == self.1 % 256) as i128);
        }
    }

    fn replies(&mut self, round: usize, seats: &[Seat], replies: &mut [Vec<u8>]) {
        let (class, rows) = (self.0, self.0.constants().rows);
        if round == 3 - class.hashed() as usize && self.3 {
            let seed = if class.hashed() { seats[0].channel.digest } else { seats[0].toss };
            let unit: Vec<i64> = (0..SLOTS).map(|i| ((i == self.1) as i64) << 59).collect();
            let column = Matrix::read(class, &seed, SLOTS).times(&unit);
            let at = 3 * 64 * class.hashed() as usize;
            replies.iter_mut().for_each(|r| add(r, at, Vector::integers(rows, 76), |x| self.2 * column[x]));
        }
    }
}

#[test]
fn a_shifted_sum_fails_k4_and_with_its_projection_k3() {
    let mut w = world();
    for (class, place) in [(A, 5), (A, 300), (HashedA, 5), (HashedA, 511)] {
        let mut shifted = |units, projected| {
            run(&mut w, &SET, &plan(class, 2, 1), 0, 5, &mut Shift(class, place, units, projected))
        };
        let (short, long, fitted) = (shifted(1, false), shifted(80, true), shifted(1, true));
        ends(&w, short, 4, Abort::Early, &[]);
        ends(&w, long, 3 - class.hashed() as usize, Abort::Projection, &[]);
        // A short shift with its projection is a cheater's own input, and claims on the unshifted slots are then false.
        let mut x = fitted.expect("a short shift passes");
        let claims = x.claims(60);
        assert_eq!(x.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
    }
}

/// A short move of z fails K4, a split z fails the tags, and a false carry spoils all slots of its product alone.
#[test]
fn moved_projections_and_false_carries_show() {
    let mut w = world();
    let moved = |round, r: &mut Vec<u8>| r[0] ^= (round == 3) as u8;
    let x =
        run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), moved));
    ends(&w, x, 4, Abort::Early, &[]);
    let mut seen = 0;
    let split = |round, r: &mut Vec<u8>| {
        seen += (round == 3) as usize;
        r[0] ^= (round == 3 && seen == 3) as u8;
    };
    let x =
        run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), split));
    ends(&w, x, 4, Abort::Tag, &[]);
    let carry = |r, _: &mut Vec<u8>, own: &mut [Vec<u8>]| {
        own[2].iter_mut().take(1).for_each(|b| *b ^= (r == 5) as u8)
    };
    let x = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Hand(carry)).expect("a session");
    let (a, sum) = (x.slots(), |i| x.seats.iter().fold(Fp::ZERO, |sum, s| sum + s.session().products()[i]));
    assert!((0..512).all(|i| sum(i) == a[i] * a[i]) && (0..256).all(|i| sum(512 + i) != a[i] * a[256 + i]));
}

/// Sets value i of a list.
fn set(bytes: &mut [u8], at: usize, form: Vector, i: usize, value: u128) {
    let old = read_long(form, &bytes[at..at + form.len()])[i];
    add(bytes, at, form, |x| (x == i) as i128 * (value as i128 - old as i128));
}

#[test]
fn sums_quotients_and_carries_keep_their_ranges() {
    let mut w = world();
    #[allow(clippy::type_complexity)]
    let mut play = |f: &dyn Fn(usize, &mut Vec<u8>, &mut [Vec<u8>])| {
        run(&mut w, &SET, &plan(A, 5, 1), 0, 5, &mut Hand(f)).err()
    };
    let (all, one) = (
        |r, why| Some((r, vec![Some(why); 3])),
        |r, p: usize, why| Some((r, Vec::from_iter((0..3).map(|x| (x == p).then_some(why))))),
    );
    for i in [0, 255] {
        let sum = |value| {
            move |r, sums: &mut Vec<u8>, _: &mut [Vec<u8>]| {
                (0..(r == 1) as usize)
                    .for_each(|_| set(sums, 4 * 32 * 73, Vector::integers(256, 75), i, value))
            }
        };
        assert_eq!(play(&sum(3 << 73)), all(1, Abort::Form));
        assert_eq!(play(&sum((3 << 73) - 1)), all(4, Abort::Early));
    }
    // Rank 0 holds the quotients of samples 0 and 3, and rank 1 the carries of products 1, 4, 7 and 10.
    let own = |round, rank: usize, count, i, value| {
        move |r, _: &mut Vec<u8>, own: &mut [Vec<u8>]| {
            (0..(r == round) as usize)
                .for_each(|_| set(&mut own[rank], 0, Vector::integers(count, 2), i, value))
        }
    };
    for i in [0, 511] {
        assert_eq!(play(&own(1, 0, 512, i, 3)), one(1, 0, Abort::Form));
        let ends = Vec::from_iter((0..3).map(|value| play(&own(1, 0, 512, i, value))));
        assert_eq!(ends.iter().filter(|x| x.is_none()).count(), 1);
        assert!(ends.iter().flatten().all(|x| x.0 == 4 && x.1.contains(&Some(Abort::Early))), "{ends:?}");
        assert_eq!(play(&own(5, 1, 1024, 2 * i, 3)), None);
    }
    for (round, rank) in [(1, 0), (1, 2), (5, 0), (5, 2)] {
        let longer =
            |r, _: &mut Vec<u8>, own: &mut [Vec<u8>]| own[rank].extend(vec![0; (r == round) as usize]);
        assert_eq!(play(&longer), one(round, rank, Abort::Form));
    }
    assert_eq!(play(&|r, sums, _| sums.extend(vec![0; (r == 1) as usize])), all(1, Abort::Form));
    // At four signers a carry has three bits.
    for (value, end) in [(4, None), (5, Some((5, vec![None, None, None, Some(Abort::Form)])))] {
        let last = |r, _: &mut Vec<u8>, own: &mut [Vec<u8>]| {
            (0..(r == 5) as usize).for_each(|_| set(&mut own[3], 0, Vector::integers(512, 3), 511, value))
        };
        assert_eq!(run(&mut w, &[0, 1, 2, 3], &plan(A, 4, 1), 0, 5, &mut Hand(last)).err(), end);
    }
}

#[test]
fn the_coordinator_cuts_sums_and_rounds_carries() {
    let (p, s) = (plan(B, 3, 1), 17);
    let (mut sums, mut carries) = (Sums::new(&p, s), Carries::new(&p, s));
    let packed = |count, bits, f: &dyn Fn(usize) -> u128| {
        let mut out = Vec::new();
        write_long(Vector::integers(count, bits), &mut out, &Vec::from_iter((0..count).map(f)));
        out
    };
    let (top, small) = (|i: usize| (1u128 << 72) - 1 - i as u128, |i: usize| (i % 32) as u128);
    assert!(!sums.take(&[0; 5]) && !carries.take(&[0; 5]));
    for _ in 0..s {
        assert!(sums.take(&packed(768, 72, &top)) && carries.take(&packed(6 * 256, 5, &small)));
    }
    let ((common, quotients), (slots, held)) = (sums.close(), carries.close());
    let low = packed(512, 72, &|i| 17 * top(i) % (1 << 72));
    assert!(common == [low, packed(256, 77, &|i| 17 * top(512 + i))].concat());
    assert!(quotients[..2] == vec![packed(256, 5, &|_| 16); 2] && quotients[2].is_empty());
    // The nearest number to (C + 8.5) / 32.
    let carry = |i: usize| ((17.0 * (i % 32) as f64 + 8.5) / 32.0).round() as u128;
    assert!(held[..6] == vec![packed(256, 5, &carry); 6] && held[6].is_empty());
    assert!(slots == ring::carried(&Vec::from_iter((0..6 * 256).map(|i| carry(i) as u64))));
}

/// The bound of K3 at its edge, in each class: one entry of z less the own z takes all the room.
#[test]
fn k3_holds_at_its_bound() {
    for (class, over) in [A, B, C, HashedA, HashedB, HashedC].into_iter().flat_map(|c| [(c, 0), (c, 1)]) {
        let (mut w, own) =
            (World::new(Form::small(1, 1, [1, 1]), 2, 4, 7), std::cell::RefCell::new(Vec::new()));
        let (c, hashed) = (class.constants(), class.hashed() as usize);
        let bound = num_bigint::BigUint::from_bytes_le(&c.beta_z.0.map(u64::to_le_bytes).concat());
        let root = u128::try_from(bound.sqrt()).expect("a root");
        let note = |round, _: &mut [Seat], m: &mut Vec<u8>| {
            if round == 3 - hashed {
                *own.borrow_mut() = Vector::integers(c.rows, c.z_bits).read_wide(&m[96 * hashed..]);
            }
        };
        let lie = |round, reply: &mut Vec<u8>| {
            if round == 3 - hashed {
                let sum = |r| {
                    own.borrow()[r] + (1 << (c.z_bits - 1)) + if r == c.rows - 1 { root + over } else { 0 }
                };
                let (form, mut bytes) = (Vector::integers(c.rows, c.z_bits + 1), Vec::new());
                form.write_wide(&mut bytes, &Vec::from_iter((0..c.rows).map(sum)));
                reply[128 * hashed..][..bytes.len()].copy_from_slice(&bytes);
            }
        };
        let (at, said) =
            run(&mut w, &[1, 2], &plan(class, 1, 1), 0, 5, &mut Change(note, lie)).err().expect("an end");
        assert_eq!((at, said[1]) == (3 - hashed, Some(Abort::Projection)), over == 1, "{class:?}");
    }
}

#[test]
fn no_z_leaves_on_a_long_matrix() {
    // Equal rows of 256 entries x have the squared norm 47 * 256 x^2, and the bound is 1.35 * 2^26.
    for (x, end) in [(86, None), (87, Some(Abort::Matrix))] {
        let mut open = run(&mut world(), &SET, &plan(A, 1, 1), 0, 1, &mut Honest).expect("an open session");
        let s = open.seats[0].session.as_mut().expect("a session");
        assert_eq!(s.project_under(Matrix::of(A, vec![x; 47 * 256])).err(), end);
        assert_eq!(s.masks_of_z().is_empty(), end.is_none());
    }
}

#[test]
fn the_own_z_fits_its_bits() {
    for (y, ends) in
        [(I192::pow2(73), true), (I192::pow2(73).negate().sub(I192::pow2(72)), true), (I192::pow2(72), false)]
    {
        let long = |round, seats: &mut [Seat], _: &mut Vec<u8>| {
            if round == 1 {
                seats[2].session.as_mut().expect("a session").masks_of_z()[46] = y.add(I192::pow2(71));
            }
        };
        let x = run(&mut world(), &SET, &plan(A, 2, 1), 0, 2, &mut Change(long, |_, _: &mut Vec<u8>| ()));
        assert_eq!(x.err(), ends.then_some((2, vec![None, None, Some(Abort::OwnProjection)])));
    }
}

/// Changes the residues of the last member's handed messages, which start at this byte, and tags them anew if asked.
fn rehand(
    pairs: Option<(&Pairs, u8, &[u8; 64])>,
    parts: &mut [u8],
    count: usize,
    change: &dyn Fn(&mut [Zq], &mut [u8]),
) {
    let size = parts.len() / 2;
    for (other, part) in parts.chunks_mut(size).enumerate() {
        let (mut values, mut bytes) =
            (zq::unpack(&part[..zq::bytes(count)], count).expect("residues"), Vec::new());
        change(&mut values, &mut []);
        zq::pack(&values, &mut bytes);
        part[..bytes.len()].copy_from_slice(&bytes);
        change(&mut [], part);
        if let Some((pairs, step, context)) = pairs {
            let tag = pairs.tag(other, true, step, context, &part[..size - 32]);
            part[size - 32..].copy_from_slice(&tag);
        }
    }
}

/// A run in which the last member changes its handed messages of the early test.
fn handed(w: &mut World, tagged: bool, change: &dyn Fn(&mut [Zq], &mut [u8])) -> Result<Run, common::Stop> {
    let pairs = Pairs::new(&w.members[SET[2]], &SET);
    let lie = |now, seats: &mut [Seat], m: &mut Vec<u8>| {
        if now == 4 {
            rehand(tagged.then_some((&pairs, 5, &seats[2].channel.digest)), m, 5, change);
        }
    };
    run(w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(lie, |_, _: &mut Vec<u8>| ()))
}

/// A run in which the last member changes its listed samples or its handed messages of round 1, less their tags.
fn uploaded(
    w: &mut World,
    tagged: bool,
    change: &dyn Fn(&mut [u8], &mut Vec<u8>),
) -> Result<Run, common::Stop> {
    let pairs = Pairs::new(&w.members[SET[2]], &SET);
    let lie = |now, seats: &mut [Seat], m: &mut Vec<u8>| {
        if now == 1 {
            let riding = m.split_off(RIDING);
            let old = m[LISTED..SAMPLES].to_vec();
            for (other, one) in beside::read(&riding, 2).expect("frames").into_iter().enumerate() {
                let (mut listed, (bytes, tag)) = (old.clone(), one.split_at(one.len() - 32));
                let mut bytes = bytes.to_vec();
                change(&mut listed, &mut bytes);
                let context = upload_context(&seats[2].channel.digest, &listed);
                let new = pairs.tag(other, true, 1, &context, &bytes);
                m[LISTED..SAMPLES].copy_from_slice(&listed);
                beside::put(&[&bytes[..], if tagged { &new[..] } else { tag }].concat(), m);
            }
        }
    };
    run(w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(lie, |_, _: &mut Vec<u8>| ()))
}

/// The first two places refuse in this round, whatever the cheater does.
fn refused(w: &World, x: Result<Run, common::Stop>, round: usize, why: Abort) {
    ends(w, x, round, why, &[]);
}

#[test]
fn samples_and_counters_are_tagged_formed_and_tested() {
    let mut w = world();
    let counters = |change: fn(&mut Vec<u8>)| {
        move |_: &mut [u8], b: &mut Vec<u8>| {
            let mut all = Counters::read(&b[333..], 65).expect("counters");
            change(&mut all.0);
            b.truncate(333);
            all.write(b);
        }
    };
    uploaded(&mut w, true, &counters(|_| ())).expect("the twin passes");
    for tagged in [false, true] {
        let why = if tagged { Abort::Form } else { Abort::Tag };
        let x = uploaded(&mut w, tagged, &|listed, _| listed[869] |= 0x80);
        refused(&w, x, 1, why);
        let x = uploaded(&mut w, tagged, &|_, b| b.push(0));
        refused(&w, x, 1, why);
        let x = uploaded(&mut w, tagged, &|_, b| b.truncate(333));
        refused(&w, x, 1, why);
        let x = uploaded(&mut w, tagged, &|_, b| b.truncate(332));
        refused(&w, x, 1, Abort::Form);
    }
    let x = uploaded(&mut w, false, &|listed, _| listed[868] ^= 1);
    refused(&w, x, 1, Abort::Tag);
    // The first pad, a mask, the last value of a group, and the first and the last counter.
    let sample = |at: usize| move |_: &mut [u8], b: &mut Vec<u8>| b[at] ^= 4;
    #[allow(clippy::type_complexity)]
    let changes: [&dyn Fn(&mut [u8], &mut Vec<u8>); 5] =
        [&sample(9), &sample(120), &sample(331), &counters(|c| c[0] += 1), &counters(|c| c[59] += 1)];
    for change in changes {
        let mut w = world();
        let x = uploaded(&mut w, false, change);
        refused(&w, x, 1, Abort::Tag);
        let x = uploaded(&mut w, true, change);
        ends(&w, x, 4, Abort::Column, &[3]);
    }
    for (at, back) in [(1, 400), (4, 180)] {
        let flip = |round, r: &mut Vec<u8>| {
            r.iter_mut().nth_back(back).into_iter().for_each(|b| *b ^= (round == at) as u8)
        };
        let x = run(
            &mut w,
            &SET,
            &plan(A, 2, 1),
            0,
            5,
            &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), flip),
        );
        refused(&w, x, at, Abort::Tag);
    }
    let cut = |round, reply: &mut Vec<u8>| reply.truncate(reply.len() - (round == 1) as usize);
    let x =
        run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), cut));
    refused(&w, x, 1, Abort::Form);
    // The first frame is one byte too short for samples and tag.
    let short = |round, r: &mut Vec<u8>| {
        let whole =
            |at: &usize| beside::read(&r[*at..], 2).is_some_and(|f| f[0].len() > 365 && f[1].len() > 365);
        if let (1, Some(at)) = (round, (0..r.len()).rev().find(whole)) {
            let frames = r.split_off(at);
            let frames = beside::read(&frames, 2).expect("frames");
            beside::put(&frames[0][..364], r);
            beside::put(frames[1], r);
        }
    };
    let x =
        run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), short));
    refused(&w, x, 1, Abort::Form);
}

/// The first member changes its handed messages of round 1 under true tags.
struct First<'a>(Pairs, &'a dyn Fn(&mut Vec<u8>));

impl Play for First<'_> {
    fn messages(&mut self, round: usize, seats: &mut [Seat], messages: &mut [Vec<u8>]) {
        if round == 1 {
            let riding = messages[0].split_off(RIDING);
            let context = upload_context(&seats[0].channel.digest, &messages[0][LISTED..SAMPLES]);
            for (k, one) in beside::read(&riding, 2).expect("frames").into_iter().enumerate() {
                let mut bytes = one[..one.len() - 32].to_vec();
                (self.1)(&mut bytes);
                let tag = self.0.tag(1 + k, true, 1, &context, &bytes);
                beside::put(&[&bytes[..], &tag[..]].concat(), &mut messages[0]);
            }
        }
    }
}

#[test]
fn a_fault_of_form_at_the_first_partner_is_refused() {
    let mut w = world();
    let mut first = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut play = First(Pairs::new(&w.members[SET[0]], &SET), change);
        run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut play).err().map(|(at, said)| (at, said[1], said[2]))
    };
    assert_eq!(first(&|_| ()), None);
    assert_eq!(first(&|b| b.truncate(333)), Some((1, Some(Abort::Form), Some(Abort::Form))));
    assert_eq!(first(&|b| b.push(0)), Some((1, Some(Abort::Form), Some(Abort::Form))));
    let mut x = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Honest).expect("a session");
    let (claims, vw, pairs) = (x.claims(3), x.seats[0].channel.digest, Pairs::new(&w.members[SET[0]], &SET));
    let context = check::context(&vw, 0, &claims, SLOTS).expect("a context");
    let said = x.check(&mut w, 0, &|_| claims.clone(), &mut |parts| {
        past_q(&mut [], &mut parts[0][2]);
        let tag = pairs.tag(2, true, 12, &context, &parts[0][2][..CHECK - 32]);
        parts[0][2][CHECK - 32..].copy_from_slice(&tag);
    });
    assert_eq!(said, [Ok(()), Ok(()), Err(Abort::Form)]);
}

/// Changes at the sessions of the parties, before their step on the reply to a round.
fn bent(w: &mut World, round: usize, bend: &dyn Fn(usize, &mut Session)) -> Result<Run, common::Stop> {
    let lie = |now, seats: &mut [Seat], _: &mut Vec<u8>| {
        if now == round {
            seats.iter_mut().enumerate().for_each(|(i, s)| bend(i, s.session.as_mut().expect("a session")));
        }
    };
    run(w, &SET, &plan(A, 2, 1), 0, 5, &mut Change(lie, |_, _: &mut Vec<u8>| ()))
}

#[test]
fn the_early_test_reads_all_places_columns_and_provers() {
    let toward =
        |f: fn(&mut Session, usize)| move |i, s: &mut Session| (0..2 * (i / 2)).for_each(|k| f(s, k));
    let bends = [
        toward(|s, k| s.claim_moved(0, Zq::from_u64(k as u64))),
        toward(|s, k| s.claim_moved(53, Zq::from_u64(k as u64))),
        toward(|s, k| s.claim_moved(64, Zq::from_u64(k as u64))),
        toward(|s, k| s.tag_moved(k, Some(0), 0)),
        toward(|s, k| s.tag_moved(k, Some(19), 54)),
        toward(|s, k| s.tag_moved(k, Some(7), 64)),
        toward(|s, k| s.tag_moved(k, None, 46)),
        toward(|s, k| s.tag_moved(k, None, 47)),
        toward(|s, k| s.tag_moved(k, None, 49)),
        toward(|s, k| s.tag_moved(k, None, 50)),
        toward(|s, k| s.tag_moved(k, None, 52)),
    ];
    for bend in bends {
        let mut w = world();
        let x = bent(&mut w, 3, &bend);
        ends(&w, x, 4, Abort::Column, &[3]);
    }
    let mut w = world();
    w.loaded[3].store().parts(0).0.joined[511] += Zq::ONE;
    let end = bent(&mut w, 3, &|i, s| (0..(i == 1) as usize).for_each(|k| s.tag_moved(k, Some(3), 3))).err();
    assert_eq!(end, Some((4, vec![Some(Abort::Column), None, None])));
    assert_eq!([w.marked(0), w.marked(2), w.marked(3)], [vec![2, 3], vec![], vec![]]);
    // A joined tag of a group is read by Check alone, and both false provers are marked there.
    let mut w = world();
    let mut x = bent(&mut w, 3, &|i, s| (0..(i > 0) as usize).for_each(|k| s.tag_moved(k, None, 54 + 5 * i)))
        .expect("a session");
    let claims = x.claims(3);
    assert_eq!(x.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()), [Err(Abort::Column), Ok(()), Ok(())]);
    assert_eq!(w.marked(0), [2, 3]);
}

/// The share at the roots.
fn hat(w: &mut World, party: usize) -> Vec<Zq> {
    let mut out = w.loaded[party].store().share().to_vec();
    ring::forward(&mut out);
    out
}

/// x + beta x' modulo X^3 - X - 4.
fn padded(beta: &[Zq], x: &[Zq]) -> [Zq; 3] {
    let mut wide = [Zq::ZERO; 5];
    (0..9).for_each(|i| wide[i / 3 + i % 3] += beta[i / 3] * x[3 + i % 3]);
    let four = Zq::from_u64(4);
    [x[0] + wide[0] + four * wide[3], x[1] + wide[1] + wide[3] + four * wide[4], x[2] + wide[2] + wide[4]]
}

/// What Upload, the early test and Multiply send, formed again from the specification.
#[test]
fn places_values_and_lanes_are_those_of_the_specification() {
    let (mut w, c, q) = (world(), A.constants(), plan(A, 2, 2));
    let [open, mut x] = [2, 5].map(|last| run(&mut w, &SET, &q, 0, last, &mut Honest).expect("a run"));
    let (setup, run, toss) = (*w.loaded[0].store().sid(), x.seats[0].channel.sid, x.seats[0].toss);
    let (mut s, mut lanes) =
        (Xof::labelled(b"glaze-levers/early-columns").with(&toss).finish(), [[Zq::ZERO; 75]; 2]);
    for (l, lane) in lanes.iter_mut().enumerate() {
        Zq::fill(&mut s, lane);
        (lane[53 + l], lane[54 - l]) = (Zq::ONE, Zq::ZERO);
    }
    let (mut s, mut chi) = (Xof::labelled(b"glaze-levers/early").with(&x.seen[3]).finish(), [Zq::ZERO; 144]);
    Zq::fill(&mut s, &mut chi);
    let (a, matrix, mut masks) =
        (ring::Vectors::new(w.loaded[0].name(), A, &run, 2, 2), Matrix::read(A, &toss, SLOTS), Vec::new());
    let (mut phases, mut ct) = (Vec::new(), vec![Zq::ZERO; SLOTS]);
    for (i, &prover) in SET.iter().enumerate() {
        let vectors = Vectors::new(&Label { setup, prover, run, using: Use::Upload }, 1, 0, 47 + 2 * 28);
        let own = inner(&vectors, &[vectors.all()], w.loaded[prover].store().own());
        let (m, draws) = (&x.messages[1][i], Draws::new(&fixed("session/draws", prover as u64), &run));
        let pairs = Pairs::new(&w.members[prover], &SET);
        let zero = |label: &str, parts: &[&[u8]], count| {
            let mut out = vec![Zq::ZERO; count];
            pairs.add_zero_q(label, parts, &mut out);
            out
        };
        let [first, second] =
            ["first", "second"].map(|x| zero(&format!("glaze-levers/early-{x}"), &[&run], 9));
        let (groups, y) = (zero("glaze-levers/toward", &[&run], 60), draws.chain("y", 0, c.projection, 47));
        let mut ax = a.inner(&hat(&mut w, prover)[..512]);
        ring::backward(&mut ax);
        ax.iter_mut().for_each(|v| *v = *v * zq::lagrange(&SET, i, 0));
        for (k, one) in beside::read(&m[RIDING..], 2).expect("frames").into_iter().enumerate() {
            let (other, [values, tags, _]) = (k + (k >= i) as usize, open.seats[i].session().macs(k));
            let (h, at, mut due) = (SET[other], 47 + 28 * k, [Vec::new(), Vec::new()]);
            let listed = samples::commit(&own[..47], &values[..47], &draws.chain("er", 0, ERROR, 47));
            let handed =
                samples::commit(&own[at..at + 28], &values[47..], &draws.chain("er", 1 + h, ERROR, 28));
            let (parts, rests) = (
                [Part { first: 0, count: 47 }, Part { first: at, count: 28 }],
                [&listed.rests[..], &handed.rests[..]].concat(),
            );
            let long = &w.loaded[prover].facing(h).0.long;
            samples::pack::<Zq>(&listed.samples, &mut due[0]);
            samples::pack::<Zq>(&handed.samples, &mut due[1]);
            samples::tags::<Zq>(long, &vectors, &parts, &rests, &draws, "dt", h).0.write(&mut due[1]);
            assert!(m[LISTED..SAMPLES] == due[0] && one[..one.len() - 32] == due[1]);
            assert!(values[53..55] == draws.uniform_q("cm", h, 2)[..]);
            assert!(values[47..50] == first[3 * other..][..3] && values[50..53] == second[3 * other..][..3]);
            assert!((0..47).all(|v| values[v] == Zq::from_big(y[v])));
            for (g, l) in (0..10).map(|x| (x / 5, x % 5)) {
                let mask = Zq::from_big(near(draws.chain("g", g, c.lane, 5)[l], Fp::ZERO));
                let (at, pads) = (10 * g + l, &groups[20 * other..]);
                assert!(values[55 + at] == pads[at] + mask && values[60 + at] == pads[5 + at]);
            }
            let digit = samples::digit_q(&w.loaded[h].facing(prover).1.digits);
            let keys = open.seats[other].session().macs(i - (i > other) as usize)[2];
            assert!((0..75).all(|v| keys[v] == tags[v] + digit * values[v]));
            let early = zq::unpack(&x.messages[4][i][179 * k..179 * k + 83], 5).expect("residues");
            assert!((0..2).all(|l| early[3 + l] == zq::dot(&lanes[l], values)));
            for l in 0..3 {
                let (chi, pad) = (&chi[47 * l..47 * (l + 1)], padded(&chi[141..], &values[47..53])[l]);
                assert!(early[l] == zq::dot(chi, &values[..47]) + pad - zq::dot(&matrix.back(chi), &ax));
            }
            masks.extend_from_slice(&values[47..]);
        }
        // A sample is the top of ax + nz + pad, and the phase is nz less the centred rest.
        let (pad, sent) = (zero("glaze-lasting/sample", &[&run], SLOTS), &m[SAMPLES..RIDING]);
        let (tops, mut phase) = (Vector::integers(SLOTS, 73).read_wide(sent), Vec::new());
        for v in 0..SLOTS {
            let nz = Zq::from_big(draws.chain("nz", v / 256, c.noise, 256)[v % 256]);
            let centre = Zq::from_big(I192::from_i128(2 * tops[v] as i128 + 1).shl(58));
            assert!((ax[v] + nz + pad[v] - centre).centred().above(I192::pow2(58)) == 0);
            phase.push(centre - pad[v] - ax[v]);
            ct[v] += centre;
        }
        phases.push((phase, ax, tops, pairs, draws));
    }
    // Rank 0 takes the quotients of sample 0.
    for v in 0..256 {
        let over = Zq::from_u64(10_239 * (phases.iter().map(|p| p.2[v]).sum::<u128>() >> 73) as u64);
        (phases[0].0[v], ct[v]) = (phases[0].0[v] - over, ct[v] - over);
    }
    ring::forward(&mut ct);
    for (i, (phase, ax, _, pairs, draws)) in phases.iter_mut().enumerate() {
        let slots = ring::slots(&Vec::from_iter(phase.iter().map(|v| v.centred().low_i64())));
        assert!(slots[..] == *x.seats[i].session().slots());
        let mut all = a.bilinear(&hat(&mut w, SET[i])[512..], &q.products);
        ring::forward(phase);
        ring::forward(ax);
        let bits = read_long(Vector::integers(768, 3), &x.messages[5][i]);
        for (e, [j, k]) in q.products.iter().enumerate() {
            let one = &mut all[256 * e..256 * (e + 1)];
            for (v, j, k) in (0..256).map(|v| (v, 256 * j + v, 256 * k + v)) {
                let public = if i == 0 { ct[j] * ct[k] } else { Zq::ZERO };
                one[v] =
                    one[v] * zq::lagrange(&SET, i, 0) - ct[j] * ax[k] - ct[k] * ax[j] - phase[j] * phase[k]
                        + public;
            }
            ring::backward(one);
            pairs.add_zero_q("glaze-levers/product", &[&[e as u8, 0], &x.seen[3]], one);
            let pm = draws.chain("pm", e, c.product, 256);
            assert!(
                (0..256).all(|v| bits[256 * e + v] == ring::top(one[v] + Zq::from_big(pm[v]), 3) as u128)
            );
        }
    }
    assert!(masks.iter().enumerate().all(|(a, x)| x.value().bits() > 100 && !masks[..a].contains(x)));
    // What a test has read is erased.
    accepted(&mut x, &mut w, 1);
    for list in x.seats[1].session().macs(1) {
        assert!((0..75).all(|v| (list[v] == Zq::ZERO) != (55..65).contains(&v)));
    }
    let pads = x.seats[1].session().pads();
    assert!((0..78).all(|v| (pads[v] == Zq::ZERO) != (6..16).contains(&(v % 26))));
}

/// The noise moves few samples, so this test reads many.
#[test]
fn each_place_has_its_own_noise() {
    let mut w = world();
    let setup = *w.loaded[0].store().sid();
    for number in 0..8 {
        let x = run(&mut w, &SET, &plan(A, 1, 64), number, 1, &mut Honest).expect("a run");
        let run = x.seats[0].channel.sid;
        for (i, &prover) in SET.iter().enumerate() {
            let vectors = Vectors::new(&Label { setup, prover, run, using: Use::Upload }, 1, 0, 47 + 2 * 648);
            let own = inner(&vectors, &[vectors.all()], w.loaded[prover].store().own());
            let draws = Draws::new(&fixed("session/draws", number << 8 | prover as u64), &run);
            let (listed, riding) = (&x.messages[1][i][LISTED..SAMPLES], &x.messages[1][i][SAMPLES + 2336..]);
            let due = |at: usize, values: &[Zq], number| {
                let (noise, mut out) = (draws.chain("er", number, ERROR, values.len()), Vec::new());
                samples::pack::<Zq>(
                    &samples::commit(&own[at..][..values.len()], values, &noise).samples,
                    &mut out,
                );
                out
            };
            for (k, one) in beside::read(riding, 2).expect("frames").into_iter().enumerate() {
                let (values, h) = (x.seats[i].session().macs(k)[0], SET[k + (k >= i) as usize]);
                assert!(
                    listed == due(0, &values[..47], 0)
                        && one.starts_with(&due(47 + 648 * k, &values[47..], 1 + h))
                );
            }
        }
    }
}

fn bump(at: usize) -> impl Fn(&mut [Zq], &mut [u8]) {
    move |values, _| values.get_mut(at).into_iter().for_each(|x| *x += Zq::ONE)
}

/// The first residue becomes 2^132 - 1.
fn past_q(_: &mut [Zq], bytes: &mut [u8]) {
    if !bytes.is_empty() {
        bytes[..16].fill(255);
        bytes[16] |= 15;
    }
}

#[test]
fn a_moved_value_marks_its_prover_just_under_a_valid_tag() {
    for at in 0..5 {
        let mut w = world();
        let x = handed(&mut w, false, &bump(at));
        ends(&w, x, 4, Abort::Tag, &[]);
        let x = handed(&mut w, true, &past_q);
        ends(&w, x, 4, Abort::Form, &[]);
        handed(&mut w, true, &|_, _| ()).expect("the twin passes");
        let x = handed(&mut w, true, &bump(at));
        ends(&w, x, 4, Abort::Column, &[3]);
    }
    let mut w = world();
    let x = handed(&mut w, true, &|_, bytes| bytes.iter_mut().skip(146).take(1).for_each(|b| *b ^= 1));
    ends(&w, x, 4, Abort::Column, &[3]);
    // The mark lasts, also on the disk, and it bars the sets that hold the marked party.
    for again in [false, true] {
        let x = run(&mut w, &SET, &plan(A, 2, 1), 1, 5, &mut Honest);
        ends(&w, x, 0, Abort::Marked, &[3]);
        true_products(&run(&mut w, &[0, 1, 2], &plan(A, 2, 1), 2, 5, &mut Honest).expect("another set"));
        let fresh = world();
        let stores = glaze_lasting_levers::deal::stores(SMALL, &fresh.members, &[2; 32]).0;
        for (j, store) in stores.into_iter().enumerate().filter(|_| !again) {
            w.loaded[j] = Loaded::settled(&w.members[j], &store.write().0, &w.disks[j]).expect("loads");
        }
    }
}

/// The last member commits to another value at a place, and acts on it.
struct Moved(usize, Zq);
impl Play for Moved {
    fn moved(&self) -> Option<(usize, Zq)> {
        Some((self.0, self.1))
    }
}

fn committed(w: &mut World, place: usize, by: Zq) -> Result<Run, common::Stop> {
    run(w, &SET, &plan(A, 2, 2), 0, 5, &mut Moved(place, by))
}

#[test]
fn other_masks_fail_k4_or_k9_and_mark_nobody() {
    let mut w = world();
    for place in [0, 46, 47, 48, 49, 50, 52] {
        let x = committed(&mut w, place, Zq::ONE);
        ends(&w, x, 4, Abort::Early, &[]);
    }
    committed(&mut w, 53, Zq::ONE).expect("a mask is free");
    let multiple = |bits| Zq::from_u64(P) * Zq::from_big(I192::pow2(bits));
    let halves = |k| Zq::from_big(near(I192::pow2(110).mul_u64(k), Fp::ZERO));
    let (lanes, last) = (5, 55 + 3 * 5 - 1);
    let cases = [
        (last, multiple(60), Ok(())),
        (last + 1 - lanes, halves(3), Ok(())),
        (last + 1 - lanes, halves(5), Err(Abort::LaneBound)),
        (last + 1 - lanes, Zq::ONE, Err(Abort::LaneClass)),
        (last, Zq::ONE, Err(Abort::LaneClass)),
        (last, multiple(69), Err(Abort::LaneBound)),
        (last, -multiple(69), Err(Abort::LaneBound)),
        (last + 1, multiple(0), Err(Abort::LaneBound)),
        (last + lanes, Zq::ONE, Err(Abort::LaneBound)),
    ];
    for (place, by, end) in cases {
        let mut x = committed(&mut w, place, by).expect("a session");
        accepted(&mut x, &mut w, 0);
        let claims = x.claims(5);
        assert_eq!(x.check(&mut w, 1, &|_| claims.clone(), &mut |_| ())[..2], [end; 2], "place {place}");
    }
    assert!(SET.iter().all(|&j| w.marked(j).is_empty()));
}

#[test]
fn a_false_claim_fails_k9_and_two_lists_of_claims_fail_the_tags() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(A, 2, 5), 0, 5, &mut Honest).expect("a session");
    let claims = x.claims(30);
    let changed = |f: &dyn Fn(&mut Claim)| {
        let mut other = claims.clone();
        f(&mut other[29]);
        other
    };
    let (value, factor) = (changed(&|c| c.value = c.value + Fp::ONE), changed(&|c| c.terms[1].1 = Fp::ONE));
    assert_eq!(x.check(&mut w, 0, &|_| value.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
    assert_eq!(x.check(&mut w, 1, &|_| factor.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
    let split = |i| if i == 2 { value.clone() } else { claims.clone() };
    assert_eq!(x.check(&mut w, 2, &split, &mut |_| ()), [Err(Abort::Tag); 3]);
    // A group serves once, also after a refusal, and claims read slots of the session.
    for group in [0, 2, 5] {
        assert_eq!(x.check(&mut w, group, &|_| claims.clone(), &mut |_| ()), [Err(Abort::State); 3]);
    }
    let (none, term) = (Claim { terms: Vec::new(), value: Fp::ZERO }, (0, Fp::ONE));
    for (count, fits) in [(65_535, true), (65_536, false)] {
        assert_eq!(check::context(&[0; 64], 0, &vec![none.clone(); count], SLOTS).is_some(), fits);
        let long = Claim { terms: vec![term; count], value: Fp::ZERO };
        assert_eq!(check::context(&[0; 64], 0, &[long], SLOTS).is_some(), fits);
    }
    let outside = changed(&|c| c.terms[0].0 = SLOTS);
    assert_eq!(x.check(&mut w, 3, &|_| outside.clone(), &mut |_| ()), [Err(Abort::State); 3]);
    accepted(&mut x, &mut w, 3);
    let short = &mut |parts: &mut [Vec<Vec<u8>>]| parts[2].iter_mut().for_each(|p| p.truncate(CHECK - 1));
    assert_eq!(x.check(&mut w, 4, &|_| claims.clone(), short), [Err(Abort::Form), Err(Abort::Form), Ok(())]);
    assert!(SET.iter().all(|&j| w.marked(j).is_empty()));
}

#[test]
fn a_moved_field_of_check_marks_its_prover_just_under_a_valid_tag() {
    for at in [0, 4] {
        let mut w = world();
        let mut x = run(&mut w, &SET, &plan(A, 2, 5), 0, 5, &mut Honest).expect("a session");
        let (claims, vw, pairs) = (x.claims(3), x.seats[0].channel.digest, Pairs::new(&w.members[3], &SET));
        let mut play = |w: &mut World, group, tagged: bool, change: &dyn Fn(&mut [Zq], &mut [u8])| {
            let context = check::context(&vw, group, &claims, SLOTS).expect("a context");
            x.check(w, group, &|_| claims.clone(), &mut |parts| {
                let mut both = parts[2][..2].concat();
                rehand(tagged.then_some((&pairs, 12, &context)), &mut both, 5, change);
                (parts[2][0], parts[2][1]) = (both[..CHECK].to_vec(), both[CHECK..].to_vec());
            })
        };
        assert_eq!(play(&mut w, 0, false, &bump(at)), [Err(Abort::Tag), Err(Abort::Tag), Ok(())]);
        assert_eq!(play(&mut w, 1, true, &past_q), [Err(Abort::Form), Err(Abort::Form), Ok(())]);
        assert_eq!(play(&mut w, 2, true, &|_, _| ()), [Ok(()); 3]);
        assert!(w.marked(0).is_empty());
        assert_eq!(play(&mut w, 3, true, &bump(at)), [Err(Abort::Column), Err(Abort::Column), Ok(())]);
        assert_eq!([w.marked(0), w.marked(2), w.marked(3)], [vec![3], vec![3], vec![]]);
        assert_eq!(play(&mut w, 4, true, &|_, _| ())[..2], [Err(Abort::Marked); 2]);
    }
}

struct Unwritten;
impl Play for Unwritten {
    fn writes(&self) -> bool {
        false
    }
}

#[test]
fn no_step_runs_while_a_write_is_owed() {
    let mut w = world();
    let mut open = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Honest).expect("a session");
    let end = run(&mut w, &SET, &plan(A, 2, 1), 1, 5, &mut Unwritten).err();
    assert_eq!(end, Some((4, vec![Some(Abort::Unwritten); 3])));
    let end = run(&mut w, &SET, &plan(A, 2, 1), 2, 5, &mut Honest).err();
    assert_eq!(end, Some((0, vec![Some(Abort::Unwritten); 3])));
    let claims = open.claims(2);
    assert_eq!(open.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()), [Err(Abort::Unwritten); 3]);
    // The verdicts of Check wait for the write too.
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Honest).expect("a session");
    let vw = [7; 64];
    let mut call =
        |i: usize| x.seats[i].session.as_mut().expect("a session").check(&w.loaded[SET[i]], 0, &claims, &vw);
    let ((own, own_sent), b, c) =
        (call(0).expect("a call"), call(1).expect("a call"), call(2).expect("a call").1);
    let incoming = [&b.1[..CHECK], &c[..CHECK]].concat();
    let s = x.seats[0].session();
    let read = s.read_check(&w.loaded[0], own, &incoming).expect("read");
    let again = x.seats[1].session();
    let read_b =
        again.read_check(&w.loaded[2], b.0, &[&own_sent[..CHECK], &c[CHECK..]].concat()).expect("read");
    assert_eq!(again.test(&mut w.loaded[2], read_b, &[0; 3]).err(), Some(Abort::State));
    let (tested, owed) = s.test(&mut w.loaded[0], read, &[0, 1 << 40]).expect("tested");
    assert_eq!(s.accept(&w.loaded[0], tested), Err(Abort::Unwritten));
    // The caller's verdicts mark in the same act.
    w.loaded[0].written(owed).expect("the list that is owed");
    assert_eq!(w.marked(0), [3]);
}

#[test]
fn k9_holds_at_its_bound() {
    let mut w = world();
    let x = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Honest).expect("a session");
    for (lane, past) in [0, 2, 4].into_iter().flat_map(|l| [(l, 0), (l, 1)]) {
        let edge = I192::pow2(112).add(I192::from_i64(past));
        for lw in [edge, I192::ZERO.sub(edge)] {
            let (mut sums, mut class) = (vec![Zq::ZERO; 5], vec![Fp::ZERO; 5]);
            (sums[lane], class[lane]) = (Zq::from_big(lw), mod_p(lw));
            let said = x.seats[0].session().accept(&w.loaded[0], check::Tested::of(sums, class));
            assert_eq!(said.err(), (past == 1).then_some(Abort::LaneBound));
        }
    }
}

#[test]
fn a_session_ends_with_its_load() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(A, 2, 1), 0, 5, &mut Honest).expect("a session");
    let store = glaze_lasting_levers::deal::stores(SMALL, &w.members, &[2; 32]).0.remove(0).write().0;
    let again = Loaded::settled(&w.members[0], &store, &w.disks[0]).expect("a second load");
    let s = x.seats[0].session.as_mut().expect("a session");
    assert_eq!(s.check(&again, 0, &[], &[7; 64]).err(), Some(Abort::Task));
    assert!(s.check(&w.loaded[0], 0, &[], &[7; 64]).is_ok());
}

/// A mark ends each other open session with the marked member at its next step that reads the store.
#[test]
fn marks_are_read_at_each_step() {
    for (class, last) in [(A, 0), (A, 3), (HashedA, 1)] {
        let mut w = world();
        let mut open = run(&mut w, &SET, &plan(class, 2, 1), 5, last, &mut Honest).expect("an open session");
        handed(&mut w, true, &bump(0)).err().expect("a mark");
        let seat = &mut open.seats[0];
        let (parties, project) =
            (seat.channel.parties.clone(), session::fields(session::Step::Project, &open.plan));
        let mut sums = Vec::new();
        Vector::integers(70, 76).write_wide(&mut sums, &[3 << 73; 70]);
        let z = moulin_mpc::channel::Landed::whole(project, parties.clone(), sums);
        let none = moulin_mpc::channel::Landed::whole(Vec::new(), parties, Vec::new());
        let (s, loaded) = (seat.session.as_mut().expect("a session"), &mut w.loaded[0]);
        let said = match last {
            0 => s.uploaded(loaded, &[0; 64], &none, 0, &[], &[], &[]).err(),
            1 => s.projected(&z, 0).and_then(|()| s.early(loaded, &[0; 64], &[0; 64])).err(),
            _ => s.test_early(loaded, &[0; 64], &none, 0).err(),
        };
        assert_eq!(said, Some(Abort::Marked));
    }
}

#[test]
fn marks_are_read_at_all_steps_of_check() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(A, 2, 3), 5, 5, &mut Honest).expect("an open session");
    let claims = x.claims(2);
    let mut call = |w: &World, i: usize, group| {
        x.seats[i].session.as_mut().expect("a session").check(&w.loaded[SET[i]], group, &claims, &[7; 64])
    };
    let made: Vec<_> = (0..6).map(|i| call(&w, i % 3, i / 3).expect("a call")).collect();
    let incoming = |g: usize| [&made[3 * g + 1].1[..CHECK], &made[3 * g + 2].1[..CHECK]].concat();
    let (first, second, mut own) = (incoming(0), incoming(1), made.into_iter().step_by(3).map(|x| x.0));
    let read =
        x.seats[0].session().read_check(&w.loaded[0], own.next().expect("a call"), &first).expect("read");
    handed(&mut w, true, &bump(0)).err().expect("a mark");
    let s = x.seats[0].session.as_mut().expect("a session");
    assert_eq!(s.check(&w.loaded[0], 2, &claims, &[7; 64]).err(), Some(Abort::Marked));
    assert_eq!(s.read_check(&w.loaded[0], own.next().expect("a call"), &second).err(), Some(Abort::Marked));
    assert_eq!(s.test(&mut w.loaded[0], read, &[0; 2]).err(), Some(Abort::Marked));
}

#[test]
fn steps_run_once_and_in_order() {
    let mut w = world();
    for last in [0, 1, 2, 3, 4, 5] {
        for step in 0..8 {
            let mut x = run(&mut w, &SET, &plan(A, 1, 1), 0, last, &mut Honest).expect("a session");
            let seat = &mut x.seats[0];
            let none =
                moulin_mpc::channel::Landed::whole(Vec::new(), seat.channel.parties.clone(), Vec::new());
            let (s, loaded, due) =
                (seat.session.as_mut().expect("a session"), &mut w.loaded[0], [0, 1, 2, 4, 6, 7][last]);
            let mut call = |s: &mut Session, step| match step {
                0 => s.uploaded(loaded, &[0; 64], &none, 0, &[], &[], &[]).err(),
                1 => s.project(&[0; 64]).err(),
                2 => s.projected(&none, 0).err(),
                3 => s.early(loaded, &[0; 64], &[0; 64]).err(),
                4 => s.test_early(loaded, &[0; 64], &none, 0).err(),
                5 => s.multiply(loaded).err(),
                6 => s.multiplied(&[]).err(),
                _ => s.check(loaded, 0, &[], &[0; 64]).err(),
            };
            if step != due {
                assert_eq!(call(s, step), Some(Abort::State), "step {step} after round {last}");
                // A refused step ends the session, but for a refused call of Check.
                assert!(step == 7 || call(s, due) == Some(Abort::State));
            }
        }
    }
}

#[test]
fn upload_refuses_plans_past_the_caps_and_sets_under_t() {
    let w = world();
    let upload = |party: usize, set: &[usize], plan: Plan| {
        let pairs = Pairs::new(&w.members[party], set);
        Session::upload(&w.loaded[0], pairs, plan, &[1; 64], &[2; 64], Draws::new(&[3; 64], &[1; 64])).err()
    };
    let with = |products: &[[usize; 2]]| Plan { products: products.to_vec(), ..plan(A, 3, 1) };
    for good in [
        plan(A, 16, 64),
        plan(HashedB, 64, 0),
        Plan { last: 3, ..with(&[[0, 0], [1, 1], [2, 2], [0, 2], [1, 2]]) },
    ] {
        assert_eq!(upload(0, &SET, good), None);
    }
    let many =
        Vec::from_iter((0..6).map(|j| [j, j]).chain((0..10).map(|x| [x / 5, 1 + x / 5 + x % (5 - x / 5)])));
    let five = |count: usize| Plan {
        products: [&many[..11], &[[1, 2], [1, 3], [1, 4], [1, 5], [2, 3]]].concat()[..count].to_vec(),
        ..plan(A, 6, 1)
    };
    assert_eq!([upload(0, &SET, five(15)), upload(0, &SET, five(16))], [None, Some(Abort::Task)]);
    let bad = [
        plan(A, 0, 1),
        plan(A, 17, 1),
        plan(HashedB, 65, 1),
        plan(A, 1, 65),
        Plan { last: 4, ..plan(A, 3, 1) },
        with(&[[0, 0], [1, 1]]),
        with(&[[0, 0], [2, 2], [1, 1]]),
        with(&[[0, 0], [1, 1], [2, 2], [1, 1]]),
        with(&[[0, 0], [1, 1], [2, 2], [1, 0]]),
        with(&[[0, 0], [1, 1], [2, 2], [1, 3]]),
        with(&[[0, 0], [1, 1], [2, 2], [0, 1], [0, 1]]),
        with(&[[0, 0], [1, 1], [2, 2], [1, 2], [0, 1]]),
    ];
    for bad in bad {
        assert_eq!(upload(0, &SET, bad), Some(Abort::Task));
    }
    assert_eq!(upload(0, &[0, 2], plan(A, 1, 1)), Some(Abort::Task));
    assert_eq!(upload(2, &SET, plan(A, 1, 1)), Some(Abort::Task));
}
