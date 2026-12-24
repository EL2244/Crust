//! Refusals of programs, requests, keys and byte forms, each beside a twin that passes.
mod common;

use common::set_up;
use harness::{Meter, seed::Seeds};
use large_engine::Abort::{Malformed, Order, Test};
use large_engine::base::{Data, Planes, Ring};
use large_engine::keys::{self, Keys, Request, Salt};
use large_engine::list::{self, Part};
use large_engine::points::Terms;
use large_engine::program::{Form, Plan, Program, Shape, Star, To, Wire, deals};
use large_engine::relay::Relay;
use large_engine::run::Run;
use large_engine::setup::{self, Setup};
use large_engine::{groups, hash};

const T: Terms = Terms::new(5, 1, 2);

fn plan() -> (Plan, Wire) {
    let mut p = Program::new(&T);
    let (x, key) = (p.source(Ring::Bit, Shape::Lanes, 3), p.given(Ring::Bit, Shape::Equal, 3));
    let out = p.keep(Form { products: vec![(x, key)], ..Form::default() });
    (p.finish().unwrap(), out)
}

fn salt(k: &Keys) -> Salt {
    Salt::draw(k, &[1; 64], &[7; 64])
}

fn request(keys: &[Keys]) -> Request {
    Request {
        kid: [1; 64],
        setup: keys[0].name(),
        body: vec![2],
        salts: keys.iter().map(|k| salt(k).bytes()).collect(),
    }
}

fn zeros(count: usize) -> (Vec<Data>, Vec<Data>) {
    (vec![Data::Bit(Planes::new(8, count))], vec![])
}

#[test]
fn programs_outside_the_rules_are_refused() {
    let refused = |t: Terms, build: &dyn Fn(&mut Program, Wire, Wire)| {
        let mut p = Program::new(&t);
        let (a, b) = (p.source(Ring::Bit, Shape::Lanes, 4), p.source(Ring::Small, Shape::Lanes, 4));
        p.keep(Form { products: vec![(a, a)], ..Form::default() });
        build(&mut p, a, b);
        p.finish().is_err()
    };
    let form = |a, b| Form { products: vec![(a, b)], ..Form::default() };
    assert!(!refused(T, &|p, a, b| _ =
        (p.lift(Ring::Small, 17, Some(form(a, a)), 4), p.keep_values(form(b, b), To::Rows))));
    assert!(
        refused(Terms::new(T.n, T.f, 3), &|_, _, _| ()) && refused(Terms::new(T.n, T.f, 1), &|_, _, _| ())
    );
    assert!(refused(T, &|p, a, b| _ = p.keep(form(a, b))));
    assert!(refused(T, &|p, _, _| {
        let q = p.source(Ring::Q, Shape::Lanes, 4);
        let minus = p.sum(&[(q, u64::MAX)], 0);
        p.keep(form(q, minus));
    }));
    for (constant, bad) in [(mldsa::Q as u64 - 1, false), (mldsa::Q as u64, true)] {
        let sum = |p: &mut Program, _, _| {
            let q = p.source(Ring::Q, Shape::Lanes, 4);
            p.sum(&[(q, 1)], constant);
        };
        assert_eq!(refused(T, &sum), bad);
    }
    assert!(refused(T, &|p, a, _| _ = p.keep_values(form(a, a), To::Same(Shape::Equal))));
    assert!(refused(T, &|p, a, _| _ = p.lift(Ring::Small, 18, Some(form(a, a)), 4)));
    assert!(refused(T, &|p, _, b| _ = p.lift(Ring::Small, 17, Some(form(b, b)), 4)));
    assert!(
        refused(T, &|p, a, _| _ = p.part(a, 1, 4)) && refused(T, &|p, a, _| _ = p.part(a, usize::MAX, 4))
    );
    assert!(refused(T, &|p, _, _| _ = p.sum(&[], 0)) && refused(T, &|p, _, _| _ = p.join(&[])));
    let mut other = Program::new(&T);
    let far = (0..9).map(|_| other.source(Ring::Bit, Shape::Lanes, 4)).last().unwrap();
    assert!(refused(T, &|p, a, _| _ = p.keep(form(a, far))));
    assert!(refused(T, &|p, _, b| {
        let three = p.part(b, 0, 3);
        p.keep_values(form(three, three), To::Rows);
    }));
    for (ring, period, bad) in [(Ring::Bit, 128, false), (Ring::Bit, 64, true), (Ring::Q, 128, true)] {
        let star = |p: &mut Program, _, _| {
            let x = p.source(ring, Shape::Lanes, period);
            p.keep_values(
                Form { star: Some(Star { x, s: x, period, runs: 1 }), ..Form::default() },
                To::Plain,
            );
        };
        assert_eq!(refused(T, &star), bad);
    }
    assert!(refused(T, &|p, _, _| _ = p.source(Ring::Bit, Shape::Low(1), 1)));
    assert!(refused(T, &|p, _, _| {
        let single = p.source(Ring::Bit, Shape::OneLanes, 4);
        p.keep(form(single, single));
    }));
}

#[test]
fn a_start_needs_its_salt_keys_and_points() {
    let (keys, other) = (keys::deal(&T, &[1; 64]), keys::deal(&T, &[2; 64]));
    let start = |k: &Keys, r: &Request, s: Salt, x| Run::start(k, plan().0, r, s, x, &[3; 32]).map(|_| ());
    let r = request(&keys);
    assert_eq!(start(&keys[0], &r, salt(&keys[0]), zeros(3)), Ok(()));
    assert_eq!(start(&keys[0], &r, salt(&keys[1]), zeros(3)), Err(Order));
    assert_eq!(start(&other[0], &r, salt(&keys[0]), zeros(3)), Err(Order));
    assert_eq!(start(&keys[0], &Request { kid: [2; 64], ..r.clone() }, salt(&keys[0]), zeros(3)), Err(Order));
    assert_eq!(start(&keys[0], &r, salt(&keys[0]), zeros(4)), Err(Order));
    let mut past = zeros(3);
    if let Data::Bit(x) = &mut past.0[0] {
        x.data[5] = 8;
        assert_eq!(start(&keys[0], &r, salt(&keys[0]), past), Err(Order));
    }
    assert_eq!(start(&keys[0], &r, salt(&keys[0]), (vec![], vec![])), Err(Order));
    assert_eq!(start(&keys[0], &r, salt(&keys[0]), (zeros(3).0, zeros(3).0)), Err(Order));
    assert!(
        Request::decode(&r.encode(), 5) == Ok(r.clone()) && Request::decode(&r.encode()[1..], 5).is_err()
    );
    assert!(Keys::decode(&keys[2].encode()).is_ok() && Keys::decode(&keys[2].encode()[1..]).is_err());
}

#[test]
fn steps_need_their_keys_lengths_and_order() {
    let (keys, (plan, out)) = (keys::deal(&T, &[1; 64]), plan());
    let (r, changed) = (request(&keys), keys::deal(&T, &[2; 64]).swap_remove(0).renamed(keys[0].name()));
    for fault in 0..3 * plan.rounds() + 1 {
        let start =
            |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), zeros(3), &[1 + k.me() as u8; 32]).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
        let mut relay = Relay::new(plan.clone(), &r).unwrap();
        for round in 0..plan.rounds() {
            assert!(runs[0].output(out).is_err() && runs[0].digest().is_err());
            if fault == 3 * round {
                sent[1].push(0);
                assert_eq!((relay.round(&sent), relay.round(&sent)), (Err(Malformed), Err(Order)));
                break;
            }
            let mut replies = relay.round(&sent).unwrap();
            if fault / 3 == round {
                replies[0].extend((fault % 3 == 1).then_some(0));
                let (with, why) = if fault % 3 == 1 { (&keys[0], Malformed) } else { (&changed, Order) };
                assert_eq!(runs[0].step(with, &replies[0], &[8; 32]), Err(why));
                assert_eq!(runs[0].step(&keys[0], &replies[0], &[8; 32]), Err(Order));
                assert!(runs[0].output(out).is_err() && runs[0].digest().is_err());
                break;
            }
            let step = |j: usize| {
                runs[j].step(&keys[j], &replies[j], &[1 + j as u8; 32]).unwrap().unwrap_or_default()
            };
            sent = (0..T.n).map(step).collect();
        }
        if fault == 3 * plan.rounds() {
            assert!(
                relay.ended() && relay.round(&sent) == Err(Order) && Ok(relay.digest()) == runs[0].digest()
            );
            assert!(runs[0].step(&keys[0], &[], &[8; 32]) == Err(Order) && runs[0].output(out).is_ok());
        }
    }
}

#[test]
fn a_plan_on_keys_of_three_needs_them() {
    let mut p = Program::new(&T);
    let x = p.source(Ring::Bit, Shape::Lanes, 3);
    p.keep(Form { products: vec![(x, x)], ..Form::default() });
    p.on_groups();
    let plan = p.finish().unwrap();
    for (keys, good) in [(keys::deal(&T, &[1; 64]), false), (keys::deal_groups(&T, &[1; 64]), true)] {
        let k = Keys::decode(&keys[0].encode()).unwrap();
        let start = Run::start(&k, plan.clone(), &request(&keys), salt(&k), (vec![], vec![]), &[3; 32]);
        assert_eq!((start.is_ok(), large_engine::groups::Setup::new(&k, &[1; 64]).is_err()), (good, good));
    }
}

#[test]
fn a_set_up_needs_its_own_key_distinct_keys_and_its_salt() {
    let kems: Vec<_> = (0..5).map(|j| setup::kem_key(&[j + 1; 64])).collect();
    let new = |me: usize, kems: &[Vec<u8>]| Setup::new(&T, me, kems, &[1; 64], &[9; 64]);
    let with = |at: usize, key: &[u8]| {
        (0..5).map(|j| if j == at { key.to_vec() } else { kems[j].clone() }).collect::<Vec<_>>()
    };
    assert!(new(1, &kems).is_err() && new(5, &kems).is_err() && new(0, &kems[..4]).is_err());
    assert!(new(0, &with(2, &kems[3])).is_err() && new(0, &with(2, &kems[2][1..])).is_err());
    let keys = keys::deal(&T, &[1; 64]);
    for change in [0, 1] {
        let (pairs, salt) = new(0, &kems).unwrap();
        let mut salts = salt.repeat(5);
        salts[0] ^= change;
        assert_eq!(pairs.step(&salts).err(), (change == 1).then_some(Order));
        let (three, salt) = groups::Setup::new(&keys[0], &[9; 64]).unwrap();
        let mut salts = salt.repeat(5);
        salts[0] ^= change;
        assert_eq!(three.step(&salts).err(), (change == 1).then_some(Order));
    }
}

#[test]
fn keys_fit_their_salt_their_plan_and_their_form() {
    let (keys, other) = (keys::deal(&T, &[1; 64]), keys::deal(&T, &[2; 64]));
    let mut r = request(&keys);
    r.salts[0] = salt(&other[0]).bytes();
    assert_eq!(Run::start(&keys[0], plan().0, &r, salt(&other[0]), zeros(3), &[3; 32]).err(), Some(Order));
    let planned = Terms::new(7, 1, 2);
    for (terms, good) in [(planned, true), (Terms::new(7, 2, 2), false), (Terms::new(7, 1, 3), false)] {
        let (mut p, keys) = (Program::new(&planned), keys::deal(&terms, &[1; 64]));
        let x = p.source(Ring::Bit, Shape::Lanes, 3);
        p.keep(Form { products: vec![(x, x)], ..Form::default() });
        let start = Run::start(
            &keys[0],
            p.finish().unwrap(),
            &request(&keys),
            salt(&keys[0]),
            (vec![], vec![]),
            &[3; 32],
        );
        assert_eq!(start.is_ok(), good);
    }
    for (at, to, good) in [(3, 4, true), (3, 5, false), (1, 2, false), (2, 1, false)] {
        let mut stored = keys[0].encode().to_vec();
        let end = stored.len() - 64;
        stored[at] = to;
        let sum = hash::digest("large-engine/keys", &[&stored[..end]]);
        stored[end..].copy_from_slice(&sum);
        assert_eq!(Keys::decode(&stored).is_ok(), good);
    }
}

/// The message of round 2 ends in one residue, whose 23 bits leave one fill bit.
#[test]
fn residues_fill_bits_and_degrees_are_tested() {
    let (keys, mut p) = (keys::deal(&T, &[1; 64]), Program::new(&T));
    let x = p.source(Ring::Q, Shape::Lanes, 1);
    p.keep(Form { products: vec![(x, x)], ..Form::default() });
    let (plan, r) = (p.finish().unwrap(), request(&keys));
    for (end, good) in [([0, 0xe0, 0x7f], true), ([1, 0xe0, 0x7f], false), ([0, 0, 0x80], false)] {
        let start = |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), (vec![], vec![]), &[3; 32]).unwrap();
        let (mut runs, sent): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
        let mut relay = Relay::new(plan.clone(), &r).unwrap();
        let replies = relay.round(&sent).unwrap();
        let mut sent: Vec<_> =
            (0..T.n).map(|j| runs[j].step(&keys[j], &replies[j], &[8; 32]).unwrap().unwrap()).collect();
        sent[1][128..].copy_from_slice(&end);
        assert_eq!(relay.round(&sent).err(), (!good).then_some(Malformed));
    }
    let sent: Vec<_> =
        keys.iter().map(|k| list::send(k, &[1; 64], &[Data::Bit(Planes::new(8, 1))], 0)).collect();
    let relay = |degree| list::relay(&T, &[Part { ring: Ring::Bit, count: 1, degree }], &sent).err();
    assert_eq!((relay(3), relay(4)), (None, Some(Order)));
}

/// A fault in the first part of a list wins over one in the last, and a short first message is refused.
#[test]
fn the_first_fault_of_a_list_or_of_macs_wins() {
    let (keys, own) = (keys::deal(&T, &[1; 64]), [Data::Bit(Planes::new(8, 1)), Data::Q(Planes::new(1, 1))]);
    let parts = |first, last| {
        [Part { ring: Ring::Bit, count: 1, degree: first }, Part { ring: Ring::Q, count: 1, degree: last }]
    };
    let sent: Vec<_> = keys.iter().map(|k| list::send(k, &[1; 64], &own, 0)).collect();
    let mut bent = sent.clone();
    bent[0][0] = 2;
    let relay = |parts: [Part; 2], sent: &[Vec<u8>]| list::relay(&T, &parts, sent).err();
    assert_eq!((relay(parts(1, 1), &sent), relay(parts(4, 1), &sent)), (None, Some(Order)));
    assert_eq!((relay(parts(1, 4), &sent), relay(parts(1, 4), &bent)), (Some(Order), Some(Malformed)));
    assert_eq!((relay(parts(1, 1), &bent), relay(parts(9, 1), &bent)), (Some(Malformed), Some(Order)));
    let (plan, r) = (plan().0, request(&keys));
    let start = |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), zeros(3), &[3; 32]).unwrap().1;
    let mut sent: Vec<_> = keys.iter().map(start).collect();
    assert!(Relay::new(plan.clone(), &r).unwrap().round(&sent).is_ok());
    sent[0].truncate(32 * (T.n - 1) - 1);
    assert_eq!(Relay::new(plan, &r).unwrap().round(&sent), Err(Malformed));
}

/// Facts on which hiding rests: f + 1 dealers for each chosen wire, and the name of the batch or set-up in each stream.
#[test]
fn dealers_and_names() {
    let t = Terms::most(7, 2);
    assert!((0..40).all(|i| (0..7).filter(|j| deals(&t, 3, i, *j)).count() == 3));
    let keys = keys::deal_groups(&t, &[1; 64]);
    for three in [false, true] {
        let mut p = Program::new(&t);
        if three {
            p.on_groups();
        }
        let x = p.source(Ring::Bit, Shape::Lanes, 64 * 40);
        p.keep(Form { products: vec![(x, x)], ..Form::default() });
        let plan = p.finish().unwrap();
        let list = |body| {
            let r = Request { body: vec![body], ..request(&keys) };
            Run::start(&keys[0], plan.clone(), &r, salt(&keys[0]), (vec![], vec![]), &[3; 32]).unwrap().1
        };
        let (a, b) = (list(1), list(2));
        assert!(a == list(1) && (192..992).step_by(16).all(|i| a[i..i + 16] != b[i..i + 16]));
    }
    let pairs = keys::deal(&t, &[1; 64]);
    let run = |fresh: u8| {
        let (mut states, mut sent): (Vec<_>, Vec<_>) =
            pairs.iter().map(|k| groups::Setup::new(k, &[fresh; 64]).unwrap()).unzip();
        let mut second = Vec::new();
        for round in 1..groups::ROUNDS {
            let replies = groups::relay(&t, round, &sent).unwrap();
            (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
            second.push(sent[0][..32].to_vec());
        }
        let replies = groups::relay(&t, groups::ROUNDS, &sent).unwrap();
        let stored = states.swap_remove(0).finish(&replies[0]).unwrap().encode();
        (second.swap_remove(0), stored[132 + 32 * 7..stored.len() - 64].to_vec())
    };
    let (a, b) = (run(1), run(2));
    let xor = |x: &[u8], y: &[u8]| x.iter().zip(y).map(|(x, y)| x ^ y).collect::<Vec<_>>();
    assert!(xor(&a.1, &b.1).chunks(32).all(|gap| gap != [0; 32] && gap != xor(&a.0, &b.0)));
}

/// Holder 0 runs a plan with another constant, or gives a residue from q on.
#[test]
fn split_plans_fail_join_and_given_residues_lie_under_q() {
    let keys = keys::deal(&T, &[1; 64]);
    let plan = |constant| {
        let mut p = Program::new(&T);
        let x = p.given(Ring::Q, Shape::Equal, 1);
        let y = p.sum(&[(x, 1)], constant);
        p.keep(Form { products: vec![(x, y)], ..Form::default() });
        p.finish().unwrap()
    };
    let start = |k: &Keys, constant, point| {
        let given = vec![Data::Q(Planes { planes: 1, count: 1, data: vec![point] })];
        Run::start(k, plan(constant), &request(&keys), salt(k), (given, vec![]), &[3; 32])
    };
    assert!(start(&keys[0], 1, mldsa::Q - 1).is_ok() && start(&keys[0], 1, mldsa::Q).is_err());
    for other in [1, 2] {
        let each = |k: &Keys| start(k, if k.me() == 0 { other } else { 1 }, 5).unwrap();
        let (mut runs, sent): (Vec<_>, Vec<_>) = keys.iter().map(each).unzip();
        let mac = |from: usize, to: usize, i: usize| sent[from][32 * (to - (to > from) as usize) + i];
        let sum =
            |to| (0..32).map(|i| (0..T.n).filter(|l| *l != to).fold(0, |x, l| x ^ mac(l, to, i))).collect();
        let ends = (0..T.n).map(|j| {
            runs[j]
                .step(
                    &keys[j],
                    &{
                        let x: Vec<u8> = sum(j);
                        x
                    },
                    &[8; 32],
                )
                .err()
        });
        assert!(ends.into_iter().all(|x| (x == Some(Test)) == (other == 2)));
    }
}

#[test]
fn keys_name_their_holders_and_lists_hide_lanes_past_the_count() {
    let seeds = Seeds::Fixed("holders");
    let keys = set_up(&mut Meter::new(T.n), &T, seeds).unwrap();
    let kems: Vec<_> = (0..T.n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect();
    assert_eq!(*Keys::decode(&keys[1].encode()).unwrap().holders(), setup::holders(&kems).unwrap());
    let list = |word| {
        list::send(&keys[0], &[1; 64], &[Data::Bit(Planes { planes: 8, count: 3, data: vec![word; 8] })], 0)
    };
    assert!(list(5) == list(0xfd) && list(5) != list(4));
}

#[test]
fn places_enter_the_digest_of_a_plan_and_a_torn_store_is_refused() {
    let plan = |square: bool| {
        let mut p = Program::new(&T);
        let [x, y] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 1));
        p.keep(Form { products: vec![(x, if square { x } else { y })], ..Form::default() });
        p.finish().unwrap().digest()
    };
    let mut torn = keys::deal(&T, &[1; 64])[0].encode();
    torn[200] ^= 1;
    assert!(plan(true) != plan(false) && Keys::decode(&torn).is_err());
}

#[test]
fn a_relay_that_refused_has_not_ended_and_slots_fit_the_field() {
    let (keys, (plan, _)) = (keys::deal(&T, &[1; 64]), plan());
    let r = request(&keys);
    let start =
        |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), zeros(3), &[1 + k.me() as u8; 32]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
    let mut relay = Relay::new(plan.clone(), &r).unwrap();
    for _ in 1..plan.rounds() {
        let replies = relay.round(&sent).unwrap();
        sent = (0..T.n).map(|j| runs[j].step(&keys[j], &replies[j], &[7; 32]).unwrap().unwrap()).collect();
    }
    sent[0].pop();
    assert!(relay.round(&sent).is_err() && !relay.ended() && Terms::most(200, 20).valid());
}

#[test]
fn the_digest_of_holders_takes_whole_keys_only() {
    let key = large_engine::setup::kem_key(&[1; 64]);
    let holders = large_engine::setup::holders;
    assert!(holders(&[key.clone(), key.clone()]).is_some() && holders(&[vec![], key.repeat(2)]).is_none());
    assert!(holders(&[key.clone(), [&key[..], &[0]].concat()]).is_none());
}

#[test]
fn terms_need_a_point_above_twice_the_degree() {
    assert!(Terms::new(7, 2, 2).valid() && !Terms::new(6, 2, 2).valid());
}

#[test]
fn a_reply_to_a_list_has_no_byte_to_spare() {
    let (keys, own) = (keys::deal(&T, &[1; 64]), [Data::Bit(Planes::new(8, 1))]);
    let parts = [Part { ring: Ring::Bit, count: 1, degree: T.f }];
    let sent: Vec<_> = keys.iter().map(|k| list::send(k, &[1; 64], &own, 0)).collect();
    let reply = list::relay(&T, &parts, &sent).unwrap().0.swap_remove(0);
    let take = |b: &[u8]| list::take(&keys[0], &[1; 64], (&parts, &own), b, 0).err();
    assert_eq!((take(&reply), take(&[&reply[..], &[0]].concat())), (None, Some(Malformed)));
}

#[test]
fn a_fault_in_an_early_plane_or_column_is_not_forgotten() {
    use large_engine::base::{Matrix, Q, Wide};
    for (first, good) in [(mldsa::Q - 1, true), (mldsa::Q, false)] {
        let bytes = [&first.to_le_bytes()[..3], &[1, 0, 0], &[2, 0, 0]].concat();
        assert_eq!(Planes::<Q>::decode(&bytes, 3, 1, 23).is_ok(), good);
    }
    for (first, good) in [(1, true), (2, false)] {
        let mut m = Matrix::new(3, 3);
        m.at.copy_from_slice(&[first, 0, 0, 0, 1, 0, 0, 0, 1]);
        assert_eq!(m.inverse::<Wide>().is_some(), good);
    }
}

#[test]
fn fresh_bytes_that_are_all_zero_are_refused() {
    let (keys, (plan, out)) = (keys::deal(&T, &[1; 64]), plan());
    let kems: Vec<_> = (0..5).map(|j| setup::kem_key(&[j + 1; 64])).collect();
    for (at, byte) in [(0, 0), (0, 1), (17, 1), (63, 128)] {
        let (mut long, mut short, why) = ([0; 64], [0; 32], (byte == 0).then_some(Order));
        (long[at], short[at / 2]) = (byte, byte);
        assert_eq!(Setup::new(&T, 1, &kems, &[2; 64], &long).err(), why);
        assert_eq!(groups::Setup::new(&keys[0], &long).err(), why);
        let (drawn, mut r) = (Salt::draw(&keys[0], &[1; 64], &long), request(&keys));
        assert_eq!(Run::start(&keys[0], plan.clone(), &r, salt(&keys[0]), zeros(3), &short).err(), why);
        r.salts[0] = drawn.bytes();
        assert_eq!(Run::start(&keys[0], plan.clone(), &r, drawn, zeros(3), &[3; 32]).err(), why);
    }
    for fault in 0..plan.rounds() {
        let r = request(&keys);
        let start = |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), zeros(3), &[3; 32]).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
        let mut relay = Relay::new(plan.clone(), &r).unwrap();
        for _ in 0..fault {
            let replies = relay.round(&sent).unwrap();
            sent =
                (0..T.n).map(|j| runs[j].step(&keys[j], &replies[j], &[4; 32]).unwrap().unwrap()).collect();
        }
        let replies = relay.round(&sent).unwrap();
        assert!(runs[1].step(&keys[1], &replies[1], &[4; 32]).is_ok());
        assert_eq!(runs[0].step(&keys[0], &replies[0], &[0; 32]), Err(Order));
        assert!(runs[0].step(&keys[0], &replies[0], &[4; 32]) == Err(Order) && runs[0].output(out).is_err());
    }
}

#[test]
fn relays_refuse_parts_for_set_ups_and_false_terms_for_lists() {
    let (whole, part) = (Terms::new(5, 1, 2), Terms::new(6, 1, 2).among(&[0, 1, 2, 3, 5], 2));
    for (t, why) in [(whole, Malformed), (part, Order)] {
        for round in 1..=3 {
            assert_eq!(setup::relay(&t, round, &vec![vec![1]; 5]).err(), Some(why));
            assert_eq!(groups::relay(&t, round, &vec![vec![1]; 5]).err(), Some(why));
        }
    }
    let sent = vec![vec![0; 8 + 32 * 4]; 5];
    let relay = |t: Terms| list::relay(&t, &[Part { ring: Ring::Bit, count: 1, degree: 1 }], &sent).err();
    assert_eq!((relay(whole), relay(part), relay(Terms::new(5, 2, 2))), (None, None, Some(Order)));
    assert_eq!(list::relay(&Terms::new(0, 0, 0), &[], &[vec![]]).err(), Some(Order));
}

#[test]
fn a_lift_is_read_under_a_weight_that_clears_its_loose_digits() {
    for (ring, m) in [
        (Ring::Small, 9),
        (Ring::Small, 16),
        (Ring::Small, 17),
        (Ring::Wide, 1),
        (Ring::Wide, 63),
        (Ring::Wide, 64),
    ] {
        let loose = ring.bits() - m;
        let taken = |weight: u64| {
            let mut p = Program::new(&T);
            let lift = p.lift(ring, m, None, 4);
            let products = vec![p.weighed(lift, weight)];
            p.keep(Form { products, ..Form::default() });
            (p.finish().is_ok(), lift.factors().is_some())
        };
        for weight in [0, 1 << loose, 3 << loose, (1u64 << loose).wrapping_neg()] {
            assert_eq!(taken(weight), (true, loose == 0));
        }
        for under in 0..loose {
            assert_eq!((taken(1 << under).0, taken(1 << loose | 1 << under).0), (false, false));
        }
    }
    for m in [0, 65, usize::MAX] {
        let mut p = Program::new(&T);
        let lift = p.lift(Ring::Wide, m, None, 4);
        p.weighed(lift, 0);
        assert!(p.finish().is_err());
    }
}

/// Numbers from another program reach neither rho or rho_1 of a lift nor a wire of the check. They reach both factors.
#[test]
fn a_foreign_number_reaches_no_inner_wire() {
    [9, 17].into_iter().for_each(foreign);
}

fn foreign(m: usize) {
    let (mut other, keys) = (Program::new(&T), keys::deal(&T, &[1; 64]));
    let all: Vec<_> = (0..40).map(|_| other.source(Ring::Small, Shape::Lanes, 4)).collect();
    let build = |more: &dyn Fn(&mut Program)| {
        let mut p = Program::new(&T);
        p.source(Ring::Small, Shape::Lanes, 4);
        p.lift(Ring::Small, m, None, 4);
        more(&mut p);
        p.finish()
    };
    let form = |a, b| Form { products: vec![(a, b)], ..Form::default() };
    for (i, w) in all[..5].iter().copied().enumerate() {
        let calls: [&dyn Fn(&mut Program); 7] = [
            &|p| _ = p.sum(&[(all[0], 1), (w, 1)], 0),
            &|p| _ = p.part(w, 0, 1),
            &|p| _ = p.join(&[all[0], w]),
            &|p| _ = p.pick(w, vec![(0, false)]),
            &|p| _ = p.keep(form(all[0], w)),
            &|p| _ = p.keep_values(form(w, all[0]), To::Plain),
            &|p| _ = p.keep_values(Form { linear: Some(w), ..Form::default() }, To::Rows),
        ];
        assert!(calls.iter().all(|call| build(call).is_ok() == (i != 1 && i != 2)), "{i}");
    }
    let inputs = vec![(vec![], vec![]); T.n];
    let runs = common::honest(&mut Meter::new(T.n), &keys, &build(&|_| ()).unwrap(), inputs, Seeds::Run(1));
    let read: Vec<_> = (0..all.len()).filter(|i| runs[0].output(all[*i]).is_ok()).collect();
    assert_eq!(read, [0, 3, 4, 5]);
}

/// Whoever knows the fresh bytes and all that was sent, but not all pair keys of a holder, cannot form its note.
#[test]
fn the_note_reads_the_keys() {
    let (keys, plan) = (keys::deal(&T, &[1; 64]), plan().0);
    let r = request(&keys);
    let start = |k: &Keys| Run::start(k, plan.clone(), &r, salt(k), zeros(3), &[3; 32]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
    let mut relay = Relay::new(plan.clone(), &r).unwrap();
    for _ in 0..2 {
        let replies = relay.round(&sent).unwrap();
        sent = (0..T.n).map(|j| runs[j].step(&keys[j], &replies[j], &[4; 32]).unwrap().unwrap()).collect();
    }
    let pairs = &keys[2].encode()[132..132 + 32 * T.n];
    let kept = hash::digest("large-engine/stored", &[&T.encode(), &[2], &keys[2].name(), pairs]);
    assert_eq!(sent[2], hash::short(&[4; 32], "large-engine/note", &[&relay.digest(), &[2], &kept]));
}

/// A fault in an early vector, lane or message is not forgotten.
#[test]
fn an_early_fault_of_the_caller_or_of_a_message_is_not_forgotten() {
    let (keys, mut p) = (keys::deal(&T, &[1; 64]), Program::new(&T));
    let [x, y] = [0, 1].map(|_| p.given(Ring::Q, Shape::Equal, 2));
    let _ = [0, 1].map(|_| p.chosen(Ring::Q, Shape::Equal, 2, 1));
    p.keep(Form { products: vec![(x, y)], ..Form::default() });
    let plan = p.finish().unwrap();
    for fault in 0..9 {
        let one = |i: usize| {
            let data = vec![if fault == 2 * i { mldsa::Q } else { 0 }, 0];
            Data::Q(if fault == 2 * i + 1 { Planes::new(1, 3) } else { Planes { planes: 1, count: 2, data } })
        };
        let inputs = (vec![one(0), one(1)], vec![one(2), one(3)]);
        let start = Run::start(&keys[0], plan.clone(), &request(&keys), salt(&keys[0]), inputs, &[3; 32]);
        assert_eq!(start.err(), (fault < 8).then_some(Order));
    }
    let stored = [&mldsa::Q.to_le_bytes()[..3], &[0; 3]].concat();
    assert!(Planes::<large_engine::base::Q>::decode(&stored, 1, 2, 23).is_err());
    let mut sent = vec![vec![0; 64]; 5];
    sent[0].pop();
    assert_eq!(
        (setup::relay(&T, 1, &sent).err(), groups::relay(&T, 1, &sent).err()),
        (Some(Malformed), Some(Malformed))
    );
}
