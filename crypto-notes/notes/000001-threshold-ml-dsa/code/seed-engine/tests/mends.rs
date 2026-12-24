//! Faults of a caller that the engine refuses, each beside a twin that passes.
mod common;

use common::{KID, dealt, parties, terms};
use harness::seed::Seeds;
use mldsa::Q;
use seed_engine::Abort;
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Family, Form, Plan, Program, Ring, SUMS, Wire};
use seed_engine::relay::Relay;
use seed_engine::roots;
use seed_engine::run::Run;

/// A program with one product, after a change.
fn plan(change: &dyn Fn(&mut Program, Wire)) -> Result<(Plan, Wire), Abort> {
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let x = p.input(0, Ring::Bit, 64, 1);
    p.keep(Form::product(x, x, None), 7, 0);
    change(&mut p, x);
    Ok((p.finish()?, x))
}

/// Three runs, and the replies to Join.
fn joined(keys: &[Keys], plan: &Plan) -> (Vec<Run>, Vec<Vec<u8>>) {
    let (runs, replies, _) = relayed(keys, plan);
    (runs, replies)
}

/// The same, with the relay.
fn relayed(keys: &[Keys], plan: &Plan) -> (Vec<Run>, Vec<Vec<u8>>, Relay) {
    let salts: Vec<_> = (0..3).map(|j| Salt::draw(&keys[j], &KID, &[j as u8 + 1; 64])).collect();
    let (setup, listed) = (keys[0].name, salts.iter().map(Salt::bytes).collect());
    let request = Request { kid: KID, setup, preparers: 7, outsiders: 0, body: Vec::new(), salts: listed };
    let start = |(j, salt)| Run::start(&keys[j], salt, &request, b"", plan.clone()).unwrap();
    let (runs, sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    (runs, relay.round(&sent).unwrap(), relay)
}

/// All send, and take the replies.
fn round(keys: &[Keys], runs: &mut [Run], relay: &mut Relay) {
    let sent: Vec<_> = runs.iter_mut().zip(keys).map(|(run, k)| run.send(k).unwrap()).collect();
    let replies = relay.round(&sent).unwrap();
    (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
}

fn returns(call: impl FnOnce()) -> bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(call)).is_ok()
}

#[test]
fn a_run_takes_only_the_keys_on_which_it_started() {
    let (keys, other) = (dealt(&terms(3, 1), Seeds::Fixed("a")), dealt(&terms(3, 1), Seeds::Fixed("b")));
    let (plan, x) = plan(&|_, _| {}).unwrap();
    for (take, send) in [
        (&keys[1], &keys[0]),
        (&other[0], &keys[0]),
        (&keys[0], &other[0]),
        (&keys[0], &keys[1]),
        (&keys[0], &keys[0]),
    ] {
        let (mut runs, replies) = joined(&keys, &plan);
        let sent = runs[0].take(take, &replies[0]).and_then(|()| {
            runs[0].enter_bits(x, vec![0x0123_4567_89ab_cdef]);
            runs[0].send(send)
        });
        let own = std::ptr::eq(take, &keys[0]) && std::ptr::eq(send, &keys[0]);
        assert_eq!(sent.is_ok(), own);
        assert!(sent.is_err() || sent.unwrap()[..8] != 0x0123_4567_89ab_cdef_u64.to_le_bytes());
    }
}

#[test]
fn a_salt_hides_its_bytes_and_names_key_set_up_and_holder() {
    let (keys, other) = (dealt(&terms(3, 1), Seeds::Fixed("a")), dealt(&terms(3, 1), Seeds::Fixed("b")));
    let salt = |keys: &Keys, kid: u8, fresh: u8| Salt::draw(keys, &[kid; 64], &[fresh; 64]).bytes();
    let text = [&[9; 64][..], &[1; 64], &keys[0].name, &[0]];
    assert_eq!(salt(&keys[0], 1, 9), seed_engine::hash::digest("seed-engine/salt", &text));
    let all =
        [salt(&keys[0], 1, 9), salt(&keys[1], 1, 9), salt(&other[0], 1, 9), salt(&keys[0], 2, 9), [9; 64]];
    assert!((1..5).all(|i| all[i] != all[0]));
}

#[test]
fn a_call_out_of_turn_stops_the_run() {
    let (keys, plan) = (dealt(&terms(3, 1), Seeds::Fixed("a")), plan(&|_, _| {}).unwrap().0);
    for early in [true, false] {
        let (mut runs, replies) = joined(&keys, &plan);
        assert!(!early || runs[1].settle() == Err(Abort::Order));
        assert_eq!(runs[1].take(&keys[1], &replies[1]).is_ok(), !early);
    }
}

#[test]
fn programs_that_break_a_rule_are_refused() {
    type Case<'a> = &'a dyn Fn(&mut Program, Wire, bool);
    let cases: [Case; 8] = [
        &|p, _, bad| _ = p.input(32 * bad as usize, Ring::Bit, 1, 1),
        &|p, _, bad| _ = p.source(Family::Known(32 * bad as usize, 0), Ring::Bit, 1),
        &|p, x, bad| {
            if !bad {
                let side = p.source(Family::All, Ring::Residue, 64);
                p.tie(side);
            }
            let factors = p.factors(64, 0);
            p.numbers(0, &[(x, 1)], factors);
        },
        &|p, _, bad| _ = p.note(32 * bad as usize, 1, 1),
        &|p, _, bad| _ = p.input(0, if bad { Ring::K } else { Ring::Residue }, 1, 1),
        &|p, _, bad| _ = p.given(if bad { Ring::F } else { Ring::Bit }, 1, 0, 1),
        &|p, _, bad| {
            let (mask, other) = (p.loose(Ring::K, 1, 0, 7, 1).1, p.source(Family::All, Ring::K, 1));
            p.open(Form::linear(if bad { mask } else { other }), 7, 0);
        },
        &|p, x, bad| {
            let side = p.source(Family::All, Ring::Residue, 64);
            let tie = seed_engine::program::Factors::Direct(p.tie(side), 1);
            p.numbers(0, &[(x, 1)], tie);
            p.numbers(32 * bad as usize, &[], tie);
        },
    ];
    for case in cases {
        assert_eq!(plan(&|p, x| case(p, x, true)).err(), Some(Abort::Order));
        assert!(plan(&|p, x| case(p, x, false)).is_ok());
    }
    for n in [31, 32] {
        let mut p = Program::new(&terms(n, 1), parties(1, 3, 3));
        let x = p.source(Family::All, Ring::Bit, 8);
        p.open(Form::linear(x), 7, 0);
        assert_eq!(p.finish().is_ok(), n == 31);
    }
}

#[test]
fn the_weights_come_after_what_factors_read() {
    for ready in [0, 1, 2, 5] {
        let with = |p: &mut Program, x| {
            let side = p.source(Family::All, Ring::Residue, 64);
            p.tie(side);
            let (factors, early) = (p.factors(64, ready), p.factors(64, 0));
            p.numbers(0, &[(x, 1)], factors);
            p.numbers(0, &[(x, 2)], early);
        };
        assert_eq!(plan(&with).unwrap().0.weights_ready(), Some(ready.max(1) + 1));
    }
}

#[test]
fn a_layer_gets_no_pad_with_itself_or_under_a_label_of_the_engine() {
    let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
    let pair = |l, label| std::panic::catch_unwind(|| keys[0].pair(l, label, &[], &mut [0; 8])).is_ok();
    assert_eq!([pair(1, "layer/a"), pair(0, "layer/a"), pair(1, "seed-engine/pad")], [true, false, false]);
}

#[test]
fn the_first_coin_opens_after_round_one_and_a_wire_is_tested() {
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let (bits, side) = (p.given(Ring::Bit, 64, 0, 1), p.given(Ring::Residue, 64, 0, 0));
    let tie = seed_engine::program::Factors::Direct(p.tie(side), 1);
    p.numbers(0, &[(bits, 1)], tie);
    assert_eq!(p.finish().unwrap().weights_ready(), Some(2));
    for tested in [false, true] {
        let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
        let x = p.input(0, Ring::Bit, 64, 1);
        if tested {
            p.open(Form::linear(x), 7, 0);
        }
        assert_eq!(p.finish().is_ok(), tested);
    }
}

/// The weights of ties come after the last bit of a number, and the levels after the last wire of a claim.
#[test]
fn coins_come_after_all_that_they_test() {
    for late in [1, 3] {
        let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
        let (bits, side) = (p.input(0, Ring::Bit, 64, late), p.given(Ring::Residue, 64, 0, 0));
        let tie = seed_engine::program::Factors::Direct(p.tie(side), 1);
        p.numbers(0, &[(bits, 1)], tie);
        assert_eq!(p.finish().unwrap().weights_ready(), Some(late + 1));
        let rounds = plan(&|p, _| {
            let given = p.given(Ring::Bit, 64, late, 1);
            p.claim(Form::linear(given));
        });
        assert_eq!(rounds.unwrap().0.rounds(), plan(&|_, _| {}).unwrap().0.rounds() + late / 3);
    }
}

/// Each call returns between the reply to Join and the first message, and panics before and after.
#[test]
fn a_value_out_of_its_round_panics() {
    let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let (x, given, set) = (p.input(0, Ring::Bit, 40, 1), p.given(Ring::Bit, 40, 0, 1), p.of_set(2, 40, 0));
    let (residues, public, note) =
        (p.given(Ring::Residue, 2, 0, 0), p.given_public(40, 0), p.note(0, 2, 1).0);
    p.keep(Form::product(x, given, Some(set)), 7, 0);
    [given, set].into_iter().for_each(|w| p.output(w));
    let plan = p.finish().unwrap();
    let calls: [&dyn Fn(&mut Run); 7] = [
        &|run| run.give_bits(given, vec![!0; 2]),
        &|run| run.give_residues(residues, vec![1; 2]),
        &|run| run.give_public(public, vec![!0]),
        &|run| run.enter_bits(set, vec![!0]),
        &|run| run.enter_bits(x, vec![!0]),
        &|run| run.enter_bits(given, vec![!0]),
        &|run| run.hand_residues(note, vec![1; 2]),
    ];
    let (mut runs, replies, mut relay) = relayed(&keys, &plan);
    assert!(calls.iter().all(|call| !returns(|| call(&mut runs[0]))));
    (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
    // Party 1 lies in the set, and party 0 alone knows the input, the given bits and the note.
    for (j, count) in [(0, 7), (1, 3), (2, 4)] {
        calls[..count].iter().for_each(|call| call(&mut runs[j]));
    }
    let lanes = (1 << 40) - 1;
    assert!(runs[0].bits(given) == [lanes; 2] && runs[0].public_bits(public) == [lanes]);
    assert!(runs[0].known_bits(given) == [lanes]);
    round(&keys, &mut runs, &mut relay);
    assert!(calls.iter().all(|call| !returns(|| call(&mut runs[0]))));
    runs[0].send(&keys[0]).unwrap();
    assert!(calls.iter().all(|call| !returns(|| call(&mut runs[0]))));
}

/// A pad hides a residue under its modulus alone. Each call takes the largest residue and panics on the modulus.
#[test]
fn a_residue_out_of_range_panics() {
    use seed_engine::{fp, fq::F, large, prime};
    let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
    let one = |ring| {
        let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
        let (x, w) = (p.source(Family::All, Ring::Bit, 8), p.given(ring, 1, 0, 0));
        p.keep(Form::product(x, x, None), 7, 0);
        let (mut runs, replies) = joined(&keys, &p.finish().unwrap());
        runs[0].take(&keys[0], &replies[0]).unwrap();
        (runs.swap_remove(0), w)
    };
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let (given, f, input) =
        (p.given(Ring::Residue, 2, 0, 0), p.given(Ring::F, 2, 0, 0), p.input(0, Ring::Residue, 2, 1));
    let (sum, loose) = (p.sum(7, 2, 1).0, p.loose(Ring::F, 2, 0, 7, 1).0);
    p.open(Form::linear(given), 7, 0);
    let (mut runs, replies) = joined(&keys, &p.finish().unwrap());
    runs[0].take(&keys[0], &replies[0]).unwrap();
    let whole = |x| vec![F([0; 11]), F(core::array::from_fn(|i| if i == 10 { x } else { 0 }))];
    type Call<'a> = &'a dyn Fn(&mut Run, u32);
    let calls: [Call; 5] = [
        &|run, x| run.give_residues(given, vec![0, x]),
        &|run, x| run.enter_residues(input, vec![0, x]),
        &|run, x| run.hand_residues(sum, vec![0, x]),
        &|run, x| run.give_f(f, whole(x)),
        &|run, x| run.hand_f(loose, whole(x)),
    ];
    for call in calls {
        assert_eq!([Q - 1, Q, u32::MAX].map(|x| returns(|| call(&mut runs[0], x))), [true, false, false]);
    }
    let (mut run, w) = one(Ring::Short);
    assert_eq!([1020, 1021].map(|x| returns(|| run.give_residues(w, vec![x]))), [true, false]);
    let (mut run, w) = one(Ring::P26);
    assert_eq!([1020, 1021].map(|x| returns(|| run.give_p(w, vec![fp::P([x; 26])]))), [true, false]);
    let ((mut run, w), ends) = (one(Ring::P), [prime::P - 1, prime::P, u64::MAX]);
    assert_eq!(ends.map(|x| returns(|| run.give_primes(w, vec![x]))), [true, false, false]);
    let ((mut run, w), ends) = (one(Ring::Large), [large::P - 1, large::P, u64::MAX]);
    assert_eq!(ends.map(|x| returns(|| run.give_large(w, vec![x]))), [true, false, false]);
}

/// A buffer that was never filled names no batch.
#[test]
fn a_salt_on_zeros_serves_no_request() {
    let (keys, plan) = (dealt(&terms(3, 1), Seeds::Fixed("a")), plan(&|_, _| {}).unwrap().0);
    for (at, want) in [(0, None), (63, None), (64, Some(Abort::Order))] {
        let salt = Salt::draw(&keys[0], &KID, &core::array::from_fn(|i| (i == at) as u8));
        let (setup, salts) = (keys[0].name, vec![salt.bytes(); 3]);
        let request = Request { kid: KID, setup, preparers: 7, outsiders: 0, body: Vec::new(), salts };
        assert_eq!(request.admits(&keys[0], &salt).err(), want);
        assert_eq!(Run::start(&keys[0], salt, &request, b"", plan.clone()).err(), want);
    }
}

/// A wire that stands after the last round of any run would take a list of that length.
#[test]
fn a_run_refuses_a_wire_past_its_last_round() {
    for (ready, good) in [(255, true), (256, false), (1 << 40, false)] {
        let mut p = Program::run(&terms(3, 1), 7, true, true);
        let x = p.given(Ring::Bit, 8, ready, 0);
        p.not(x);
        assert_eq!(p.grow().is_ok(), good);
    }
}

/// Points modulo 2^n and P panic out of their round, at another length or on a drawn wire, also after a stop and after a pass.
#[test]
fn points_modulo_2_n_or_p_out_of_turn_panic() {
    for (ring, all) in [(Ring::Z(9), 6), (Ring::P, 3)] {
        let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
        let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
        let (x, drawn) = (p.given(ring, 3, 0, 0), p.source(Family::All, ring, 3));
        p.open(Form::linear(x), 7, 0);
        let plan = p.finish().unwrap();
        let give = |run: &mut Run, w, len: usize| {
            let points = [5, 5, 5, 0, 0, 0, 0][..len].to_vec();
            returns(|| if ring == Ring::P { run.give_primes(w, points) } else { run.give_wide(w, points) })
        };
        let (mut runs, replies, mut relay) = relayed(&keys, &plan);
        assert!(!give(&mut runs[0], x, all));
        (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
        assert!(!give(&mut runs[0], x, all - 1) && !give(&mut runs[0], x, all + 1));
        assert!(!give(&mut runs[0], drawn, all) && runs.iter_mut().all(|run| give(run, x, all)));
        round(&keys, &mut runs, &mut relay);
        assert!(!give(&mut runs[0], x, all));
        let sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(run, k)| run.send(k).unwrap()).collect();
        assert!(!give(&mut runs[0], x, all));
        assert!(runs[0].finish(&relay.round(&sent).unwrap()[0]).is_ok() && !give(&mut runs[0], x, all));
        let (mut runs, replies) = joined(&keys, &plan);
        runs[0].take(&keys[0], &replies[0]).unwrap();
        runs[0].stop();
        assert!(!give(&mut runs[0], x, all) && runs[0].wide(x).is_empty());
    }
}

#[test]
fn given_bits_need_the_values_of_those_who_know_them() {
    let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let given = p.given(Ring::Bit, 64, 0, 1);
    p.keep(Form::product(given, given, None), 7, 0);
    let plan = p.finish().unwrap();
    for entered in [false, true] {
        let (mut runs, replies) = joined(&keys, &plan);
        runs[0].take(&keys[0], &replies[0]).unwrap();
        runs[0].give_bits(given, vec![0; 2]);
        if entered {
            runs[0].enter_bits(given, vec![0]);
        }
        assert_eq!(runs[0].send(&keys[0]).err(), (!entered).then_some(Abort::Order));
    }
}

#[test]
fn factors_come_in_their_round_and_under_q() {
    let keys = dealt(&terms(3, 1), Seeds::Fixed("a"));
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    let (x, side) = (p.input(0, Ring::Bit, 64, 1), p.source(Family::All, Ring::Residue, 64));
    p.tie(side);
    let slot = p.factors(64, 0);
    p.numbers(0, &[(x, 1)], slot);
    let plan = p.finish().unwrap();
    let (mut runs, replies, mut relay) = relayed(&keys, &plan);
    (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
    runs[0].enter_bits(x, vec![5]);
    let give = |run: &mut Run, sums, len, a| returns(|| run.give_factors(slot, vec![vec![a; len]; sums]));
    round(&keys, &mut runs, &mut relay);
    assert!(!give(&mut runs[0], SUMS, 64, Q - 1));
    round(&keys, &mut runs, &mut relay);
    for (sums, len, a) in [(SUMS, 64, Q), (SUMS, 63, 1), (SUMS, 65, 1), (SUMS + 1, 64, 1)] {
        assert!(!give(&mut runs[0], sums, len, a));
    }
    assert!(runs.iter_mut().all(|run| give(run, SUMS, 64, Q - 1)));
    runs[1].send(&keys[1]).unwrap();
    assert!(!give(&mut runs[1], SUMS, 64, Q - 1));
}

#[test]
fn a_relay_that_refused_has_not_ended() {
    let (keys, (plan, x)) = (dealt(&terms(3, 1), Seeds::Fixed("a")), plan(&|_, _| {}).unwrap());
    for short in [true, false] {
        let (mut runs, replies, mut relay) = relayed(&keys, &plan);
        (0..3).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
        runs[0].enter_bits(x, vec![5]);
        (0..plan.rounds()).for_each(|_| round(&keys, &mut runs, &mut relay));
        let mut sent: Vec<_> = runs.iter_mut().zip(&keys).map(|(run, k)| run.send(k).unwrap()).collect();
        sent[1].truncate(if short { 1 } else { usize::MAX });
        assert!(!relay.ended());
        assert_eq!((relay.round(&sent).is_ok(), relay.ended()), (!short, !short));
    }
}

#[test]
fn roots_take_lists_of_one_length() {
    let bits = |points: &[u32], squares: &[u32]| returns(|| _ = roots::bits(points, squares, 1));
    let trits = |a: &[u32], b: &[u32], c: &[u32]| returns(|| _ = roots::trits(a, b, c, 1));
    assert!(bits(&[1, 1], &[1, 1]) && !bits(&[1], &[1, 1]));
    assert!(
        trits(&[1, 1], &[1, 1], &[1, 1]) && !trits(&[1], &[1, 1], &[1, 1]) && !trits(&[1, 1], &[1], &[1, 1])
    );
}
