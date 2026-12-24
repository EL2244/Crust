//! Sessions whose engine multiplies by carries. Rows 11, 12 and 14 to 16 of Table 1 in proofs/engine-carries.md are
//! tried with a change that is refused, beside a twin. Rows 10 and 13 are read off an honest run.
mod carried;

use carried::{CARRIES, DIGITS, OPENED, REPLY, ROUND, Seen, run};
use harness::seed::Seeds;
use harness::{Hop, Meter};
use moulin_core::field::{Fp, P};
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_mpc::carries::{form, read, write};
use moulin_mpc::engine::{Carried, Engine, PlainCarried, Step};
use moulin_mpc::layout::SLOTS;
use moulin_mpc::wire::{Field, len, write_long};

const SEEDS: Seeds = Seeds::Fixed("carries");

fn under<E: Engine + Send>(mut change: impl FnMut(Hop, &mut Vec<u8>) + 'static) -> Result<Vec<Seen>, String> {
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        change(hop, &mut message);
        Some(message)
    });
    run::<E>(&mut meter, 3, SEEDS)
}

/// A change of the message of party 1 in round 3.
fn sent<E: Engine + Send>(change: impl Fn(&mut Vec<u8>) + 'static) -> Option<String> {
    under::<E>(move |hop, m| {
        if hop.from_party && hop.step == ROUND && hop.party == 1 {
            change(m)
        }
    })
    .err()
}

/// A change of the reply to round 3, for one party or for all.
fn replied<E: Engine + Send>(to: Option<usize>, change: impl Fn(&mut Vec<u8>) + 'static) -> Option<String> {
    under::<E>(move |hop, m| {
        if !hop.from_party && hop.step == REPLY && to.is_none_or(|party| party == hop.party) {
            change(m)
        }
    })
    .err()
}

fn ended(place: usize, abort: &str) -> Option<String> {
    Some(format!("({place}, Aborted({abort}))"))
}

/// Moves one digit, by one mod 3, among the digits that start at a byte.
fn turn(message: &mut [u8], start: usize, count: usize, at: usize) {
    let (end, mut bytes) = (start + form(count, 3).len(), Vec::new());
    let mut digits = Vec::from_iter(read(&message[start..end], count, 3).into_iter().map(|d| d as u8));
    digits[at] = (digits[at] + 1) % 3;
    write(&mut bytes, &digits, 3);
    message[start..end].copy_from_slice(&bytes);
}

/// Sets one word of 18 bits.
fn set_word(message: &mut [u8], start: usize, count: usize, at: usize, value: u64) {
    let (form, mut bytes) = (form(count, 3), Vec::new());
    let mut words = form.read_words(&message[start..start + form.len()]);
    words[at] = value;
    form.write_words(&mut bytes, &words);
    message[start..start + form.len()].copy_from_slice(&bytes);
}

/// Sets value number at of the values mod P that start at a byte.
fn set_value(message: &mut [u8], start: usize, at: usize, to: impl Fn(u64) -> u64) {
    let (form, mut bytes) = (Vector::values(OPENED), Vec::new());
    let mut values = form.read_words(&message[start..start + form.len()]);
    values[at] = to(values[at]);
    form.write_words(&mut bytes, &values);
    message[start..start + form.len()].copy_from_slice(&bytes);
}

const SHARES: usize = (18 * DIGITS.div_ceil(11)).div_ceil(8);
const HANDED: usize = (18 * CARRIES.div_ceil(11)).div_ceil(8);

#[test]
fn honest_sessions_give_exact_products() {
    for n in [2, 3, 5] {
        let seen = run::<Carried>(&mut Meter::new(n), n, SEEDS).unwrap();
        assert!(seen.iter().all(|seen| seen.zero_at_opened), "the share of an opened slot is zero");
    }
    for n in [2, 3, 17, 67] {
        run::<PlainCarried>(&mut Meter::new(n), n, SEEDS).unwrap();
    }
}

/// Words above 64 bits on the lattice engine.
#[test]
#[ignore = "57 parties take five core-minutes"]
fn a_session_of_57_gives_exact_products() {
    run::<Carried>(&mut Meter::new(57), 57, SEEDS).unwrap();
}

#[test]
#[should_panic(expected = "at most 128 signers")]
fn round_three_refuses_129_signers() {
    PlainCarried::fields(Step::Multiply, &carried::layout(), 129);
}

/// Rows 10 and 13. A party of the plain engine with shares of zero sends its pad alone, and the pair that opens whole
/// has no carry in a reply.
#[test]
fn shares_go_under_the_pad_of_round_three_and_carries_to_one_party() {
    let log = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let kept = log.clone();
    let seen = under::<PlainCarried>(move |hop, m| kept.borrow_mut().push((hop, m.clone()))).unwrap();
    let find = |from_party, step, party| {
        let wanted =
            |(hop, _): &&(Hop, Vec<u8>)| (hop.from_party, hop.step, hop.party) == (from_party, step, party);
        log.borrow().iter().find(wanted).unwrap().1.clone()
    };
    for party in [1, 2] {
        assert!(find(true, ROUND, party)[SHARES..] == write_values(&seen[party].pad));
        assert!(seen[party].pad.iter().all(|&x| x != Fp::ZERO));
    }
    let common = Vector::values(OPENED).len();
    assert_eq!(
        [0, 1, 2].map(|party| find(false, REPLY, party).len() - common),
        [HANDED, 0, form(SLOTS, 3).len()]
    );
}

/// Row 11.
#[test]
fn the_coordinator_refuses_a_message_of_another_form() {
    let (refused, last) = (Some("Message".to_string()), DIGITS / 11);
    assert_eq!(DIGITS % 11, 9);
    assert_eq!(sent::<PlainCarried>(|m| set_word(m, 0, DIGITS, 7, 3u64.pow(11))), refused);
    assert_eq!(sent::<PlainCarried>(move |m| set_word(m, 0, DIGITS, last, 3u64.pow(9))), refused);
    assert_eq!(sent::<PlainCarried>(|m| set_value(m, SHARES, 4, |_| P)), refused);
    assert_eq!(sent::<PlainCarried>(|m| m.push(0)), refused);
    assert_eq!(sent::<PlainCarried>(|m| m.truncate(SHARES)), refused);
    // The twins lie in range, at the last pair, which no opening reads.
    assert_eq!(sent::<PlainCarried>(move |m| set_word(m, 0, DIGITS, last - 1, 3u64.pow(11) - 1)), None);
    assert_eq!(sent::<PlainCarried>(move |m| set_word(m, 0, DIGITS, last, 3u64.pow(9) - 1)), None);
}

/// Rows 11, 12 and 16. False digits move a carry, and the final check refuses each value that reads it.
#[test]
fn false_digits_and_shares_fail_the_final_check_where_they_are_read() {
    let turned = |p: usize| sent::<Carried>(move |m| (0..40).for_each(|i| turn(m, 0, DIGITS, SLOTS * p + i)));
    assert_eq!([turned(0), turned(1), turned(3)], [ended(0, "Openings"), ended(0, "Openings"), None]);
    assert_eq!(sent::<Carried>(|m| set_value(m, SHARES, 9, |x| (x + 1) % P)), ended(0, "Openings"));
    assert_eq!(replied::<Carried>(None, |m| set_value(m, 0, 9, |x| (x + 1) % P)), ended(0, "Openings"));
}

/// Row 14. Party 0 gets the carries of pairs 0 and 3 at the end of its reply.
#[test]
fn a_carry_is_tested_for_its_form_and_lies_outside_the_digest() {
    let (last, form) = (CARRIES / 11, ended(0, "Form"));
    assert_eq!(CARRIES % 11, 10);
    let word = |at: usize, value: u64| {
        replied::<PlainCarried>(Some(0), move |m| {
            let start = m.len() - HANDED;
            set_word(m, start, CARRIES, at, value)
        })
    };
    assert_eq!([word(3, 3u64.pow(11)), word(last, 3u64.pow(10))], [form.clone(), form.clone()]);
    assert_eq!([word(last - 1, 3u64.pow(11) - 1), word(last, 3u64.pow(10) - 1)], [None, None]);
    assert_eq!(replied::<PlainCarried>(Some(0), |m| m.truncate(m.len() - 1)), form);
    assert_eq!(replied::<PlainCarried>(Some(1), |m| m.push(0)), ended(1, "Form"));
    let carry = |at: usize| {
        replied::<Carried>(Some(0), move |m| {
            let start = m.len() - HANDED;
            turn(m, start, CARRIES, at)
        })
    };
    assert_eq!([carry(5), carry(SLOTS + 5)], [ended(0, "Openings"), None]);
}

/// Row 12. An opened value lies inside the digest, so two views of it end at the next echo.
#[test]
fn two_views_of_an_opened_value_end_the_session() {
    assert_eq!(replied::<PlainCarried>(Some(2), |m| set_value(m, 0, 200, |x| (x + 1) % P)), ended(0, "Echo"));
    assert_eq!(replied::<PlainCarried>(Some(2), |m| set_value(m, 0, 200, |x| x)), None);
}

/// Row 15.
#[test]
fn long_sums_of_projections_are_refused() {
    let start = Vector::values(OPENED).len();
    assert_eq!(replied::<Carried>(None, move |m| m[start..start + 64].fill(0)), ended(0, "Projection"));
    // The twin moves one sum by one. It passes the bound, and fails where the final check reads the sums.
    assert_eq!(replied::<Carried>(None, move |m| m[start] ^= 1), ended(0, "Link"));
}

/// The reply to round 2 has another length than the reply to round 3.
#[test]
fn an_earlier_reply_is_refused_by_its_form() {
    let mut earlier = vec![Vec::new(); 3];
    let again = under::<PlainCarried>(move |hop, m| match (hop.from_party, hop.step) {
        (false, ROUND) => earlier[hop.party] = m.clone(),
        (false, REPLY) => *m = earlier[hop.party].clone(),
        _ => {}
    });
    assert_eq!(again.err(), ended(0, "Form"));
}

/// The coordinator may take a false carry back out of the opening that reads it. The value is then true.
#[test]
fn a_false_carry_that_is_taken_back_passes() {
    let change = |back: bool| {
        let mut moved = Fp::ZERO;
        under::<Carried>(move |hop, m| {
            if !hop.from_party && hop.step == REPLY && hop.party == 0 {
                let start = m.len() - HANDED;
                let before = Carried::slots(3, &read(&m[start..], CARRIES, 3)[..SLOTS])[0];
                turn(m, start, CARRIES, 5);
                moved = Carried::slots(3, &read(&m[start..], CARRIES, 3)[..SLOTS])[0] - before;
            }
            if back && hop.from_party && hop.step == REPLY && hop.party == 0 {
                let mut values: Vec<Fp> = read_values(m);
                values[2] = values[2] + moved;
                *m = write_values(&values);
            }
        })
        .err()
    };
    assert_eq!([change(true), change(false)], [None, ended(0, "Openings")]);
}

/// A field's bytes with every value at its least or its greatest valid encoding.
fn extreme(field: &Field, largest: bool) -> Vec<u8> {
    let mut out = Vec::new();
    for (k, v) in field.entry.iter().enumerate() {
        let top = if v.modulus != 0 { v.modulus as u128 - 1 } else { (1u128 << v.bits) - 1 };
        if k == 0 && field.base > 0 {
            write(&mut out, &vec![2 * largest as u8; field.digits], 3);
        } else {
            write_long(*v, &mut out, &vec![if largest { top } else { 0 }; v.count]);
        }
    }
    out
}

/// The extreme encodings of each summed field that party 1 sends in rounds 1 to 3, whose messages end with the engine's
/// fields, and of the carries that party 0 gets. Each passes the tests of form, and a later check of party 0 refuses it.
/// The sender would miss its own entry in the listed field Ua, which the unit tests of Lattice try.
#[test]
#[ignore = "a minute"]
fn extreme_fields_abort_and_never_panic() {
    let later = |end: Option<String>| end.is_some_and(|end| end.starts_with("(0, ") && !end.contains("Form"));
    for largest in [false, true] {
        for (round, step) in [(1, Step::Upload), (2, Step::JointKey), (ROUND, Step::Multiply)] {
            let fields = Carried::fields(step, &carried::layout(), 3);
            for i in (0..fields.len()).filter(|&i| !fields[i].lists()) {
                let tail: usize = fields[i..].iter().map(|field| len(&field.entry)).sum();
                let bytes = extreme(&fields[i], largest);
                let end = under::<Carried>(move |hop, m| {
                    if hop.from_party && hop.step == round && hop.party == 1 {
                        let at = m.len() - tail;
                        m[at..at + bytes.len()].copy_from_slice(&bytes);
                    }
                });
                assert!(later(end.err()), "{step:?} field {i}, largest {largest}");
            }
        }
        let carries = replied::<Carried>(Some(0), move |m| {
            m.truncate(m.len() - HANDED);
            write(m, &vec![2 * largest as u8; CARRIES], 3);
        });
        assert_eq!(carries, ended(0, "Openings"));
    }
}
