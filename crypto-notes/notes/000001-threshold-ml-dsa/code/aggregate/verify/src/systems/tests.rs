//! Loading refuses a changed pin, max_words apart, and the steps before a proof refuse what they guard.
use super::*;
use crate::api::{Message, Need, Refusal};
use crate::layout::{Stack, check_layout};
use crate::outer::steps::{Claimed, check_outer};
use crate::pins::{ANY_KEYS, LEVEL3_PINS, TREE_MIDDLE, TREE_OUTER};
use crate::statement::parse_statement;
use crate::systems::others;
use crate::systems::others::Form;
use crate::systems::pinned::decode_with_list;
use crate::systems::system::parsed;
use crate::table::accumulator::Accumulator;
use crate::table::own::Own;
use crate::table::tests::spoilt;
use crate::{Check, Error, Layout};
use alloc::sync::Arc;
use alloc::vec;

#[test]
fn a_changed_pin_does_not_load() {
    let changes: [fn(&mut SystemPin); 7] = [
        |p| p.pin.key[3] ^= 1,
        |p| p.pin.value[0] ^= 1,
        |p| p.pin.label ^= 1 << 40,
        |p| p.class += 2,
        |p| p.pin.nv += 1,
        |p| p.pin.files += 1,
        |p| p.pin.files += 2,
    ];
    assert!(decode(&TWO_LAYER[0]).is_some());
    for (i, change) in changes.into_iter().enumerate() {
        let mut p = TWO_LAYER[0];
        change(&mut p);
        assert!(decode(&p).is_none(), "change {i}")
    }
}

/// The last row of files holds a forged list that passes each other test at loading.
#[test]
fn a_list_without_its_digest_does_not_load() {
    let mut p = *TWO_LAYER.iter().find(|p| p.class == 28).unwrap();
    assert!(decode(&p).is_some());
    p.pin.files = crate::pins::files::ROWS - 1;
    assert!(decode(&p).is_none())
}

#[test]
fn the_tree_needs_its_middle_system() {
    let h = Header::from_parts(Version::Tree, &[0; 7], &[0; 7], &[1; 3]).unwrap();
    let mut systems = others::load_for(Version::Tree, &h);
    assert!(systems.serves(&h));
    systems.drop_middle();
    assert!(!systems.serves(&h))
}

#[test]
fn layouts_fit_their_stack() {
    let stack = Stack { mu_max: 20, m_max: 19, lty: 4 };
    let words = [20, 8, 3, 5, 2, 14, 8, 0];
    let verdict = |at: usize, x: u64| {
        let mut w = words;
        w[at] = x;
        check_layout(&Layout::from_words(&w)?, stack)
    };
    assert_eq!(verdict(0, 20), Ok(()));
    for (at, x) in
        [(0, 21), (0, 31), (0, 64), (1, 15), (2, 6), (3, 63), (5, 15), (6, 5), (6, 21), (7, 1 << 20)]
    {
        assert_eq!(verdict(at, x), Err(Error::Check(Check::Layout)), "word {at}")
    }
}

#[test]
fn statements_have_their_form() {
    let mut good = vec![0u64; 32 + 4 * 3 + 5];
    good[0] = 1;
    assert!(parsed::<4>(&good, 2, 5, 8).is_ok());
    assert_eq!(parsed::<4>(&good, 2, 6, 8).err(), Some(Error::Check(Check::StatementLength)));
    let changed = |at: usize| {
        let mut stmt = good.clone();
        stmt[at] ^= 2;
        parse_statement::<4>(&stmt, 7, Some(2), 8).err()
    };
    assert_eq!(changed(0), Some(Error::Check(Check::Statement)));
    assert_eq!(changed(23), Some(Error::Check(Check::AccumulatorPadding)));
    assert_eq!(changed(22), None)
}

/// The twin passes the guards and stops at the proof, which has no word.
#[test]
fn the_level_and_the_table_are_guarded() {
    let (sys, _) = decode(&TWO_LAYER[0]).unwrap();
    let verdict = |level: u64, ty: u32| {
        let claimed = Claimed { class: 16, id: &[0; 8], ty, stmt: &[1, level] };
        check_outer(&sys.params[0], sys.stack, &claimed, &[], sys.own.as_ref().unwrap())
    };
    assert_eq!(verdict(65535, 0), Err(Error::Length));
    assert_eq!(verdict(65534, 0), Err(Error::Check(Check::Level)));
    assert_eq!(verdict(65537, 0), Err(Error::Check(Check::Level)));
    assert_eq!(verdict(65535, 16), Err(Error::Encoding));
    assert!(two_layer::above(&sys.params, 8) && !two_layer::above(&sys.params, 19))
}

#[test]
fn the_keccak_layers_fit_their_layout() {
    let of = |w: [u64; 8]| crate::outer::keccak_layers::Sizes::of(&Layout::from_words(&w).unwrap()).err();
    assert_eq!(of([20, 8, 3, 5, 2, 14, 8, 0]), None);
    assert_eq!(of([20, 3, 3, 5, 2, 14, 8, 0]), Some(Error::Check(Check::Layout)));
    assert_eq!(of([20, 8, 3, 63, 2, 14, 8, 0]), Some(Error::Check(Check::Layout)))
}

#[test]
fn a_system_fits_its_class() {
    let file = |kind, name| aggregate_vectors::file("two-layer", kind, name);
    let id = crate::api::Id::trusted(&file("id", "256")).unwrap();
    let (h, m) = (
        Header::open(Version::Module, &file("header", "256"), &id).unwrap(),
        Message::new(b"cases", &[0x5e; 32]),
    );
    let (mut s, need) = (load(Version::Module, &[16]), Need::MoreThan(0, 1));
    let verdict = |s: &Systems| {
        crate::api::two_layer::verify(s, &h, m.as_ref().unwrap(), &file("aggregate", "16"), need)
    };
    assert!(verdict(&s).is_ok());
    let (mut p, sys) = (TWO_LAYER[0], &mut s.there[0].as_mut().unwrap().0);
    assert!(two_layer::test(&p, sys).is_some());
    p.pin.ln = 19;
    assert!(two_layer::test(&p, sys).is_none(), "the message table would meet the statement");
    sys.params[0].payload += 1;
    assert_eq!(verdict(&s).err(), Some(Refusal::Unsupported))
}

/// Fields out of range could keep a system's key and change its table.
#[test]
fn a_table_keeps_its_fields_in_range() {
    let good = crate::table::decode::decode::<4>(TWO_LAYER[0].pin.terms()).unwrap();
    let (last, five) = (good.terms.len() - 1, good.templates.iter().position(|t| t.rb == 5).unwrap());
    let dims = good.types[good.terms[last].ty as usize];
    let verdict = |change: &dyn Fn(&mut Terms<4>)| {
        let mut t = good.clone();
        change(&mut t);
        t.check_form().is_ok()
    };
    let entry = |sel: u8, r: u8| {
        verdict(&|t| {
            let e = t.templates[five].entries.last_mut().unwrap();
            (e.0, e.1, e.2) = (sel, r, 63)
        })
    };
    assert!(entry(3, 31) && !entry(4, 31) && !entry(3, 32));
    let run = |r0: u64, c0: u64| {
        verdict(&|t| t.terms[last].run = crate::table::terms::Run { r0, sr: 0, c0, sc: 0, len: 1 })
    };
    let (rows, columns) = (1 << (dims.m - dims.rb), 1 << (dims.mu - 6));
    assert!(run(rows - 1, columns - 1) && !run(rows, columns - 1) && !run(rows - 1, columns));
    assert!(!run(rows - 1 + (1 << 34), columns - 2))
}

type Load = fn(&SystemPin, Option<&System<ED>>) -> Option<Decoded<ED>>;
/// One pin of each form, and how it loads beside a system with the same files.
const FORMS: [(&SystemPin, Load); 5] = [
    (&TWO_LAYER[0], decoded),
    (&RING[0], decoded),
    (&TREE_OUTER[0], |p, with| others::decoded(Form::Listed(Version::Tree), p, with)),
    (&LEVEL3_PINS[0], |p, with| others::decoded(Form::Listed(Version::Level3), p, with)),
    (&ANY_KEYS[0], |p, with| others::decoded(Form::AnyKeys, p, with)),
];

#[test]
fn the_key_binds_each_word_of_the_prefix() {
    let p = &TWO_LAYER[0];
    let (pre, list) = (crate::words(p.pin.prefix()).unwrap(), decode(p).unwrap().0.terms);
    let loads = |pre: &[u64]| listed(&p.pin, pre, label_with_class(p), Some(list.clone())).is_some();
    assert!(loads(&pre));
    for at in 0..pre.len() {
        let mut changed = pre.clone();
        changed[at] ^= 1;
        assert!(!loads(&changed), "word {at}")
    }
}

#[test]
fn a_changed_pin_of_any_form_does_not_load() {
    for (p, load) in FORMS {
        let (mut key, mut value) = (*p, *p);
        key.pin.key[6] ^= 1;
        value.pin.value[3] ^= 1;
        assert!(load(p, None).is_some() && load(&key, None).is_none() && load(&value, None).is_none())
    }
    let middle =
        |a: &Pin| decode_with_list::<ED>(a, label_of(a), None, |_, list| Ok(System::table_alone(list)));
    let mut a = TREE_MIDDLE[0];
    assert!(middle(&a).is_some());
    a.value[0] ^= 1;
    assert!(middle(&a).is_none())
}

/// A system may take its list and its evaluators from another. Each is tested again.
#[test]
fn a_spoilt_part_does_not_load() {
    for (i, (p, load)) in FORMS.into_iter().enumerate() {
        let good = || load(p, None).unwrap().0;
        let bad = spoilt(&good().terms, |_| true);
        let ln = if i == 4 { crate::forms::any_keys::columns_class(p.pin.ln()) } else { p.pin.ln() };
        let part = |s: &System<ED>| match i {
            3 => Accumulator::new(&bad, s.stack),
            _ => Accumulator::at(&bad, s.stack, accumulator::columns(ln)),
        };
        let spoil = |own: bool, acc: bool, list: bool| {
            let mut s = good();
            let had = (s.own.is_some() || !own || list) && (s.accumulator.is_some() || !acc || list);
            if own && s.own.is_some() {
                s.own = Some(Arc::new(Own::new(&bad).unwrap()))
            }
            if acc && s.accumulator.is_some() {
                s.accumulator = Some(Arc::new(part(&s).unwrap()))
            }
            if list {
                s.terms = bad.clone()
            }
            had.then(|| load(p, Some(&s)).is_some())
        };
        assert_eq!(spoil(false, false, false), Some(true), "form {i}");
        assert_eq!(spoil(true, false, false), (i != 3).then_some(false), "form {i}");
        assert_eq!(spoil(false, true, false), (i != 2).then_some(false), "form {i}");
        assert_eq!(spoil(true, true, true), Some(false), "form {i}")
    }
}

/// The test of messages fails on fewer slots than spare ones, that of keys on a size with no known value.
#[test]
fn the_tables_of_messages_and_keys_are_tested() {
    let (mut p, mut q) = (TWO_LAYER[0], ANY_KEYS[0]);
    let (sys, any) = (decode(&p).unwrap().0, FORMS[4].1(&q, None).unwrap().0);
    (p.pin.ln, q.pin.ln) = (5, 7);
    assert!(two_layer::above(&sys.params, 5) && two_layer::test(&p, &sys).is_none());
    assert!(crate::forms::any_keys::test(&q, &any).is_none())
}
