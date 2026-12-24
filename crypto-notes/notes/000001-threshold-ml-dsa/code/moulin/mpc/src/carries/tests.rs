use num_bigint::BigUint;

use super::*;
use crate::wire::fits;

const BASES: [usize; 9] = [2, 3, 7, 16, 17, 56, 57, 127, 128];

fn digits(count: usize, base: usize) -> Vec<u8> {
    Vec::from_iter((0..count).map(|i| if i % 5 == 0 { base - 1 } else { (i * i + 3 * i) % base } as u8))
}

fn written(digits: &[u8], base: usize) -> Vec<u8> {
    let mut out = Vec::new();
    write(&mut out, digits, base);
    out
}

#[test]
fn a_word_has_the_stated_bits() {
    let bits = [2, 3, 7, 17, 25, 67, 128].map(|base| form(1, base).bits);
    assert_eq!(bits, [11, 18, 31, 45, 52, 67, 77]);
    assert_eq!([0, 1, 11, 12].map(|count| form(count, 17).count), [0, 1, 1, 2]);
}

/// The bytes are one number, with word i at bit i times the width, and digit k of a word at the base to the k.
#[test]
fn digits_come_back_and_lie_where_the_text_puts_them() {
    for (base, count) in BASES.into_iter().flat_map(|b| [0, 1, 10, 11, 12, 23, SLOTS].map(|c| (b, c))) {
        let (digits, bits) = (digits(count, base), form(count, base).bits as usize);
        let bytes = written(&digits, base);
        assert!(fits(&[form(count, base)], &bytes) && holds(&bytes, count, base));
        assert_eq!(read(&bytes, count, base), Vec::from_iter(digits.iter().map(|&d| d as u64)));
        if count < 100 {
            let at = |i: usize| BigUint::from(base).pow(i as u32 % 11) << (bits * (i / 11));
            let whole: BigUint = digits.iter().enumerate().map(|(i, &d)| at(i) * d).sum();
            assert_eq!(BigUint::from_bytes_le(&bytes), whole);
        }
    }
}

/// Bytes whose word number at holds this value, among zeros.
fn with_word(count: usize, base: usize, at: usize, value: u128) -> Vec<u8> {
    let (form, mut out) = (form(count, base), Vec::new());
    let mut words = vec![0; form.count];
    words[at] = value;
    write_long(form, &mut out, &words);
    out
}

#[test]
fn a_word_past_its_digits_is_refused() {
    for base in BASES {
        let whole = (base as u128).pow(11);
        for at in [0, 1] {
            assert!(holds(&with_word(25, base, at, whole - 1), 25, base));
            assert!(base.is_power_of_two() || !holds(&with_word(25, base, at, whole), 25, base));
        }
        // The last word has three digits in use, and with 22 digits all eleven.
        let short = (base as u128).pow(3);
        assert!(holds(&with_word(25, base, 2, short - 1), 25, base));
        assert!(!holds(&with_word(25, base, 2, short), 25, base));
        assert!(holds(&with_word(22, base, 1, whole - 1), 22, base));
    }
}

#[test]
#[should_panic(expected = "a digit lies below its base")]
fn a_digit_at_its_base_is_not_written() {
    written(&[0, 17], 17);
}

#[test]
fn carries_go_for_pairs_with_a_hidden_slot_to_the_place_of_their_number() {
    let opened = [(1, 0..9), (1, 9..SLOTS), (2, 0..SLOTS - 1), (4, 0..SLOTS)];
    let layout = Layout::new(4, &[[0, 1], [1, 1], [2, 2], [0, 2], [3, 3], [0, 3]], &opened, 3, 0);
    assert_eq!([0, 1, 2].map(|place| held(&layout, place, 3)), [vec![0, 3], vec![], vec![2, 5]]);
    let field = field(&layout, 3);
    assert_eq!((field.base, field.digits, field.opened), (3, 6 * SLOTS, 3 * SLOTS - 1));
    assert_eq!(field.held, [2 * SLOTS, 0, 2 * SLOTS]);
    assert_eq!(field.entry, [form(6 * SLOTS, 3), Vector::values(3 * SLOTS - 1)]);
}

#[test]
fn each_field_of_digits_is_tested() {
    let fields = vec![field(&Layout::new(1, &[[0, 0]], &[], 3, 0), 3); 2];
    let parties = Parties { kind: crate::task::Kind::KeyGen, signers: vec![1, 2, 3], new: 0 };
    let both = |first: u128| [with_word(SLOTS, 3, 0, first), with_word(SLOTS, 3, 0, 0)].concat();
    for (first, due) in [(3u128.pow(11) - 1, true), (3u128.pow(11), false)] {
        assert_eq!(sent_hold(&fields, &parties, 0, &both(first)), due);
        assert_eq!(handed_hold(&fields, &parties, 0, &both(first)), due);
    }
}
