//! Tests of the slot circuit's tables T and Kc and of closed forms of the Boolean half.
include!("kit/name.rs");
mod parts;

use flat_verify::boolean;
use flat_verify::boolean::table;
use flat_verify::e::E;
use flat_verify::e::eq_table;
use parts::*;
use sha2::Digest;

const TERMS: &[u8] = include_bytes!("../tables/slot-terms.dat");
const CONSTANTS: &[u8] = include_bytes!("../tables/slot-constants.dat");

fn sha256(message: &[u8]) -> String {
    sha2::Sha256::digest(message).iter().map(|b| format!("{b:02x}")).collect()
}
/// Decodes a diagram into the indices of its ones, splitting from the root down one level at a time.
fn ones(diagram: &[u8]) -> Vec<u64> {
    let words: Vec<usize> = diagram.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b) as usize).collect();
    let (levels, rest) = words[1..].split_at(2 * words[0]);
    let (levels, root, children) = (levels.as_chunks::<2>().0, rest[0], rest[1..].as_chunks::<2>().0);
    let level_of: Vec<usize> = levels.iter().enumerate().flat_map(|(l, x)| vec![l; x[1]]).collect();
    let mut found = vec![(root, 0u64)];
    for (l, [coordinate, _]) in levels.iter().enumerate().rev() {
        let split = |(value, x): (usize, u64)| {
            let [low, high] =
                if value >= 2 && level_of[value - 2] == l { children[value - 2] } else { [value; 2] };
            [(low, x), (high, x | 1 << coordinate)]
        };
        found = found.into_iter().flat_map(split).filter(|f| f.0 != 0).collect()
    }
    found.into_iter().map(|f| f.1).collect()
}
/// Lists the sorted indices of the ones of T, then of Kc, each after its count, as little-endian words.
fn listing(terms: &[u8], constants: &[u8]) -> Vec<u8> {
    let index = |x: u64| x & 0xf_ffff | (x >> 33) << 20 | (x >> 20 & 0x1fff) << 26;
    let list = |mut v: Vec<u64>| {
        v.sort_unstable();
        [vec![v.len() as u64], v].concat()
    };
    let words = [list(ones(terms).into_iter().map(index).collect()), list(ones(constants))].concat();
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}
/// The listing has its known SHA-256 digest, and a swap of either diagram's last two words changes it.
#[test]
fn the_tables_have_their_digest() {
    let digest = "1c27669c87f3d6fbeac17696167feaf535400dc636db42966f593a1209a8ab52";
    assert!(include_str!("../../../../specs/moraine-flat.md").contains(digest) && flat_verify::tables_hold());
    assert_eq!(sha256(&listing(TERMS, CONSTANTS)), digest);
    let swapped = |diagram: &[u8]| {
        let (head, last) = diagram.split_at(diagram.len() - 8);
        [head, &last[4..], &last[..4]].concat()
    };
    assert_ne!(sha256(&listing(&swapped(TERMS), CONSTANTS)), digest);
    assert_ne!(sha256(&listing(TERMS, &swapped(CONSTANTS))), digest)
}
/// The value of `table::at` is (1 + lambda) T~ plus lambda times Kc~ at column 0, each summed over its ones.
#[test]
fn the_table_value_is_the_sum_over_its_ones() {
    let mut r = Random(1);
    let point: Vec<E> = (0..40).map(|_| r.e()).collect();
    let (row, column, lambda) = (&point[..20], &point[20..39], point[39]);
    let (rows, columns) = (eq_table(row), eq_table(column));
    let terms: E =
        ones(TERMS).iter().map(|x| rows[*x as usize & 0xf_ffff] * columns[*x as usize >> 20]).sum();
    let constants: E = ones(CONSTANTS).iter().map(|x| rows[*x as usize]).sum();
    assert_eq!(table::at(row, column, lambda), lambda.plus_one() * terms + lambda * columns[0] * constants)
}
#[test]
fn closed_forms_of_the_boolean_half_meet_their_sums() {
    let mut r = Random(2);
    let p: Vec<E> = (0..6).map(|_| r.e()).collect();
    let table = eq_table(&p);
    assert!((0..=64).all(|s| boolean::in_use(&p, s) == table[..s].iter().copied().sum()));
    assert_eq!(boolean::word_weight(&p), (0..64).map(|b| table[b].mul_k(1 << b)).sum())
}
/// Section 11: T and Kc are tables 8 and 9 of each term list of the two-layer form, with 512 entries moved.
#[cfg(feature = "gf128")]
#[test]
fn the_tables_are_those_of_the_two_layer_form() {
    use std::collections::BTreeSet;
    let [terms, constants] = [TERMS, CONSTANTS].map(|d| ones(d).into_iter().collect::<BTreeSet<u64>>());
    assert_eq!((terms.len(), constants.len()), (363_715, 33_690));
    let flip = |set: &mut BTreeSet<u64>, x| {
        if !set.insert(x) {
            set.remove(&x);
        }
    };
    for system in aggregate_verify::prover::pins_module() {
        let mut bytes = aggregate_verify::prover::plain_terms(&system.pin).unwrap().into_iter().skip(4);
        let mut number = || {
            let (mut value, mut shift) = (0, 0);
            for byte in bytes.by_ref() {
                (value, shift) = (value | u64::from(byte & 127) << shift, shift + 7);
                if byte < 128 {
                    break;
                }
            }
            value
        };
        (0..3 + 48).for_each(|_| _ = number());
        let values = number();
        (0..4 * values).for_each(|_| _ = number());
        let mut templates = vec![];
        for _ in 0..number() {
            let (row_bits, count) = (number(), number());
            templates.push((row_bits, (0..count).map(|_| (number(), number())).collect::<Vec<_>>()))
        }
        let mut found = [BTreeSet::new(), BTreeSet::new()];
        for _ in 0..number() {
            let [table, template, r0, a, c0, b, count, value] = std::array::from_fn(|_| number());
            if table != 8 && table != 9 {
                continue;
            }
            let (row_bits, entries) = &templates[template as usize];
            for (i, (e, v)) in (0..count).flat_map(|i| entries.iter().map(move |e| (i, e))) {
                let (r, y) = (((r0 + a * i) << row_bits) + (e >> 6 & 63), 64 * (c0 + b * i) + (e & 63));
                let row = r & 15 | e >> 12 << 4 | (r >> 4 & 1) << 6 | (r >> 5) << 7;
                assert!((value, *v) == (0, 0) && (table == 8 || y == 0));
                flip(&mut found[table as usize - 8], row | (y >> 6) << 20 | (y & 63) << 33)
            }
        }
        // The whole forms read mu from words 8,176 on, where the two-layer form reads words from 6,496 on.
        for (l, bit, word) in (0..8).flat_map(|l| (0..64).flat_map(move |b| [(l, b, 8176), (l, b, 6496)])) {
            flip(&mut found[0], bit | 1 << 6 | (64 + l) << 7 | (word + l) << 20 | bit << 33)
        }
        assert!(found == [terms.clone(), constants.clone()])
    }
}
/// Section 11: the digest of a list, its name and identifier, and a matrix.
#[test]
fn known_answers() {
    use flat_verify::{matrix::Matrix, oracle};
    let key = |x: u64| -> [u8; 1952] {
        std::array::from_fn(|i| if i < 1944 { i as u8 } else { x.to_le_bytes()[i - 1944] })
    };
    let begins = |words: &[u64]| harness::hex(&words[0].to_le_bytes());
    let list = [key(0), key(1)];
    let trs = list.map(|k| shake256(&k, 64)).concat();
    let trs: Vec<u64> = trs.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    let name = oracle::list_name(&trs);
    assert_eq!(begins(&name), "972ba7219aea8b5c");
    #[cfg(not(feature = "gf192"))]
    {
        assert_eq!(begins(&oracle::key_digest(&name, &list)), "bcfe4e1b6666c2f0");
        let hold =
            |list: &[[u8; 1952]]| *flat_verify::Held::hold(list, &flat_verify::Serial).unwrap().digest();
        assert_eq!(hold(&list), oracle::key_digest(&name, &list));
        assert_ne!(hold(&list), oracle::key_digest(&[0; 8], &list));
        assert_ne!(hold(&list), hold(&[key(0), key(2)]));
    }
    #[cfg(not(feature = "gf128"))]
    assert_eq!(begins(&oracle::flat_id(&[&[2][..], &name, &[0; 4]].concat())), "7acc3796b6c64200");
    let address = 0x119c_7cbe_3b3b_489fu64.swap_bytes();
    assert_eq!(begins(&oracle::pair_stream(address)), "27f6bfc4cfd1cce9");
    let matrix = Matrix::of(address).unwrap();
    assert_eq!((matrix.a[0], matrix.b[0]), (1_991_870_772_775, 319_143_277_627));
}
