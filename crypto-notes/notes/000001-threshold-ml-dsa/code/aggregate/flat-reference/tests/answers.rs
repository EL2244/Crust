//! Known answers of flat 11 and tools 11, and the parts that these and the published objects leave untested.
mod common;
use aggregate_flat_reference::binary::{E, E2, E3, E4, K, cantor_basis, emb, lam};
use aggregate_flat_reference::boolean::{message_row, message_words};
use aggregate_flat_reference::class::*;
use aggregate_flat_reference::hash::{OUTER, Trees, identifier, matrix_stream, statement_key};
use aggregate_flat_reference::keys::{hold, matrix, name};
use aggregate_flat_reference::mldsa::{matrix_entry, sample_in_ball};
use aggregate_flat_reference::{binary, bytes_of};
use harness::{hex, unhex};
use sha2::{Digest, Sha512};

fn begins(words: &[u64]) -> String {
    hex(&bytes_of(&words[..1]))
}

#[test]
fn digests_of_a_list() {
    let key = |x: u64| (0..1944).map(|i| i as u8).chain(x.to_le_bytes()).collect::<Vec<u8>>();
    let held = hold(&[&key(0), &key(1)]).unwrap();
    let name = name(&[held.keys[0].tr, held.keys[1].tr]);
    assert_eq!([begins(&held.kd), begins(&name)], ["bcfe4e1b6666c2f0", "972ba7219aea8b5c"]);
    assert_eq!(begins(&identifier(&[&[2], &name[..], &[0; 4]].concat())), "7acc3796b6c64200");
}

#[test]
fn a_matrix() {
    let address = unhex("119c7cbe3b3b489f");
    let [a, b] = matrix(&address).unwrap();
    assert_eq!(begins(&matrix_stream(&address, 1)), "27f6bfc4cfd1cce9");
    assert_eq!((a[0], b[0]), (1_991_870_772_775, 319_143_277_627));
}

#[test]
fn the_tables() {
    let [t, kc] = common::tables().lists();
    assert_eq!((t.len(), kc.len()), (363_715, 33_690));
    let files = common::diagrams().map(|file| hex(&Sha512::digest(file)[..8]));
    assert_eq!(files, ["6d928f60972e967a", "9eb42bcd78197bfe"]);
    // Inputs 0 to 7 of unit 2 read the words of mu bit by bit, and T reads none of the words 7,040 to 7,167.
    let moved = t.iter().filter(|&&x| x >> 6 & 1 == 1 && (64..72).contains(&(x >> 7 & 0x1fff)));
    let plain = |&x: &u64| x & 63 == x >> 20 & 63 && x >> 26 == 8176 - 64 + (x >> 7 & 0x1fff);
    assert_eq!((moved.clone().count(), moved.clone().all(plain)), (512, true));
    assert!(t.iter().all(|x| !(7040..7168).contains(&(x >> 26))));
}

#[test]
fn the_outer_hash() {
    let words: Vec<u64> = (1..=18).collect();
    let st = statement_key(&OUTER, 24, &words);
    assert_eq!(begins(&st), "c16f6d98fc70122c");
    assert_eq!(
        begins(&statement_key(&OUTER, 24, &[1, 2, 3, 4, 5, 6, 7, 8, 0, 65535, 7, 8])),
        "c4f5825f19ac40d6"
    );
    assert_eq!(begins(&Trees::new(OUTER.tree, &st, 4).row(1, 5, &words)), "cdccc3c5100fe0b2");
}

/// MM of the messages (A, A, B, A) at 2^8 slots. In that scheme the 64 spare slots come first and repeat A.
#[test]
fn rows_of_messages() {
    let point = |from: u64, n: u64| -> Vec<E4> {
        (0..n).map(|i| E::from_words(&[0, 1, 2, 3].map(|l| 4 * i + from + l))).collect()
    };
    let (a, b) = (unhex("0002616278"), [vec![0], (0..70).collect()].concat());
    let (slots, zc) = (binary::eq_table(&point(2, 8)), point(82, 20));
    let row = |j: usize| slots[j] * message_row(&zc, &message_words(if j == 66 { &b } else { &a }));
    assert_eq!((0..68).map(row).sum::<E4>().0[0], K(0x938fe11268377fae));
    let last = |length: usize| message_words(&vec![0; length]);
    assert_eq!((last(71)[8], last(71)[25], last(71)[26]), (0x9f << 56, 0, 0));
    assert_eq!((last(72)[8], last(72)[9], last(72)[25], last(72)[26]), (0, 0x1f, 0x80 << 56, u64::MAX));
    assert_eq!(last(207)[25], 0x9f << 56);
}

#[test]
fn binary_fields() {
    let cb = cantor_basis();
    assert_eq!([cb[0], cb[1], cb[8]], [K(1), K(0x19c9369f278adc02), K(0x4087b8cbb37a32ec)]);
    // The product in K against shifts and sums, on words with many ones, where carries are largest.
    let times_x = |a: u64| (a << 1) ^ if a >> 63 == 1 { 0x1b } else { 0 };
    let words = [u64::MAX, u64::MAX - 1, u64::MAX >> 1, 0x8421_0842_1084_2108, cb[63].0, 1, 0];
    for (a, b) in words.iter().flat_map(|&a| words.map(|b| (a, b))) {
        let product = (0..64).rev().fold(0, |sum, i| times_x(sum) ^ if b >> i & 1 == 1 { a } else { 0 });
        assert_eq!(K(a) * K(b), K(product));
    }
    // Each generator meets its polynomial, and each extension is a field of its size.
    let (u, y3, y4, x) = (E2::generator(), E3::generator(), E4::generator(), K(2));
    assert_eq!(u * u + u.scale(x), E::ONE);
    assert_eq!(y3.pow(3) + y3, E::ONE);
    assert_eq!(y4.pow(4) + y4.pow(3) + y4.scale(K(3)), E::ONE);
    let (a, b, c) = (E2::from_words(&words[3..]), E3::from_words(&words[2..]), E4::from_words(&words));
    assert!(a * a.inverse() == E::ONE && b * b.inverse() == E::ONE && c * c.inverse() == E::ONE);
    assert!(b.sqrt() * b.sqrt() == b && c.sqrt() * c.sqrt() == c && c.square() == c * c);
    // emb is a map of fields, and lam is linear over E2.
    assert!(emb(a * u) == emb(a) * emb(u) && lam(u, emb(a) * c) == a * lam(u, c) && lam(u, emb(a)) == a);
}

#[test]
fn limits_of_loops() {
    let least = |passes: &dyn Fn(usize) -> bool| (8..2000).find(|&most| passes(most)).unwrap();
    let draws = least(&|most| matrix_entry(&[0; 32], 1, 2, most).is_some());
    assert_eq!(draws, 256);
    assert_eq!(matrix_entry(&[0; 32], 1, 2, draws), matrix_entry(&[0; 32], 1, 2, 1024));
    let bytes = least(&|most| sample_in_ball(&[0; 48], most).is_some());
    assert_eq!(bytes, 62);
    assert_eq!(sample_in_ball(&[0; 48], bytes), sample_in_ball(&[0; 48], 1032));
}

/// The system bytes of flat 1 at the edges of the classes.
#[test]
fn classes() {
    let held =
        |form, counts: &[usize]| counts.iter().map(|&s| Class::held(form, s).system).collect::<Vec<_>>();
    let edges = [1, 54, 55, 246, 247, 1014, 1015, 1024];
    let whole = |digest, small| Form::Whole1 { digest, small };
    assert_eq!(held(whole(true, false), &edges), [198, 198, 200, 200, 202, 202, 218, 218]);
    assert_eq!(held(whole(true, true), &edges), [199, 199, 201, 201, 203, 203, 219, 219]);
    assert_eq!(held(Form::Whole3, &edges), [134, 134, 136, 136, 138, 138, 170, 170]);
    assert_eq!(held(Form::Half3, &edges), [150, 150, 152, 152, 154, 154, 186, 186]);
    let edges = [1, 64, 65, 256, 257, 1024];
    assert_eq!(held(whole(false, false), &edges), [230, 230, 232, 232, 234, 234]);
    assert_eq!(held(whole(false, true), &edges), [231, 231, 233, 233, 235, 235]);
    let n = [1, 64, 65, 256, 257, 1024, 1025, 4096, 4097, 16_384].map(registered_n);
    assert_eq!(n, [6, 6, 8, 8, 10, 10, 12, 12, 14, 14]);
    let registered = |(nk, s)| [Category::One, Category::Three].map(|c| Class::registered(c, nk, s).system);
    let counts =
        [(64, 54), (64, 55), (65, 1), (4096, 4086), (4096, 4087), (16_384, 16_367), (16_384, 16_368)];
    let bytes = [[140, 214], [172, 246], [142, 216], [146, 220], [178, 252], [148, 222], [180, 254]];
    assert_eq!(counts.map(registered), bytes);
}

/// The numbers in a text, in their order.
fn numbers(text: &str) -> Vec<usize> {
    text.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect()
}
/// The cells of the rows of a specification that begin so.
fn rows(file: &str, begins: &str) -> Vec<Vec<String>> {
    let text = std::fs::read_to_string(common::path(&format!("../../specs/{file}.md"))).unwrap();
    let cells = |line: &str| line.split('|').map(|c| c.trim().to_string()).collect();
    text.lines().filter(|l| l.starts_with(begins)).map(cells).collect()
}
fn flat<const N: usize>(levels: impl Iterator<Item = [usize; N]>) -> Vec<usize> {
    levels.flatten().collect()
}

/// The parameter sets are those that the text prints. An accepted object does not show a nonce that is too short.
#[test]
fn parameter_sets() {
    for n in [6, 8, 10] {
        let row = rows("moraine-flat", &format!("| {n} | ")).pop().unwrap();
        for small in [false, true] {
            let ours = flat(outer_levels(n, small).iter().map(|l| [l.0, l.1, l.2, l.3]));
            assert_eq!(ours, numbers(&row[4 + usize::from(small)]))
        }
        for half in [false, true] {
            let row = &rows("moraine-flat", &format!("| {}, {n} |", if half { "half" } else { "whole" }))[0];
            let (shape, (levels, pow)) = category3_set(half, n);
            let ours = [&shape[..], &flat(levels.iter().map(|l| [l.0, l.1, l.2])), pow].concat();
            assert_eq!(ours, numbers(&row[2..].join(" ")))
        }
    }
    let ([g2, g6, less3], [none, _, less1]) = (grinding(Category::Three), grinding(Category::One));
    assert_eq!(
        numbers(&rows("moraine-flat", "Category 3 grinds")[0][0]),
        [3, 2, g2, 6, g6, 2, none, 1, 2, g2, 3]
    );
    assert_eq!(numbers(&rows("moraine-flat-registered", "    GRIND(top")[0][0])[..4], [less1, 1, less3, 3]);
    let sets = [[true, false], [true, true], [false, false], [false, true]];
    let nb =
        |from: usize| [6, 8, 10].map(|n| [from, from + 1].map(|i| nonce_bits(n, sets[i][0], sets[i][1])));
    let line = rows("moraine-flat", "`NB` (fast, small)")[0][0].replace(", ", " ").replace(',', "");
    assert_eq!([nb(0), nb(2)].as_flattened().as_flattened(), &numbers(&line)[3..]);
    for n in [6, 8, 10, 12, 14] {
        let printed = rows("moraine-flat-registered", &format!("| {n} | "));
        for (category, row) in [Category::One, Category::Three].into_iter().zip(&printed[printed.len() - 2..])
        {
            let s = registered_set(category, n);
            let levels = flat(s.levels.0.iter().map(|l| [l.0, l.1, l.2]));
            let ours =
                [&[s.r, n + 6 - s.r, s.top, s.tq, s.gr], &s.c1[..], &s.c2, &levels, s.levels.1].concat();
            assert_eq!(ours, numbers(&row[2..].join(" ")))
        }
    }
}
