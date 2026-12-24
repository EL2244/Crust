//! Term lists: the plain form is read within bounds, and each list gives the keys of its two systems (tools, section 6).
mod common;
use aggregate_reference::constants::system;
use aggregate_reference::tables::{load, parse, pieces, system_key};
use common::term_list;

#[test]
fn the_list_of_systems_16_and_18() {
    let file = term_list(16);
    assert_eq!(load(&file).unwrap().serves(), [16, 18]);
    // The last byte is the value index of the last term; another index parses, and gives no key.
    let mut changed = file.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(parse(&changed).is_some() && load(&changed).is_none());
    // The key holds the file's MU and MR.
    let (sys, mut terms) = (system(16).unwrap(), parse(&file).unwrap());
    let pieces = pieces(&terms);
    assert_eq!(system_key(&sys, &terms, &pieces), sys.key);
    (terms.big_mu, terms.big_mr) = (21, 18);
    assert_ne!(system_key(&sys, &terms, &pieces), sys.key);
}

/// A file with one template of one entry at the given place, and one term (tab, template, R0, sr, C0, sc, len) on
/// tables of 9 column bits.
fn small_file(mu: u8, mr: u8, row_bits: u8, rb: u8, place: &[u8], term: &[u8]) -> Vec<u8> {
    let mut b = [b"TRW1", &[mu, mr, 4][..]].concat();
    for _ in 0..16 {
        b.extend([9, row_bits, 6]);
    }
    [&b, &[0, 1, rb, 1][..], place, &[0, 1], term, &[0]].concat()
}

#[test]
fn hostile_files_are_not_read() {
    let one = [8, 0, 0, 0, 0, 0, 1];
    let sized = |mu, mr, row_bits, rb| parse(&small_file(mu, mr, row_bits, rb, &[0], &one)).is_some();
    assert!(sized(20, 19, 6, 6) && sized(22, 21, 21, 5) && sized(9, 6, 6, 5), "the twins");
    assert!(!sized(23, 21, 6, 6) && !sized(22, 22, 6, 6), "MU, MR");
    assert!(!sized(8, 19, 6, 6) && !sized(20, 19, 20, 6) && !sized(20, 19, 5, 5), "a table's bits");
    assert!(!sized(20, 19, 6, 4) && !sized(20, 19, 6, 7), "rb");
    // The place is 2^12 sel + 2^6 r + c, in LEB128.
    let placed = |rb, place: &[u8]| parse(&small_file(20, 19, 8, rb, place, &one)).is_some();
    assert!(placed(5, &[0x80, 0x60]) && !placed(5, &[0x80, 0x80, 1]), "sel = 3, 4");
    assert!(placed(5, &[0xc0, 0x0f]) && !placed(5, &[0x80, 0x10]) && placed(6, &[0x80, 0x10]), "r = 31, 32");
    // With 8 row bits, rb = 6 and 9 column bits, a table has 4 block rows and 8 block columns.
    let with = |term: &[u8]| parse(&small_file(20, 19, 8, 6, &[0], term)).is_some();
    assert!(with(&[8, 0, 3, 0, 7, 0, 1]) && !with(&[8, 0, 4, 0, 7, 0, 1]) && !with(&[8, 0, 3, 0, 8, 0, 1]));
    assert!(with(&[8, 0, 1, 1, 0, 0, 3]) && !with(&[8, 0, 1, 1, 0, 0, 4]), "the last row");
    assert!(with(&[8, 0, 0, 0, 1, 2, 4]) && !with(&[8, 0, 0, 0, 2, 2, 4]), "the last column");
    assert!(!with(&[8, 0, 0x80, 0x80, 0x80, 0x80, 0x40, 0, 0, 0, 1]), "R0 = 2^34");
    assert!(!with(&[8, 0, 0, 0, 0, 0, 0]), "no repeat");
    assert!(with(&[8, 0, 0, 0, 0, 0, 0x80, 0x80, 0x80, 2]), "2^22 repeats");
    assert!(!with(&[8, 0, 0, 0, 0, 0, 0x81, 0x80, 0x80, 2]), "one more");
    assert!(!with(&[8, 0, 0, 0, 0, 0, 0x81, 0]), "an integer that is not minimal");
    assert!(with(&[15, 0, 0, 0, 0, 0, 1]) && !with(&[16, 0, 0, 0, 0, 0, 1]), "the table");
    assert!(!with(&[8, 1, 0, 0, 0, 0, 1]), "a template that is not listed");
    // The file ends with the entry's value index, the count of terms, the term and its value index.
    let file = small_file(20, 19, 6, 6, &[0], &one);
    for from_end in [10, 1] {
        let mut changed = file.clone();
        changed[file.len() - from_end] = 1;
        assert!(parse(&changed).is_none(), "a value that is not listed");
    }
    assert!(
        parse(&[&file[..], &[0]].concat()).is_none() && parse(&file[..file.len() - 1]).is_none(),
        "the end"
    );
    assert!(load(&file).is_none(), "a list of no system");
    // A second template, which no term names, with 2^23 - 1 or 2^23 entries.
    let padded = |count: [u8; 4], n: usize| {
        let (head, terms) = file.split_at(file.len() - 9);
        let mut b = [head, &[6], &count, &vec![0; 2 * n], terms].concat();
        b[head.len() - 5] = 2;
        parse(&b).is_some()
    };
    assert!(padded([0xff, 0xff, 0xff, 3], (1 << 23) - 1) && !padded([0x80, 0x80, 0x80, 4], 1 << 23));
}

#[test]
fn the_six_lists() {
    for b in [16, 20, 24, 28, 48, 52] {
        assert_eq!(load(&term_list(b)).unwrap().serves(), [b, b + 2]);
    }
}
