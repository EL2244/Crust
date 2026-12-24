//! The tables of the flat forms are tables 8 and 9 of the two-layer term lists, whose meaning the test circuit
//! checks (moraine-flat.md, section 11).
mod common;
use aggregate_reference::tables::{matrix_words, parse};

/// The points at which a decision diagram of the flat verifier is one.
fn ones(diagram: &[u8]) -> Vec<u64> {
    let words: Vec<usize> = diagram.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b) as usize).collect();
    let (levels, rest) = words[1..].split_at(2 * words[0]);
    let (levels, root, children) = (levels.as_chunks::<2>().0, rest[0], rest[1..].as_chunks::<2>().0);
    let level_of: Vec<usize> = levels.iter().enumerate().flat_map(|(l, x)| vec![l; x[1]]).collect();
    let mut found = vec![(root, 0u64)];
    for (l, [coordinate, _]) in levels.iter().enumerate().rev() {
        let split = |(node, x): (usize, u64)| {
            let inner = node >= 2 && level_of[node - 2] == l;
            let [low, high] = if inner { children[node - 2] } else { [node; 2] };
            [(low, x), (high, x | 1 << coordinate)]
        };
        found = found.into_iter().flat_map(split).filter(|f| f.0 != 0).collect()
    }
    found.into_iter().map(|f| f.1).collect()
}
#[test]
fn the_flat_tables_are_tables_8_and_9() {
    let terms = parse(&common::term_list(16)).unwrap();
    let files: [&[u8]; 2] = [
        include_bytes!("../../flat-verify/tables/slot-terms.dat"),
        include_bytes!("../../flat-verify/tables/slot-constants.dat"),
    ];
    for (table, file, count) in [(8, files[0], 363_715), (9, files[1], 33_690)] {
        let listed = |w: u64| {
            let (sel, row, column) = (w & 3, w >> 2 & ((1 << 30) - 1), w >> 35);
            (row & 15 | sel << 4, row >> 4 & 1, row >> 5, column)
        };
        // The whole form reads mu where the inner proof reads tr.
        let flat = |x: u64| {
            let (bit, class, at, word) = (x & 63, x >> 6 & 1, x >> 7 & 0x1fff, x >> 20 & 0x1fff);
            let moved = table == 8 && class == 1 && (64..72).contains(&at);
            (bit, class, at, 64 * if moved { word - 8176 + 6496 } else { word } + (x >> 33))
        };
        let mut a: Vec<_> = matrix_words(&terms, table).into_iter().map(listed).collect();
        let mut b: Vec<_> = ones(file).into_iter().map(flat).collect();
        a.sort();
        b.sort();
        assert!(a.len() == count && a == b, "table {table}")
    }
}
