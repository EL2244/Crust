//! The tables of vectors/tables.txt, read back from the form in which the sampler holds them, and the draws of
//! vectors/ties.txt.
use crate::Shape;
use crate::width::Width;

fn digest(bytes: &[u8]) -> String {
    harness::hex(&mldsa::Xof::sha3_256().with(bytes).digest32()[..16])
}
/// The bits from..to of entry c of a table.
fn bits(w: &Width, c: usize, from: usize, to: usize) -> u128 {
    (from..to).map(|b| u128::from(w.pattern[b][c / 4] >> (c % 4) & 1) << (b - from)).sum()
}
fn printed(num: u64, den: u64) -> String {
    let w = Width::new(num, den);
    let thresholds: Vec<u8> = (0..256).flat_map(|c| bits(&w, c, 0, 96).to_le_bytes()).collect();
    let aliases: Vec<u8> = (0..256).map(|c| bits(&w, c, 96, 104) as u8).collect();
    format!("{:?} {} {}", &w.ladder[..w.levels], digest(&thresholds), digest(&aliases))
}
/// Makes lane p of a string tie with its threshold.
fn tie(w: &Width, lanes: usize, p: usize, string: &mut [u8]) {
    let cell =
        (0..8).map(|r| usize::from(string[(p + lanes * r) / 8] >> ((p + lanes * r) % 8) & 1) << r).sum();
    for r in 0..36 {
        let at = lanes * (9 + r) + p;
        string[at / 8] =
            string[at / 8] & !(1 << (at % 8)) | (bits(w, cell, 60 + r, 61 + r) as u8) << (at % 8);
    }
}
fn tied(l: usize, k: usize, ties: usize, shape: &Shape) -> String {
    let (mut blocks, lanes) = (vec![[0; 136]; shape.blocks()], 4 * (l + k));
    mldsa::Xof::shake256().with(&[13]).finish().squeeze(blocks.as_flattened_mut());
    for (i, string) in blocks.as_flattened_mut().chunks_mut(136 * (lanes / 8)).enumerate() {
        for p in (i..i + ties).map(|p| p % lanes) {
            tie(if p < 4 * l { &shape.one } else { &shape.two }, lanes, p, string);
        }
    }
    let mut x = vec![[0; 256]; l + k];
    let (one, two) = x.split_at_mut(l);
    if !shape.sample(&blocks, one, two) {
        return "fail".into();
    }
    digest(&x.as_flattened().iter().flat_map(|v: &i32| v.to_le_bytes()).collect::<Vec<u8>>())
}

#[test]
fn the_tables_meet_their_vectors() {
    let lines = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/tables.txt"));
    assert_eq!(lines.len(), 10);
    for (name, value) in lines {
        let (num, den) = name.split_once('/').unwrap();
        let (num, den) = (num.parse().unwrap(), den.parse().unwrap());
        assert_eq!(printed(num, den), value, "{name}");
        assert_ne!(printed(num + 1, den), value, "{name}");
    }
}

#[test]
fn draws_with_ties_meet_their_vectors() {
    let lines = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/ties.txt"));
    assert_eq!(lines.len(), 8);
    for (name, value) in lines {
        let x: Vec<u64> = name.split(' ').map(|x| x.parse().unwrap()).collect();
        let (l, k) = (x[0] as usize, x[1] as usize);
        assert_eq!(tied(l, k, x[2] as usize, &Shape::new((x[3], x[4]), (x[5], x[6]), l, k)), value, "{name}");
    }
}

#[test]
fn the_alias_table_is_that_of_the_sampler() {
    for (num, den) in [(1, 4), (552, 256), (496, 1), (225_500_000, 1)] {
        let (table, w) = (crate::alias_table(num, den), Width::new(num, den));
        assert!((0..256).all(|c| table[c] == bits(&w, c, 0, 104)));
        assert_ne!(table, crate::alias_table(num + 1, den));
    }
}
