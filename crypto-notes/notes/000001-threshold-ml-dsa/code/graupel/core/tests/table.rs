//! The whole table of the dealer, kind by kind. WRITE_VECTORS=1 writes vectors/table.txt anew.
use graupel::dealer::deal;
use graupel::table::{SEED, ZERO_ROWS, table_hash};
use graupel::wire::length;
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use harness::seed::fixed;
use harness::vectors::Vectors;

const HEAD: &str = "The table of one deal, written by tests/table.rs. README.md gives the form.";

#[test]
fn known_answers_of_a_whole_table() {
    let table = deal(2, 3, &fixed("dealer", 92)).table;
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/table.txt"), HEAD);
    let mut rows = vec![small_row(RowKind::SigningKey, 0)];
    rows.extend((0..ZERO_ROWS).map(|k| small_row(RowKind::Zero, k)));
    rows.extend(lock_rows().into_iter().chain(main_rows()));
    let (seed, mut rest) = table.split_at(SEED);
    v.bytes("seed of the table", seed);
    for kind in rows.chunk_by(|a, b| a.kind == b.kind) {
        let bytes = |row: &Row| row.primes.iter().map(|&p| length(row.count, p)).sum::<usize>();
        let (these, later) = rest.split_at(kind.iter().map(bytes).sum());
        v.digest(&format!("all rows {}", kind[0].kind.label()), these);
        rest = later;
    }
    assert!(rest.is_empty());
    v.bytes("hash of the table", &table_hash(&table));
    v.finish();
}
