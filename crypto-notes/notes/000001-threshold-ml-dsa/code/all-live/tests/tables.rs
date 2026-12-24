//! A host can test the table and the numbers of a loaded signer by public calls, against the specification.
use all_live::{Pieces, Row, Signer};
use harness::seed::fixed;
use mldsa::Xof;

const TEXT: &str = include_str!("../../../specs/all-live.md");

/// The lines of the table under a head: the three bytes that name the row in a record, and the other cells.
fn listed(head: &str) -> Vec<([u8; 3], Vec<&'static str>)> {
    let lines = TEXT.lines().skip_while(|l| !l.contains(head)).skip(2);
    let read = |line: &'static str| {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        let (t, n) = cells[2].split_once(" of ").unwrap();
        let kind = if cells[1] == "narrow" { 1 } else { 2 };
        ([kind, t.parse().unwrap(), n.parse().unwrap()], cells[3..].to_vec())
    };
    lines.take_while(|l| l.starts_with('|')).map(read).collect()
}

/// The record and the first party of a deal on a row.
fn loaded([kind, t, n]: [u8; 3]) -> (Vec<u8>, Signer) {
    let kind = if kind == 1 { Pieces::Narrow } else { Pieces::Stock };
    let seeds: Vec<[u8; 64]> = (0..n).map(|i| fixed("party", i.into())).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(all_live::enrol).collect();
    let row = Row::find(kind, t.into(), n.into()).unwrap();
    let (record, parcels) = all_live::deal(&row, &keys, &fixed("dealer", 0)).unwrap();
    let signer = Signer::load(&seeds[0], 1, &record, &parcels[0]).unwrap();
    (record, signer)
}

fn digest(table: &[u64]) -> String {
    let bytes: Vec<u8> = table.iter().flat_map(|e| e.to_le_bytes()).collect();
    let out = Xof::labelled(b"all-live/test").with(&bytes).digest32();
    out.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn the_table_of_a_loaded_signer_has_the_digest_listed_for_its_record() {
    let digests = listed("| Digest of tab |");
    assert_eq!(digests.len(), 9);
    for (name, _) in &digests {
        let (record, signer) = loaded(*name);
        let table = signer.group().row().table();
        for (other, cells) in &digests {
            let same = digest(table) == cells[0].trim_matches('`');
            assert_eq!(same, record[..3] == other[..], "{name:?} against {other:?}");
        }
        for at in [0, table.len() / 2, table.len() - 1] {
            let mut changed = table.to_vec();
            changed[at] ^= 1;
            assert_ne!(digest(&changed), digest(table), "{name:?}, entry {at}");
        }
    }
}

#[test]
fn the_numbers_of_a_loaded_signer_are_those_listed_for_its_record() {
    let rows = listed("| bnd | bits | hid |");
    assert_eq!(rows.len(), 9);
    for (name, cells) in rows {
        let (record, signer) = loaded(name);
        let cell = |at: usize| cells[at].replace(',', "").parse::<u64>().unwrap();
        let row = signer.group().row();
        assert_eq!(record[..3], name);
        assert_eq!(row.numbers(), [cell(0), cell(1), cell(5), cell(2), cell(3)], "{name:?}");
        assert_eq!(row.attempts() as u64, cell(4), "{name:?}");
    }
}
