//! Premises of the tie to Lean, played against the crate.
use aggregate_verify::prover::{SystemPin, pins_module};

/// The file of this system byte and kind in the folder tables.
fn file(class: u8, kind: &str) -> Vec<u8> {
    std::fs::read(format!("{}/tables/7d-c{class}.{kind}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

/// `aggregate_verify.Ext.files`: on each of the twelve pins, prefix, terms and pieces return the files of its system, and they
/// depend on the field files alone. The two systems whose bytes differ in bit 1 share the list and the pieces of the lower.
#[test]
fn law_ext_files() {
    let pins = pins_module();
    assert_eq!(
        pins.iter().map(|p| p.class).collect::<Vec<_>>(),
        [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54]
    );
    for p in pins {
        let due = [file(p.class, "kinds"), file(p.class & !2, "trc"), file(p.class & !2, "pieces")];
        for q in pins {
            let mut other: SystemPin = *q;
            other.pin.files = p.pin.files;
            assert!(
                [other.pin.prefix(), other.pin.terms(), other.pin.pieces()] == due.each_ref().map(|f| &f[..])
            );
        }
    }
}

/// `aggregate_verify.Ext.files`: on each of the 59 rows of the table of files, the three calls return files of the folder tables, of
/// their kinds, and give the same whichever of the twelve pins names the row.
#[test]
fn law_ext_files_rows() {
    let all = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tables"))
        .unwrap()
        .map(|entry| entry.unwrap().path());
    let all: Vec<_> =
        all.map(|path| (path.extension().unwrap().to_owned(), std::fs::read(path).unwrap())).collect();
    for row in 0..59 {
        let named: Vec<_> =
            pins_module().iter().map(|q| q.pin).map(|mut pin| (pin.files = row, pin).1).collect();
        let given: Vec<_> = named.iter().map(|pin| [pin.prefix(), pin.terms(), pin.pieces()]).collect();
        assert!(given.iter().all(|files| *files == given[0]), "{row}");
        for (file, kind) in given[0].iter().zip(["kinds", "trc", "pieces"]) {
            assert!(all.iter().any(|held| held.0 == kind && held.1 == *file), "{row} {kind}");
        }
    }
}
