//! Writes the tables of the slot circuit into a folder, and, in the two builds with a ledger, prints
//! the weakest round of each class in bits.
include!("../tests/kit/name.rs");

fn main() {
    let folder = std::env::args().nth(1).expect("a folder");
    let names = ["slot-terms.dat", "slot-constants.dat"];
    for (name, table) in names.into_iter().zip(flat_prove::tables::slot_tables()) {
        std::fs::write(format!("{folder}/{name}"), table).unwrap()
    }
    #[cfg(not(any(feature = "gf128", feature = "gf192")))]
    for p in &flat_verify::pins::PINS {
        println!("byte {}: {:.2}", p.byte, flat_prove::ledger::weakest(p))
    }
    #[cfg(not(feature = "gf128"))]
    for p in &flat_verify::pins::REGISTERED {
        println!("byte {}: {:.2}", p.base.byte, flat_prove::ledger::registered_weakest(p))
    }
}
