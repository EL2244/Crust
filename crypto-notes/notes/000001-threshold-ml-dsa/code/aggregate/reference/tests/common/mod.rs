//! What the tests, the demo and the bench share: the files of aggregate-vectors, and the term lists in the plain form.
#![allow(dead_code)]
use aggregate_reference::Refusal;
use aggregate_reference::inner::Tables;
use aggregate_reference::register::{Header, identifier, open};
use aggregate_verify::prover::{pins_module, plain_terms};

/// The folder of the vectors.
pub const FORM: &str = "two-layer";

/// The file KIND-NAME.dat of the vectors.
pub fn file(kind: &str, name: &str) -> Vec<u8> {
    aggregate_vectors::file(FORM, kind, name)
}

/// The plain term list of a system. The other verifier expands it, and tables::load ties it to the printed key.
pub fn term_list(system: u8) -> Vec<u8> {
    plain_terms(&pins_module().iter().find(|p| p.class == system).unwrap().pin).unwrap()
}

/// The files of Kw (half 0, half 1) and clear_at of a class.
pub fn small_files(nu: u32) -> [Vec<u8>; 3] {
    ["kw0", "kw1", "clear-at"].map(|kind| file(kind, &nu.to_string()))
}

/// The inner verifier's tables of a class, on the term list of one of its systems.
pub fn inner_tables(nu: u32, system: u8) -> Tables {
    let [kw0, kw1, clear_at] = small_files(nu);
    Tables::load(&kw0, &kw1, &clear_at, &term_list(system)).unwrap()
}

/// The header of a list of the vectors.
pub fn header(name: &str) -> Header {
    open(&file("header", name), &file("id", name).try_into().unwrap()).unwrap()
}

/// The message that most vectors sign: the pure form, the context "cases" and 32 bytes 5e.
pub fn signed() -> Vec<u8> {
    [b"\0\x05cases", &[0x5e; 32][..]].concat()
}

/// The bytes of a header of n keys with these weights (none for weights of 1), with zero top and salt.
pub fn header_bytes(n: u64, weights: &[u64]) -> Vec<u8> {
    let mut words = vec![0x7d + ((weights.is_empty() as u64) << 8) + (n << 32)];
    words.resize(15, 0);
    words.extend_from_slice(weights);
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Opens header bytes under their own identifier.
pub fn opened(bytes: &[u8]) -> Result<Header, Refusal> {
    open(bytes, &identifier(bytes))
}
