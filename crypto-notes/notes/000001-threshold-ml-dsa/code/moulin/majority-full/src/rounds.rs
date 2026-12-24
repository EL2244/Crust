//! Message fields of rounds that several kinds of run share, read by both the parties and the coordinator.
use crate::quorum::Side;
use crate::wire::{Field, Name, Route, Vector};

/// The size in bytes of an ML-KEM-1024 ciphertext.
pub const CIPHERTEXT: usize = 1_568;

/// The list of 64-byte nonces that every party sends to every party in round 1 of each run.
pub fn nonces() -> Field {
    let mut entry = Vec::new();
    entry.push(Vector::bytes(64));
    Field::of(Route::Listed, entry).between(Side::All, Side::All)
}

/// An echo with an empty entry, such as *committed* or *stored*.
pub fn empty(name: Name) -> Vec<Field> {
    let mut fields = Vec::new();
    fields.push(Field::of(Route::Echo(name), Vec::new()));
    fields
}

/// An echo with an empty entry that one group of parties sends and another tests.
pub fn between(name: Name, from: Side, to: Side) -> Vec<Field> {
    let mut fields = Vec::new();
    fields.push(Field::of(Route::Echo(name), Vec::new()).between(from, to));
    fields
}
