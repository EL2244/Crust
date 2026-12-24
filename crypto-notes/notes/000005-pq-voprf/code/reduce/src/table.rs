//! The simulated hash function, sampled when first asked.

use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::pack::words_to_bytes;

pub type Block = [u64; 17];

/// An entry carries the period in which `hash` made it, or 0. Entries of a dead period do not count; period 0 never dies.
pub struct Table {
    pub map: Trie<(u64, Block)>,
    pub dead: Trie<bool>,
    pub now: u64,
    /// The period of the last mark, which names the private table.
    pub own: u64,
}

pub fn empty() -> Table {
    Table { map: Trie::Empty, dead: Trie::Empty, now: 1, own: 0 }
}

fn word(x: u64) -> Vec<u8> {
    let mut k = Vec::new();
    words_to_bytes(&[x], &mut k);
    k
}

fn public_key(b: &[u8]) -> Vec<u8> {
    let mut k = Vec::new();
    k.push(0);
    k.extend_from_slice(b);
    k
}

fn private_key(own: u64, b: &[u8]) -> Vec<u8> {
    let mut k = Vec::new();
    k.push(1);
    words_to_bytes(&[own], &mut k);
    k.extend_from_slice(b);
    k
}

fn live(t: &Table, k: &[u8]) -> Option<Block> {
    match get(&t.map, k) {
        Some(e) => match get(&t.dead, &word(e.0)) {
            Some(_) => None,
            None => Some(e.1),
        },
        None => None,
    }
}

fn answer(t: Table, k: Vec<u8>, period: u64, fresh: &Block) -> (Table, Block) {
    match live(&t, &k) {
        Some(v) => (t, v),
        None => (Table { map: set(t.map, k, (period, *fresh)), dead: t.dead, now: t.now, own: t.own }, *fresh),
    }
}

/// The hash of b; fresh if it has none yet.
pub fn hash(t: Table, b: &[u8], fresh: &Block) -> (Table, Block) {
    let now = t.now;
    answer(t, public_key(b), now, fresh)
}

/// The same in the private table.
pub fn private(t: Table, b: &[u8], fresh: &Block) -> (Table, Block) {
    let own = t.own;
    answer(t, private_key(own, b), 0, fresh)
}

pub fn put(t: Table, b: &[u8], v: &Block) -> Table {
    Table { map: set(t.map, public_key(b), (0, *v)), dead: t.dead, now: t.now, own: t.own }
}

pub fn mark(t: Table) -> Table {
    Table { map: t.map, dead: t.dead, now: t.now + 1, own: t.now + 1 }
}

pub fn undo(t: Table) -> Table {
    Table { map: t.map, dead: set(t.dead, word(t.now), true), now: t.now + 1, own: t.own }
}
