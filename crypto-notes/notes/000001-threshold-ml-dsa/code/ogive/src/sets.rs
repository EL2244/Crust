//! Parties, sets of parties, and the blocks that index the pieces of a key. Each list rises.
use crate::Parties;
use crate::Party;

/// Whether party i is in s. A number outside 1..16 is in no set.
pub(crate) fn has(s: Parties, i: Party) -> bool {
    i != 0 && i <= 16 && (s >> (i - 1)) & 1 == 1
}
/// The number of members of s below i.
pub(crate) fn place(s: Parties, i: Party) -> usize {
    let mut count = 0;
    for j in 1..i {
        if has(s, j) {
            count += 1;
        }
    }
    count
}
pub(crate) fn size(s: Parties) -> usize {
    place(s, 17)
}
pub(crate) fn members(s: Parties) -> Vec<Party> {
    let mut out = Vec::new();
    for i in 1..17 {
        if has(s, i) {
            out.push(i);
        }
    }
    out
}
/// The set of the parties 1 to n, for n up to 16.
pub(crate) fn all(n: u16) -> Parties {
    ((1u32 << n) - 1) as Parties
}
/// The set of party i alone.
pub(crate) fn only(i: Party) -> Parties {
    1 << (i - 1)
}
/// All sets of count parties among 1..n.
pub(crate) fn sets(n: u16, count: usize) -> Vec<Parties> {
    let mut out = Vec::new();
    for s in 0..1u32 << n {
        if size(s as Parties) == count {
            out.push(s as Parties);
        }
    }
    out
}
/// The dealer of the piece of a block is the least party outside it.
pub(crate) fn dealer(c: Parties) -> Party {
    let mut i = 1;
    while has(c, i) {
        i += 1;
    }
    i
}
/// The blocks whose pieces i deals.
pub(crate) fn dealt(blocks: &[Parties], i: Party) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..blocks.len() {
        if dealer(blocks[a]) == i {
            out.push(blocks[a]);
        }
    }
    out
}
/// The blocks of the list that do not hold j, whose pieces j holds.
pub(crate) fn without(list: &[Parties], j: Party) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        if !has(list[a], j) {
            out.push(list[a]);
        }
    }
    out
}
/// The place of c in the list, or the length of the list.
pub(crate) fn index(list: &[Parties], c: Parties) -> usize {
    let mut a = 0;
    while a < list.len() && list[a] != c {
        a += 1;
    }
    a
}
