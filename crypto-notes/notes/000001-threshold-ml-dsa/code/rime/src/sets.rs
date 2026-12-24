//! Parties and sets of parties. Each list rises.
use crate::Parties;
use crate::Party;

/// Whether party i is in s. A number outside 1..16 is in no set.
pub(crate) fn has(s: Parties, i: Party) -> bool {
    i != 0 && i <= 16 && (s >> (i - 1)) & 1 == 1
}
pub(crate) fn size(s: Parties) -> u16 {
    place(s, 17) as u16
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
/// All sets of count parties among 1..n.
pub(crate) fn sets(n: u16, count: u16) -> Vec<Parties> {
    let mut out = Vec::new();
    for s in 0..1u32 << n {
        if size(s as Parties) == count {
            out.push(s as Parties);
        }
    }
    out
}
/// All sets of t - 1 parties. Each indexes one piece of the key, which the parties outside it hold.
pub(crate) fn pieces(t: u16, n: u16) -> Vec<Parties> {
    sets(n, t - 1)
}
/// The dealer of a piece is the least party outside its set.
pub(crate) fn dealer(c: Parties) -> Party {
    let mut i = 1;
    while has(c, i) {
        i += 1;
    }
    i
}
/// The pieces that i deals.
pub(crate) fn dealt(t: u16, n: u16, i: Party) -> Vec<Parties> {
    let all = pieces(t, n);
    let mut out = Vec::new();
    for a in 0..all.len() {
        if dealer(all[a]) == i {
            out.push(all[a]);
        }
    }
    out
}
/// The sets of the list that do not hold j.
pub(crate) fn without(list: &[Parties], j: Party) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        if !has(list[a], j) {
            out.push(list[a]);
        }
    }
    out
}
/// The pieces that i holds.
pub(crate) fn held(t: u16, n: u16, i: Party) -> Vec<Parties> {
    without(&pieces(t, n), i)
}
/// The pieces whose seeds i sends to j.
pub(crate) fn sent(t: u16, n: u16, i: Party, j: Party) -> Vec<Parties> {
    without(&dealt(t, n, i), j)
}
/// The pieces that both i and j hold.
pub(crate) fn common(t: u16, n: u16, i: Party, j: Party) -> Vec<Parties> {
    without(&held(t, n, i), j)
}
/// The place of c in the list, or the length of the list.
pub(crate) fn index(list: &[Parties], c: Parties) -> usize {
    let mut a = 0;
    while a < list.len() && list[a] != c {
        a += 1;
    }
    a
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
/// Whether s has t parties in 1..n, with i among them.
pub(crate) fn quorum(t: u16, n: u16, s: Parties, i: Party) -> bool {
    size(s) == t && place(s, n + 1) == usize::from(t) && has(s, i)
}
/// The place of k in the list, or the length of the list.
pub(crate) fn index_of(list: &[usize], k: usize) -> usize {
    let mut a = 0;
    while a < list.len() && list[a] != k {
        a += 1;
    }
    a
}
/// The members of s other than i.
pub(crate) fn others_in(s: Parties, i: Party) -> Vec<Party> {
    members(s & !(1 << (i - 1)))
}
/// j if it is the first to fail: the least party named by a test over parties in rising order.
pub(crate) fn first(failed: Party, j: Party, passes: bool) -> Party {
    if failed == 0 && !passes { j } else { failed }
}
