//! Holder sets and groups, in the order that gives each its place, and the weights of a rest. All values are public.
use crate::Parties;
use crate::Party;
use crate::params::Row;
use crate::picks;
use crate::pieces::sets;

/// The number of parties in a set.
pub(crate) fn size(s: Parties) -> usize {
    s.count_ones() as usize
}
/// The least party of a set that is not empty.
pub(crate) fn least(s: Parties) -> Party {
    s.trailing_zeros() as Party + 1
}
/// The binomial coefficient, or 0 if k passes n.
pub(crate) fn choose(n: usize, k: usize) -> usize {
    if k > n {
        return 0;
    }
    let mut out = 1;
    for a in 0..k {
        out = out * (n - a) / (a + 1);
    }
    out
}
/// The set of the parties pick[a] + 1.
fn picked(pick: &[usize]) -> Parties {
    let mut s = 0u64;
    for a in 0..pick.len() {
        s |= 1 << pick[a];
    }
    s
}
/// All sets of count parties among 1 to n, in lexicographic order of their rising lists.
pub(crate) fn all(n: usize, count: usize) -> Vec<Parties> {
    let mut out = Vec::new();
    if count > n {
        return out;
    }
    let (mut pick, mut more) = (picks::first(count), true);
    while more {
        out.push(picked(&pick));
        more = picks::next(&mut pick, n);
    }
    out
}
/// The holder sets.
pub(crate) fn holders(row: &Row) -> Vec<Parties> {
    all(row.n, row.holders())
}
/// The groups of all sizes, one list after the other.
pub(crate) fn groups(row: &Row) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..row.sizes.len() {
        out.extend_from_slice(&all(row.n, row.sizes[a].k));
    }
    out
}
/// The number of pieces that a party holds.
pub(crate) fn held(row: &Row) -> usize {
    choose(row.n - 1, row.holders() - 1)
}
/// The sets of a list at the given places.
pub(crate) fn pick(list: &[Parties], places: &[usize]) -> Vec<Parties> {
    let mut out = Vec::with_capacity(places.len());
    for a in 0..places.len() {
        out.push(list[places[a]]);
    }
    out
}
/// The signer sets that hold party i.
pub(crate) fn quorums(row: &Row, i: Party) -> Vec<Parties> {
    let list = all(row.n, row.t);
    pick(&list, &sets::holding(&list, sets::one(i)))
}
/// The places of the pieces that i deals to l.
pub(crate) fn dealt(holders: &[Parties], i: Party, l: Party) -> Vec<usize> {
    let mut out = Vec::new();
    for m in 0..holders.len() {
        if l != i && least(holders[m]) == i && sets::has(holders[m], l) {
            out.push(m);
        }
    }
    out
}
/// The place of x in a rising list that holds it.
pub(crate) fn place_in(list: &[usize], x: usize) -> usize {
    let (mut lo, mut hi) = (0, list.len());
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if list[mid] <= x {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}
/// The sum of w(k, j) over the groups of size k that hold a given signer and lie in a holder set with u signers.
fn inside(row: &Row, s: usize, u: usize) -> i64 {
    let (size, mut sum) = (&row.sizes[s], 0);
    for j in 1..size.w.len() + 1 {
        sum += size.w[j - 1] * (choose(u - 1, j - 1) * choose(row.holders() - u, size.k - j)) as i64;
    }
    sum
}
/// The weight in a rest of a piece whose holder set has u signers, for u from 1 on.
fn piece_weight(row: &Row, u: usize) -> i64 {
    let mut sum = 0;
    for s in 0..row.sizes.len() {
        sum += inside(row, s, u);
    }
    row.den() as i64 / u as i64 - row.odd() as i64 * sum
}
/// These weights at place u, for u from 1 to min(T, g).
pub(crate) fn piece_weights(row: &Row) -> Vec<i64> {
    let (most, mut out) = (if row.t < row.holders() { row.t } else { row.holders() }, Vec::new());
    out.push(0);
    for u in 1..most + 1 {
        out.push(piece_weight(row, u));
    }
    out
}
/// The weight in a rest of the noise of a group that holds a signer.
pub(crate) fn noise_weight(row: &Row, g: Parties, set: Parties) -> i64 {
    -(row.odd() as i64) * row.weight(size(g), size(g & set))
}
