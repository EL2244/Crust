//! The messages of an inner proof whose slots each have one (moraine-two-layer.md, section 7): the rows of
//! the message table, and the point at which a claim on that table lies in an outer system's stack.

/// The claim on the message table that the closing rounds leave.
pub use crate::forms::boolean_half::MessageClaim;
use crate::forms::common::LANES;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::layout::Stack;

/// The words of one message, words(M').
pub type Words = [u64; LANES];
/// The table of the outer system's stack that holds the message tables (aggregate-proof-system.md, section
/// 8).
pub const CODE: usize = 14;
/// The lowest column coordinates of the message tables, which name the inner proof.
pub const PROOF_BITS: usize = 2;

/// The rows of the message table: the first message in each spare slot, then the messages of the set offsets
/// in rising order.
pub fn slots(signed: impl IntoIterator<Item = Words>) -> Vec<Words> {
    let mut signed = signed.into_iter().peekable();
    let first = signed.peek().copied();
    core::iter::repeat_n(first, SPARE).flatten().chain(signed).collect()
}
/// For each word of words(M'), the row of the slot table whose constant it is: twice the row's number, plus
/// one for an input of a unit.
pub fn rows(s: &InnerSystem) -> [usize; LANES] {
    let (prep, units) = (&s.setup.prep, s.setup.prep.circuit.units.len());
    let row =
        |(x, i): (usize, usize)| if x < units { 1 + 2 * (32 * x + i) } else { 2 * (8 * (x - units) + i) };
    core::array::from_fn(|i| row(prep.public[i]))
}
/// The point of the stack at which the claim on the message table of inner proof number inner is a claim on
/// the tables: column (the bits of inner, slot, zeros), row and selector as for the slot table, and the table
/// CODE.
pub(crate) fn stack_point<V: Clone>(
    m: &MessageClaim<V>,
    inner: usize,
    st: &Stack,
    zero: &V,
    one: &V,
) -> Vec<V> {
    assert!(
        inner >> PROOF_BITS == 0
            && PROOF_BITS + m.slot.len() <= st.mu
            && m.row.len() - 2 <= st.m
            && CODE >> st.lty == 0
    );
    let bit = |x: usize, i: usize| if x >> i & 1 == 1 { one.clone() } else { zero.clone() };
    let mut p: Vec<V> = (0..PROOF_BITS).map(|i| bit(inner, i)).collect();
    p.extend_from_slice(&m.slot);
    p.resize(st.mu, zero.clone());
    p.extend_from_slice(&m.row[..4]);
    p.extend_from_slice(&m.row[6..]);
    p.resize(st.mu + st.m, zero.clone());
    p.extend_from_slice(&m.row[4..6]);
    p.extend((0..st.lty).map(|i| bit(CODE, i)));
    p
}
