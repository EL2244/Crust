//! Calls for cheating parties in tests. Nothing built on them is secure.
use crate::wire::{Digest, VERIFYING};
use crate::{Carry, Head, Identity, Row, Setup, Step, Voter, count, log};
use zeroize::Zeroizing;

/// A row with any values under any head.
pub fn row(setup: &Setup, head: &Head, u: usize, values: Vec<u16>) -> Option<Row> {
    Row::new(setup, head, u, values)
}

/// A voter at any place and under any run.
pub fn voter(me: &Identity, j: u16, head: &Head, capsules: &[u8]) -> Option<Voter> {
    Voter::new(me, j, head, capsules)
}

/// The join list of any delivery.
pub fn joins(setup: &Setup, me: u16, incoming: &[u8]) -> Option<Vec<u8>> {
    let posts = log::read(setup.n, &setup.keys, &setup.sid, Step::Join as u8, me, incoming).ok()?;
    Some(count::joins(if setup.plan.count > 0 { 2 * VERIFYING } else { VERIFYING }, &posts, incoming))
}

/// A carry under any name and run.
pub fn renamed(mut carry: Carry, sid: Digest, run: Digest) -> Carry {
    (carry.sid, carry.run) = (sid, run);
    carry
}

/// A carry for any batch, with any parties left out.
pub fn rewound(mut carry: Carry, batch: usize, faulty: &[u16]) -> Carry {
    (carry.batch, carry.faulty) = (batch, faulty.to_vec());
    carry
}

/// Flips one bit of a member's seed (0), join list (1) or members (2).
pub fn spoil(member: &mut crate::Member, what: usize) {
    member.spoil(what);
}

/// Runs the guard's tests on a statement, after the round that made it.
pub fn again(
    member: &crate::Member,
    setup: &crate::Setup,
    incoming: &[u8],
    reply: &[u8],
) -> Result<(), crate::Abort> {
    member.again(setup, incoming, reply)
}

/// Puts any tails into a carry.
pub fn put_tails(carry: &mut Carry, tails: Zeroizing<Vec<u16>>) {
    carry.tails = tails;
}
