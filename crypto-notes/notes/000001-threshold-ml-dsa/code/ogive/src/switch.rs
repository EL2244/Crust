//! Switches by which the crate's own tests drop one rule. Outside these tests each rule is kept.

/// A rule that a test can drop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rule {
    /// Load tests the identifiers of seeds and keys.
    Identifier,
    /// The check of a pool tests each sent bit.
    Proof,
    /// Take tests the own seed.
    OwnSeed,
    /// A piece of the coin adds the halves of both holders.
    Halves,
    /// A piece of the coin adds values of the other pair.
    Across,
    /// Hiding bits cover the word behind the first pass.
    Hide,
    /// Cancelling masks cover the terms of single places.
    Cancel,
    /// Rows lie under pads.
    Rows,
    /// Pads lie under spare rows.
    Spare,
    /// The values o lie under veils.
    Veil,
    /// A kit serves once.
    Counter,
    /// A claim hashes the pieces.
    Pieces,
    /// A claim hashes the pieces of earlier places.
    Earlier,
    /// A claim hashes the values o.
    Told,
    /// The keys of seals lie under covers.
    Cover,
    /// Reclaim and Call test the value that they are shown.
    Showing,
    /// The called place is spent.
    Mark,
    /// The first chain value needs mate and start.
    Start,
    /// A chain that passed needs both keys for a miss.
    Both,
    /// show reads the chain value.
    Live,
    /// A slot lies under the keys for a pass.
    Lock,
    /// The fill has a key.
    Fill,
    /// The digest of a list reads the number of slots.
    Number,
    /// A link key is taken once for a pool.
    Once,
    /// Pads and fill read the string of the sender's link key.
    Owned,
    /// Steering gives its pick. A test drops a third of the picks, which are else missing at one place in thousands.
    Picks,
    /// Call tests the own flag.
    Flag,
    /// A MAC of Swap reads the digests of the third party's proof.
    Chains,
}

#[cfg(not(test))]
#[inline(always)]
pub(crate) fn kept(_: Rule) -> bool {
    true
}

/// A place where a cheating party of a test flips a bit of its own message in a pool: place, round and side.
#[cfg(not(test))]
#[inline(always)]
pub(crate) fn cheat(_: usize, _: usize, _: usize, _: &mut [u8]) {}

#[cfg(test)]
pub(crate) use dropped::*;

#[cfg(test)]
#[path = "tests/switch.rs"]
mod dropped;
