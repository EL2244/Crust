//! The setup of a session: streams that are known only to given sets of parties.

use tf_core::Gf128;
use tf_core::prg::{Seed, os_random};
use tf_net::{Net, Result, cheat};

/// A set of parties; bit `i` stands for party `i`.
pub type Set = u64;

pub fn contains(set: Set, party: usize) -> bool {
    set >> party & 1 == 1
}

pub fn xor(a: Seed, b: Seed) -> Seed {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// One seed for each of the `sets`, which all contain this party. Any two parties must list the sets
/// that they have in common in the same order.
///
/// Every member contributes, so a set of honest parties needs only one good random generator. A
/// cheater can give the members of its own sets different seeds, which only spoils sharings.
pub fn agree(net: &mut Net, sets: &[Set]) -> Result<Vec<Seed>> {
    // Party `i` multiplies by x^i, so that contributions from equal generators do not cancel out.
    let half = || (Gf128::from_bytes(os_random()) * Gf128::new(1 << net.me())).to_bytes();
    let draw = || -> Seed { [half(), half()].as_flattened().try_into().expect("two halves") };
    let mut seeds: Vec<_> = sets.iter().map(|_| draw()).collect();
    cheat::point("shamir: contributions to seeds", seeds.as_flattened_mut());

    let common = |peer| (0..sets.len()).filter(move |&i| contains(sets[i], peer));
    for peer in net.peers() {
        net.send(peer, &common(peer).flat_map(|i| seeds[i]).collect::<Vec<_>>())?;
    }
    for peer in net.peers() {
        let message = net.recv(peer, common(peer).count() * size_of::<Seed>())?;
        common(peer).zip(message.as_chunks().0).for_each(|(i, &theirs)| seeds[i] = xor(seeds[i], theirs));
    }
    Ok(seeds)
}
