//! How the network learns whom to connect.

use commonware_cryptography::PublicKey;
use commonware_p2p::{Address, AddressableManager, AddressableTrackedPeers, Manager, TrackedPeers};
use commonware_utils::ordered::{Map, Set};

/// Told of the peers that matter after genesis, each turn and each change. The number is the height
/// of that block, so all nodes give one set one number.
pub trait Directory<P: PublicKey>: Send + 'static {
    /// The members vote, or are newcomers on a chain with keys for a service. The followers are
    /// newcomers of a recorded change and the members of the term before. The node must be able to dial its own bootstrap peers, since they do not dial it.
    fn track(&mut self, height: u64, members: &Set<P>, followers: Set<P>, bootstrap: &[P]);
}

/// A network whose peers are fixed from outside.
impl<P: PublicKey> Directory<P> for () {
    fn track(&mut self, _: u64, _: &Set<P>, _: Set<P>, _: &[P]) {}
}

/// A network that finds addresses by itself. All nodes must hold one set of members for a number, and
/// followers are not dialed, so the network's own settings must list the bootstrap peers too.
pub struct Discovered<M>(pub M);

impl<P: PublicKey, M: Manager<PublicKey = P>> Directory<P> for Discovered<M> {
    fn track(&mut self, height: u64, members: &Set<P>, followers: Set<P>, bootstrap: &[P]) {
        let followers = Set::from_iter_dedup(followers.iter().chain(bootstrap).cloned());
        let _ = self.0.track(height, TrackedPeers::new(members.clone(), followers));
    }
}

/// A network that is given addresses, here from a fixed book. Peers with no address are left out.
/// The network dials only its first set, so bootstrap peers stand there beside the members.
pub struct Addressed<M: AddressableManager>(pub M, pub Map<M::PublicKey, Address>);

impl<P: PublicKey, M: AddressableManager<PublicKey = P>> Directory<P> for Addressed<M> {
    fn track(&mut self, height: u64, members: &Set<P>, followers: Set<P>, bootstrap: &[P]) {
        let Addressed(network, book) = self;
        let entry = |peer: &P| Some((peer.clone(), book.get_value(peer)?.clone()));
        let dialed = Map::from_iter_dedup(members.iter().chain(bootstrap).filter_map(entry));
        let followers = Map::from_iter_dedup(followers.iter().filter_map(entry));
        let _ = network.track(height, AddressableTrackedPeers::new(dialed, followers));
    }
}
