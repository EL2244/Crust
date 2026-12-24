//! The public record of a pool, which the coordinator keeps.
use crate::Digest;
use crate::Name;
use crate::Parties;
use crate::Party;

/// What the coordinator knows of a finished pool. It has no Clone, but a second PoolRelay on the same replies forms it
/// again, so the host gives a pool to one Coordinator.
///
/// ```compile_fail,E0599
/// fn twice(x: ogive::Seen) -> [ogive::Seen; 2] {
///     [x.clone(), x]
/// }
/// ```
///
/// ```
/// fn once(x: ogive::Seen) -> [ogive::Seen; 1] {
///     [x]
/// }
/// ```
#[derive(PartialEq, Eq, Debug)]
pub struct Seen {
    pub(crate) gid: Digest,
    pub(crate) pid: Digest,
    pub(crate) set: Parties,
    /// The parties of the set by place.
    pub(crate) places: Vec<Party>,
    /// The number J of attempts, and the number J' of kits (0 among two pairs).
    pub(crate) attempts: u16,
    pub(crate) kits: u16,
}

impl Seen {
    /// The name of the pool in requests.
    pub fn name(&self) -> Name {
        let mut out = [0; 16];
        out.copy_from_slice(&self.pid[..16]);
        out
    }
}
