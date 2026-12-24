//! Two-layer Moraine on the module digest (version byte 0x7d).

use crate::api::BadSignature;
use crate::api::Checked;
use crate::api::Header;
use crate::api::Id;
use crate::api::KeyList;
use crate::api::ListError;
use crate::api::Message;
use crate::api::Need;
use crate::api::OpenError;
use crate::api::PairList;
use crate::api::PublicKey;
use crate::api::Refusal;
use crate::api::Runner;
use crate::api::Salt;
use crate::api::Signers;
use crate::api::Version;
use crate::forms::two_layer;
use crate::forms::two_layer::Asked;
use crate::key_list::rebuild_with;
use crate::key_list::register_with;
use crate::systems;
pub use crate::systems::Systems;
use alloc::vec::Vec;
use core::num::NonZeroU64;

/// Register: the header, its identifier and the keys. Under the feature `vector` the runner may spread the
/// work over threads. The default build does not call it.
pub fn register(
    list: &[(PublicKey, NonZeroU64)],
    salt: Salt,
    runner: &impl Runner,
) -> Result<KeyList, ListError> {
    register_with(Version::Module, Version::Module, list, salt, runner)
}
/// Rebuild: the keys again under a known header, refused unless the list gives that header.
pub fn rebuild(
    list: &[(PublicKey, NonZeroU64)],
    c: &Header,
    runner: &impl Runner,
) -> Result<KeyList, ListError> {
    rebuild_with(Version::Module, list, c, runner)
}
/// Open: the header in these bytes, if they hash to the trusted identifier.
pub fn open(bytes: &[u8], trusted: &Id) -> Result<Header, OpenError> {
    Header::open(Version::Module, bytes, trusted)
}
/// Checks one signature under the key at an index, as a prover must before it takes the signature.
pub fn check_signature(r: &KeyList, m: &Message, index: u32, sig: &[u8]) -> Result<Checked, BadSignature> {
    crate::demand(r.header().version() == Version::Module, BadSignature::Index)?;
    r.check_signature(m, index, sig)
}
/// Decodes and tests the systems of the header's class. A caller keeps the value for all checks under the
/// class.
pub fn load_for(c: &Header) -> Systems {
    systems::load_for(Version::Module, c)
}
/// Decodes and tests the systems with these system bytes.
pub fn load(wanted: &[u8]) -> Systems {
    systems::load(Version::Module, wanted)
}
/// Verify: the signers of one message, if they meet the need.
pub fn verify(s: &Systems, c: &Header, m: &Message, b: &[u8], need: Need) -> Result<Signers, Refusal> {
    two_layer::verify_as(Version::Module, s, c, Asked::One(m, need), b)?.pop().ok_or(Refusal::Unsupported)
}
/// VerifyEach: the signers of each of one to four pair lists.
pub fn verify_each(
    s: &Systems,
    c: &Header,
    pair_lists: &[PairList],
    b: &[u8],
) -> Result<Vec<Signers>, Refusal> {
    two_layer::verify_as(Version::Module, s, c, Asked::PairLists(pair_lists), b)
}
