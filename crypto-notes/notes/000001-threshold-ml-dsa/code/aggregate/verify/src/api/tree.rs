//! Tree Moraine (version byte 0x6f). All signers sign one message.

use crate::api::BadSignature;
use crate::api::Checked;
use crate::api::Header;
use crate::api::Id;
use crate::api::KeyList;
use crate::api::ListError;
use crate::api::Message;
use crate::api::Need;
use crate::api::OpenError;
use crate::api::PublicKey;
use crate::api::Refusal;
use crate::api::Runner;
use crate::api::Salt;
use crate::api::Signers;
use crate::api::Version;
pub use crate::forms::one_message::MAX_DEPTH;
use crate::forms::one_message::verify_in;
use crate::key_list::rebuild_with;
use crate::key_list::register_with;
use crate::systems::others;
pub use crate::systems::others::Systems;
use core::num::NonZeroU64;

/// Register: the header, its identifier and the keys. The runner may spread the work over threads.
pub fn register(
    list: &[(PublicKey, NonZeroU64)],
    salt: Salt,
    runner: &impl Runner,
) -> Result<KeyList, ListError> {
    register_with(Version::Tree, Version::Tree, list, salt, runner)
}
/// Rebuild: the keys again under a known header, refused unless the list gives that header.
pub fn rebuild(
    list: &[(PublicKey, NonZeroU64)],
    c: &Header,
    runner: &impl Runner,
) -> Result<KeyList, ListError> {
    rebuild_with(Version::Tree, list, c, runner)
}
/// Open: the header in these bytes, if they hash to the trusted identifier.
pub fn open(bytes: &[u8], trusted: &Id) -> Result<Header, OpenError> {
    Header::open(Version::Tree, bytes, trusted)
}
/// Checks one signature under the key at an index, as a prover must before it takes the signature.
pub fn check_signature(r: &KeyList, m: &Message, index: u32, sig: &[u8]) -> Result<Checked, BadSignature> {
    crate::demand(r.header().version() == Version::Tree, BadSignature::Index)?;
    r.check_signature(m, index, sig)
}
/// Decodes and tests the systems of the header's class. A caller keeps the value for all checks under the
/// class.
pub fn load_for(c: &Header) -> Systems {
    others::load_for(Version::Tree, c)
}
/// The default cap on the depth. All checks of one application pass one cap, and the bounds on security
/// weaken with each level.
pub const DEFAULT_DEPTH: u8 = 7;
/// Verify: the signers of the message, if they meet the need and the tree is no deeper than max_depth.
pub fn verify(
    s: &Systems,
    c: &Header,
    m: &Message,
    b: &[u8],
    need: Need,
    max_depth: u8,
) -> Result<Signers, Refusal> {
    verify_in(Version::Tree, s, c, m, b, need, max_depth)
}
