//! The form near category 3 (version byte 0x6b; variants, section 2). It takes a drawn salt alone, and all
//! signers sign one message.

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
    register_with(Version::Level3, Version::Level3, list, salt, runner)
}
/// Rebuild: the keys again under a known header, refused unless the list gives that header. The hashed salt
/// of the list in its order is refused too, under any version byte and whatever its five unused bits. No test
/// shows that another salt was drawn.
pub fn rebuild(
    list: &[(PublicKey, NonZeroU64)],
    c: &Header,
    runner: &impl Runner,
) -> Result<KeyList, ListError> {
    crate::demand(c.version() == Version::Level3, ListError::OtherHeader)?;
    crate::demand(!crate::key_list::salt_is_hashed(list, c), ListError::OtherHeader)?;
    rebuild_with(Version::Level3, list, c, runner)
}
/// Open: the header in these bytes, if they hash to the trusted identifier.
pub fn open(bytes: &[u8], trusted: &Id) -> Result<Header, OpenError> {
    Header::open(Version::Level3, bytes, trusted)
}
/// Checks one signature under the key at an index, as a prover must before it takes the signature.
pub fn check_signature(r: &KeyList, m: &Message, index: u32, sig: &[u8]) -> Result<Checked, BadSignature> {
    crate::demand(r.header().version() == Version::Level3, BadSignature::Index)?;
    r.check_signature(m, index, sig)
}
/// Decodes and tests the systems of the header's class. A caller keeps the value for all checks under the
/// class.
pub fn load_for(c: &Header) -> Systems {
    others::load_for(Version::Level3, c)
}
/// Verify: the signers of the message, if they meet the need.
pub fn verify(s: &Systems, c: &Header, m: &Message, b: &[u8], need: Need) -> Result<Signers, Refusal> {
    verify_in(Version::Level3, s, c, m, b, need, 1)
}
