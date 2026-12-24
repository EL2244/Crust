//! The pinned systems: keys, sizes and the files of their tables. The provers' code generates them.

pub(crate) mod any_keys;
pub(crate) mod digests;
pub(crate) mod fields;
pub(crate) mod files;
pub(crate) mod level3;
pub(crate) mod pin;
pub(crate) mod ring;
pub(crate) mod tree;
pub(crate) mod two_layer;
use crate::pins::pin::Pin;

/// A pinned outer system with its system byte.
#[derive(Clone, Copy)]
pub struct SystemPin {
    /// The system byte.
    pub class: u8,
    /// The system.
    pub pin: Pin,
}

pub use crate::pins::any_keys::ANY_KEYS;
pub use crate::pins::any_keys::TABLE_DIGESTS;
pub use crate::pins::any_keys::TABLE_SALT;
pub use crate::pins::level3::LEVEL3_PINS;
pub use crate::pins::ring::RING;
pub use crate::pins::tree::TREE_MIDDLE;
pub use crate::pins::tree::TREE_OUTER;
pub use crate::pins::two_layer::TWO_LAYER;
