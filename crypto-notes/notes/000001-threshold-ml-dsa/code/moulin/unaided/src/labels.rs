//! The labels of Hash, G and PRF, each after moulin-core's prefix. Those of channels, coins and the engine come from
//! moulin-mpc, with the names of the echoes.
pub use moulin_mpc::labels::*;

/// The first part of a task and of a public part.
pub const NAME: [u8; 8] = *b"moulin-u";
/// The first part of a task whose engine multiplies by carries.
#[cfg(feature = "carries")]
pub const CARRIED: [u8; 8] = carried!();

/// Labels of Hash.
pub const PICK: &str = "u/pick";
pub const COMMITTEE: &str = "u/committee";
pub const IMAGE: &str = "u/image";
pub const KEY: &str = "u/key";
pub const HOLDS: &str = "u/holds";
pub const LAGRANGE: &str = "u/lagrange";
pub const VECTORS: &str = "u/vectors";

/// Labels of G. CONVERT, for the weights of share conversion, is the same string as WEIGHTS below; it keeps a name
/// of its own since the two serve different functions.
pub const IDENTITY: &str = "u/identity";
pub const CONVERT: &str = "u/weights";

/// Labels of PRF.
pub const PAIR: &str = "u/pair";
pub const LOAD: &str = "u/load";
pub const SHARE: &str = "u/share";
pub const NONCE_PAD: &str = "u/nonce-pad";
pub const ONLINE: &str = "u/online";
pub const MARK: &str = "u/mark";

/// Labels that serve two functions: weights serves Hash (of the conversion's weights) and, as CONVERT, G; stored serves
/// Hash and PRF.
pub const WEIGHTS: &str = "u/weights";
pub const STORED: &str = "u/stored";
