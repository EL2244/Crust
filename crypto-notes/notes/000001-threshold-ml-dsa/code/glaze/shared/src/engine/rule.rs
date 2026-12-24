//! Rules of the engine, one bit for each. All hold, unless a test under the feature lab leaves some out.

/// Open outputs stand in the batch.
pub const OPEN_OUTPUTS: u32 = 1;
/// The weights read all replies of the circuit.
pub const WEIGHTS: u32 = 2;
/// A coin reads the replies of its level.
pub const COINS: u32 = 4;
/// The blind.
pub const BLIND: u32 = 8;
/// One blind for each target.
pub const BLIND_TARGET: u32 = 16;
/// The pads of the verdict name the target.
pub const PAD_TARGET: u32 = 32;
/// Pads on each message.
pub const PADS: u32 = 64;
/// The last mask.
pub const LAST_MASK: u32 = 128;
/// The pads of a round read the digest of the view.
#[cfg(feature = "lab")]
pub const VIEW: u32 = 256;
/// The coin of a level is read from the hash. A test leaves this out to meet a coin that is a node, which a hash gives
/// with chance 15 / 2^256.
pub const HASHED_COIN: u32 = 512;
