pub use prover::{block, field, hash};
pub mod circuit;
pub mod pcs;
pub mod verify;
pub mod prove;
pub mod recursion;
pub mod reprove;
/// What the one-time pads of the accumulation layer hide: the challenges (true) or the round messages (false).
pub const PAD_CHALLENGES: bool = false;
