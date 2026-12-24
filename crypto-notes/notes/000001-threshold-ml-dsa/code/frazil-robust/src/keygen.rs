//! Key generation, as in Frazil. Holders::generate starts it.
use crate::Abort;
use crate::Share;
pub use frazil::keygen::Host;
use seed_engine::keys::Keys;

/// A holder's part of one run.
pub struct Keygen(pub(crate) frazil::keygen::Keygen);

impl Keygen {
    /// Takes the request, and then each reply but the last, and gives the next message.
    pub fn step(&mut self, keys: &Keys, message: &[u8]) -> Result<Vec<u8>, Abort> {
        self.0.step(keys, message)
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        self.0.waits_for_verdict()
    }

    /// Takes the last reply and 32 fresh bytes, and gives the share if this holder passes.
    pub fn finish(self, keys: &Keys, reply: &[u8], fresh: &[u8; 32]) -> Result<Share, Abort> {
        self.0.finish(keys, reply, fresh)
    }
}
