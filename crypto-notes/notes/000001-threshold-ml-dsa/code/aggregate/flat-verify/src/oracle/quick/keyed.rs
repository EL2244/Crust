//! The calls of the forms with rounds and trees of their own.
pub use crate::hash::tree_calls;
use crate::transcript::STRINGS;
use aggregate_hash::One;
use aggregate_hash::frame;

/// The identifier of a registered list, from the words of its header.
pub fn flat_id(words: &[u64]) -> [u64; 8] {
    aggregate_hash::flat_id(&One, words)
}
/// The key of a proof's trees and rounds, from the words that the verifier knows.
pub fn statement_key(class: u8, words: &[u64]) -> [u64; 8] {
    aggregate_hash::statement_key(&One, STRINGS, class, words)
}
/// What the calls of a tree begin with: the state of SHA-512 after the label and the key.
pub type Start = frame::Start;
/// The start of the calls of tree 0, under the list's name.
pub fn list_start(name: &[u64; 8]) -> Start {
    aggregate_hash::keyed_start(
        &One,
        if cfg!(feature = "gf192") { frame::LIST_142 } else { frame::LIST },
        name,
    )
}
/// The rounds of one proof, under its key.
pub struct Chain(aggregate_hash::Chain<One>);
impl Chain {
    /// The rounds under a key and a system byte.
    pub fn keyed(key: &[u64; 8], class: u8) -> Self {
        Self(aggregate_hash::Chain::keyed(One, STRINGS, key, class))
    }
    /// The start of the calls of the proof's trees.
    pub fn tree_start(&self) -> Start {
        *self.0.tree_start()
    }
    /// Adds words to the open message.
    pub fn absorb_words(&mut self, words: &[u64]) {
        self.0.absorb_words(words)
    }
    /// The next word of the round's output. The first squeeze after new words ends the open round.
    #[inline]
    pub fn squeeze(&mut self) -> u64 {
        self.0.squeeze()
    }
}
