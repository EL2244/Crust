//! Four streams of leaves side by side, in the form that the scan of moulin-core reads.
use crate::lanes::{Prefix, Sponges};

/// Words of a block.
const WORDS: usize = 17;

/// The streams.
pub struct Four {
    sponges: Sponges<4>,
    at: usize,
}

impl Four {
    /// The streams on these words and on the nodes whose word w is nodes[w][l].
    pub fn new(label: &Prefix, names: &[u64; 4], nodes: &[[u64; 4]; 4]) -> Four {
        let mut sponges = Sponges::empty();
        sponges.start(label, names, nodes);
        Four { sponges, at: 0 }
    }

    /// The next 8 bytes of each stream, as often as out has room for four words.
    pub fn words(&mut self, out: &mut [u64]) {
        for row in 0..out.len() / 4 {
            if self.at == WORDS {
                self.sponges.next();
                self.at = 0;
            }
            out[4 * row..4 * row + 4].copy_from_slice(&self.sponges.state[self.at]);
            self.at += 1;
        }
    }
}
