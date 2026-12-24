//! Round 1 as a host calls it: under an approval that names the signers beside the message.
use super::{Signer, read_name};
use crate::hand_off::place_of;
use crate::key::Public;
use crate::wire::{Abort, Reader};
use alloc::vec::Vec;

/// Whether each entry of a is in b.
fn within(a: &[u32], b: &[u32]) -> bool {
    let mut all = true;
    for q in 0..a.len() {
        all = all && place_of(b, a[q]) < b.len();
    }
    all
}

impl Signer {
    /// Whether the bytes start with the name of an attempt that is held for another set of signers.
    fn held_for_others(&self, signers: &[u32], incoming: &[u8]) -> bool {
        let mut r = Reader::new(incoming);
        match read_name(&mut r) {
            Ok((label, group, lane)) => {
                let i = self.find(&label, group, lane);
                if i == self.attempts.len() {
                    return false;
                }
                let held = &self.attempts[i].share.signers;
                !(within(held, signers) && within(signers, held))
            }
            Err(_) => false,
        }
    }

    /// Round 1: on the formatted message M' that the caller approved for this set of signers, in any order, the signer
    /// sends its share of E. It refuses, with no change, a request that names an attempt of another set or another
    /// message, and an attempt that it does not hold or has begun. Each round refuses public data other than its key's.
    pub fn round1_among(
        &mut self,
        public: &Public,
        signers: &[u32],
        formatted: &[u8],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if self.held_for_others(signers, incoming) {
            return Err(Abort::Message);
        }
        self.round1(public, formatted, incoming)
    }
}
