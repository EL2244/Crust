//! Echoes, which are tags under keys that two parties share.
use crate::prepare::label::{self, Link};
use crate::prepare::shape::{ECHO_LEN, Group};
use crate::{Abort, Digest};
use range_keys::wire::equal;
use zeroize::Zeroize;

/// The keys of one party in one session, by the number of the other party less one.
pub struct Links {
    pub(crate) me: usize,
    /// From the party's own dealing.
    pub(crate) out: Vec<Link>,
    /// From the dealings that passed.
    pub(crate) back: Vec<Link>,
    pub(crate) heard: Vec<bool>,
}

impl Drop for Links {
    fn drop(&mut self) {
        self.out.zeroize();
        self.back.zeroize();
    }
}

impl Links {
    /// One tag for each party, with zeros at the own place.
    pub fn echo(&self, decision: &Digest) -> Vec<u8> {
        let mut tags = Vec::new();
        for j in 0..self.out.len() {
            if j + 1 == self.me {
                tags.extend_from_slice(&[0; ECHO_LEN]);
            } else {
                tags.extend_from_slice(&label::echo(&self.out[j], decision));
            }
        }
        ct::open_slice(&tags);
        tags
    }

    /// Passes if T - 1 other parties sent a valid tag. tags holds one place for each sender.
    pub fn hold(&self, group: &Group, decision: &Digest, tags: &[u8]) -> Result<(), Abort> {
        if tags.len() != ECHO_LEN * group.setting.n {
            return Err(Abort::Malformed);
        }
        let mut count = 1;
        for j in 0..group.setting.n {
            let expected = label::echo(&self.back[j], decision);
            if j + 1 != self.me && self.heard[j] && equal(&tags[ECHO_LEN * j..ECHO_LEN * (j + 1)], &expected)
            {
                count += 1;
            }
        }
        if count >= group.setting.t { Ok(()) } else { Err(Abort::Quorum) }
    }
}
