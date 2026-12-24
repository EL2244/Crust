//! Echoes, which are tags under keys that two parties share, and the session that holds these keys.
use crate::shape::{Group, STACK, Shape, TAG_LEN};
use crate::wire::equal;
use crate::{Abort, Digest, Terms, label};
use zeroize::Zeroize;

/// The tag keys of one party in one session, by the number of the other party less one.
pub struct Links {
    pub(crate) me: usize,
    pub(crate) out: Vec<[u8; 32]>,
    pub(crate) back: Vec<[u8; 32]>,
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
        ct::wiped!(STACK, {
            let mut tags = Vec::new();
            for j in 0..self.out.len() {
                if j + 1 == self.me {
                    tags.extend_from_slice(&[0; TAG_LEN]);
                } else {
                    tags.extend_from_slice(&label::tag(&self.out[j], self.me as u8, j as u8 + 1, decision));
                }
            }
            tags
        })
    }

    /// Passes if N - f - 1 other parties sent a valid tag. tags holds one place for each sender.
    pub fn hold(&self, group: &Group, decision: &Digest, tags: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            if tags.len() != TAG_LEN * group.n {
                return Err(Abort::Malformed);
            }
            let mut count = 1;
            for j in 0..group.n {
                let mut expected = label::tag(&self.back[j], j as u8 + 1, self.me as u8, decision);
                if j + 1 != self.me
                    && self.heard[j]
                    && equal(&tags[TAG_LEN * j..TAG_LEN * (j + 1)], &expected)
                {
                    count += 1;
                }
                expected.zeroize();
            }
            if count >= group.quorum() { Ok(()) } else { Err(Abort::Quorum) }
        })
    }
}

/// What stays fixed in a session.
pub(crate) struct Session {
    pub group: [u8; 96],
    pub shape: Shape,
    pub terms: Terms,
    pub sid: Digest,
    pub links: Links,
}

impl Session {
    /// Passes if the group is the one on which the session began.
    pub fn on(&self, group: &Group) -> Result<(), Abort> {
        if self.group == group.name() { Ok(()) } else { Err(Abort::List) }
    }
}
