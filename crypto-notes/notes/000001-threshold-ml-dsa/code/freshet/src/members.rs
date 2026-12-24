//! The identity keys, the strings that they sign, and lists of signatures.
//!
//! Member i signs the frame, the number i - 1 in four bytes and a body, under the empty context. A body begins with
//! its kind, which continues the kinds of lists of votes. A list is N in two bytes, a bitmap (member i is bit (i - 1) mod 8 of byte (i - 1) / 8) and the signatures.
use crate::setting::Setting;
use crate::{Abort, Digest, PK_LEN, SIG_LEN, label};
use mldsa::Set;

/// The kind of a notarize vote in a locked view.
pub const LOCKED: u8 = 12;
/// The kind of a vouch for a table and its keys.
pub const VOUCH: u8 = 13;
/// The kind of a call to end a session.
pub const RETIRE: u8 = 14;
/// The kind of a join.
pub const JOIN: u8 = 15;

/// The bytes that stand before the number of the signer. They name the application.
pub type Frame = [u8; 61];

/// The keys of ML-DSA-65 with which the parties sign, and the bytes that stand before each body.
pub struct Members {
    frame: Frame,
    keys: Vec<u8>,
    /// The hash of frame and keys.
    pub(crate) hash: Digest,
}

fn same(keys: &[u8], i: usize, j: usize) -> bool {
    keys[PK_LEN * i..PK_LEN * (i + 1)] == keys[PK_LEN * j..PK_LEN * (j + 1)]
}

fn repeats(keys: &[u8], i: usize) -> bool {
    let mut found = false;
    for j in 0..i {
        if same(keys, i, j) {
            found = true;
        }
    }
    found
}

impl Members {
    /// Takes N different keys, one after the other.
    pub fn new(setting: &Setting, frame: &Frame, keys: &[u8]) -> Result<Members, Abort> {
        if keys.len() != PK_LEN * setting.n {
            return Err(Abort::Malformed);
        }
        let members =
            Members { frame: *frame, keys: keys.to_vec(), hash: label::members(setting.n, keys, frame) };
        if members.distinct() { Ok(members) } else { Err(Abort::Members) }
    }

    fn distinct(&self) -> bool {
        let mut good = true;
        for i in 0..self.keys.len() / PK_LEN {
            if repeats(&self.keys, i) {
                good = false;
            }
        }
        good
    }

    /// Whether the setting is that of these members.
    pub fn fit(&self, setting: &Setting) -> bool {
        self.keys.len() == PK_LEN * setting.n
    }

    /// What member i signs for this body.
    pub fn message(&self, i: usize, body: &[u8]) -> Vec<u8> {
        let mut out = self.frame.to_vec();
        out.extend_from_slice(&(i as u32).wrapping_sub(1).to_be_bytes());
        out.extend_from_slice(body);
        out
    }

    /// Whether member i signed the body.
    pub fn verify(&self, i: usize, body: &[u8], signature: &[u8]) -> bool {
        if i == 0 || i > self.keys.len() / PK_LEN {
            return false;
        }
        let key = &self.keys[PK_LEN * (i - 1)..PK_LEN * i];
        nilas::ext::verify(Set::MlDsa65, key, &[], &self.message(i, body), signature)
    }

    /// Whether the list holds signatures of exactly count members on one body, and count is above f.
    pub fn check(&self, setting: &Setting, body: &[u8], count: usize, list: &[u8]) -> bool {
        if !self.fit(setting) {
            return false;
        }
        let who = match signers(setting, count, list) {
            Some(who) => who,
            None => return false,
        };
        let mut good = count > setting.f;
        for j in 0..count {
            good = good && self.verify(who[j], body, signature(setting, list, j));
        }
        good
    }
}

/// The signers in rising order, if this is a list of exactly count signatures.
pub fn signers(setting: &Setting, count: usize, list: &[u8]) -> Option<Vec<usize>> {
    let n = setting.n;
    if count > n || list.len() != setting.list_len(count) || list[0] != 0 || list[1] as usize != n {
        return None;
    }
    let mut who = Vec::new();
    for i in 0..8 * ((n + 7) / 8) {
        if (list[2 + i / 8] >> (i % 8)) & 1 == 1 {
            who.push(i + 1);
        }
    }
    if who.len() == count && (count == 0 || who[count - 1] <= n) { Some(who) } else { None }
}

/// The signature at place j of a list whose length was tested.
pub fn signature<'a>(setting: &Setting, list: &'a [u8], j: usize) -> &'a [u8] {
    &list[setting.list_len(j)..setting.list_len(j) + SIG_LEN]
}

/// The bytes of a list before its signatures, for signers from 1 to N.
pub fn head(setting: &Setting, who: &[usize]) -> Vec<u8> {
    let mut out = vec![0; setting.list_len(0)];
    out[1] = setting.n as u8;
    for j in 0..who.len() {
        out[2 + (who[j] - 1) / 8] |= 1 << ((who[j] - 1) % 8);
    }
    out
}

/// The body of a call to end the session of this table.
pub fn retirement(tab: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(RETIRE);
    out.extend_from_slice(tab);
    out
}
