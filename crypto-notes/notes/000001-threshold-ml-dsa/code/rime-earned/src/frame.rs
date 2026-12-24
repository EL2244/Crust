//! Framed inputs of the hashes: each part follows its length in eight bytes, so that distinct lists of parts never give
//! one input. HK and HR start with a head of 64 bytes, and H takes its label as customization string.
use crate::Digest;
use crate::hash;
use crate::wipe::Wiped;
use mldsa::Set;

/// The purposes of F.
pub(crate) const ID: u8 = 1;
pub(crate) const PIECE: u8 = 7;
pub(crate) const TOKEN: u8 = 15;
pub(crate) const CHECK: u8 = 16;
pub(crate) const TAGS: u8 = 17;
pub(crate) const MASKS: u8 = 18;
pub(crate) const AGAIN: u8 = 19;
/// The uses of a token's streams.
pub(crate) const FIRST: u8 = 1;
pub(crate) const COARSE: u8 = 2;
pub(crate) const FINE: u8 = 3;
pub(crate) const COIN: u8 = 4;

/// A framed input, which secret parts may enter. The label is empty for HK and HR.
pub(crate) struct Framed {
    label: Vec<u8>,
    input: Wiped<Vec<u8>>,
}
impl Framed {
    fn headed(form: &[u8], tag: &[u8]) -> Self {
        let mut head = vec![0; 64];
        head[..form.len()].copy_from_slice(form);
        head[form.len()..form.len() + tag.len()].copy_from_slice(tag);
        Self { label: Vec::new(), input: Wiped::new(head) }
    }
    /// Appends a part. The input grows into new room, and the old room is wiped first.
    pub(crate) fn part(mut self, x: &[u8]) -> Self {
        let mut grown = Wiped::new(Vec::with_capacity(self.input.0.len() + 8 + x.len()));
        grown.0.extend_from_slice(&self.input.0);
        grown.0.extend_from_slice(&(x.len() as u64).to_le_bytes());
        grown.0.extend_from_slice(x);
        self.input = grown;
        self
    }
    /// A party or an index, in two bytes.
    pub(crate) fn word(self, x: u16) -> Self {
        self.part(&x.to_le_bytes())
    }
    fn squeeze(&self, out: &mut [u8]) {
        if self.label.is_empty() {
            hash::shake256(&self.input.0, out);
        } else {
            hash::labelled(&self.label, &self.input.0, out);
        }
    }
    /// The first N bytes, for a public output.
    pub(crate) fn public<const N: usize>(self) -> [u8; N] {
        let mut out = [0; N];
        self.squeeze(&mut out);
        out
    }
    /// The first N bytes, written in place in a holder.
    pub(crate) fn secret<const N: usize>(self) -> Wiped<[u8; N]> {
        let mut out = Wiped::new([0; N]);
        self.squeeze(&mut out.0[..]);
        out
    }
    /// The first len bytes, written in place in a holder.
    pub(crate) fn stream(self, len: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(vec![0; len]);
        self.squeeze(&mut out.0);
        out
    }
}

/// HK: the hash of key generation's frame, which all forms of Rime share.
pub(crate) fn hk(tag: &[u8]) -> Framed {
    Framed::headed(b"rime/keygen/", tag)
}
/// HR: Rime's hash at the form of a fixed set in this format, for key generation.
pub(crate) fn hr(set: Set, tag: &[u8]) -> Framed {
    Framed::headed(if set == Set::MlDsa65 { b"rime/earned-65/" } else { b"rime/earned-87/" }, tag)
}
/// H: the hash of signing.
pub(crate) fn h(tag: &[u8]) -> Framed {
    let mut label = b"rime-earned/".to_vec();
    label.extend_from_slice(tag);
    Framed { label, input: Wiped::new(Vec::new()) }
}
/// Bytes: the stream of a token for a use, an attempt, a draw and a row.
pub(crate) fn bytes(tk: &Digest, purpose: u8, j: u16, draw: u16, row: u8, len: usize) -> Wiped<Vec<u8>> {
    h(b"draw").part(tk).part(&[purpose]).word(j).word(draw).part(&[row]).stream(len)
}
