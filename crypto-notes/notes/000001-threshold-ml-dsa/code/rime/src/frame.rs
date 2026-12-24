//! Framed inputs of the hash: a head of 64 bytes, then each part after its length in eight bytes, so that distinct
//! lists of parts never give one input.
use crate::Digest;
use crate::Party;
use crate::fips::Poly;
use crate::hash;
use crate::pack;
use crate::params::Form;
use crate::params::Level;
use crate::params::Row;
use crate::wipe::Wiped;

/// A framed input, which secret parts may enter: the head, then the parts.
pub(crate) struct Framed {
    input: Wiped<Vec<u8>>,
}
impl Framed {
    fn new(form: &[u8], tag: &[u8]) -> Self {
        let mut head = vec![0; 64];
        head[..form.len()].copy_from_slice(form);
        head[form.len()..form.len() + tag.len()].copy_from_slice(tag);
        Self { input: Wiped::new(head) }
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
    /// A party, a set of parties or an index, in two bytes.
    pub(crate) fn word(self, x: u16) -> Self {
        self.part(&x.to_le_bytes())
    }
    /// The first N bytes, for a public output.
    pub(crate) fn public<const N: usize>(self) -> [u8; N] {
        let mut out = [0; N];
        hash::shake256(&self.input.0, &mut out);
        out
    }
    /// The first N bytes, written in place in a holder.
    pub(crate) fn secret<const N: usize>(self) -> Wiped<[u8; N]> {
        let mut out = Wiped::new([0; N]);
        hash::shake256(&self.input.0, &mut out.0[..]);
        #[cfg(test)]
        crate::wipe::noted::hashed(&self.input.0, &out.0[..]);
        out
    }
    /// The first len bytes, written in place in a holder.
    pub(crate) fn stream(self, len: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(vec![0; len]);
        hash::shake256(&self.input.0, &mut out.0);
        #[cfg(test)]
        crate::wipe::noted::hashed(&self.input.0, &out.0);
        out
    }
}

/// HK: the hash of key generation's frame, which all suites share.
pub(crate) fn hk(tag: &[u8]) -> Framed {
    Framed::new(b"rime/keygen/", tag)
}
/// H: the hash of a form of the protocol.
pub(crate) fn h(row: &Row, tag: &[u8]) -> Framed {
    let form: &[u8] = if row.suite.shaped() {
        match (row.form(), row.suite.set()) {
            (Form::Masked, 65) => b"rime/shaped-65/",
            (Form::Masked, _) => b"rime/shaped-87/",
            (_, 65) => b"rime/shaped-flags-65/",
            (_, _) => b"rime/shaped-flags-87/",
        }
    } else {
        match (row.form(), row.suite.set()) {
            (Form::Masked, 65) => b"rime/masked-65/",
            (Form::Masked, _) => b"rime/masked-87/",
            (Form::Flags, 65) => b"rime/flags-65/",
            (Form::Flags, _) => b"rime/flags-87/",
            (Form::Open, _) => b"rime/open-65/",
            (Form::Stamped, _) => b"rime/stamped-87/",
            (Form::Plain, _) => b"rime/plain-87/",
            (Form::Clear, 65) => b"rime/clear-65/",
            (Form::Clear, _) => b"rime/clear-87/",
        }
    };
    Framed::new(form, tag)
}

/// The first counter of F for the parties i and j.
pub(crate) fn pair_number(i: Party, j: Party) -> u32 {
    let (low, high) = if i < j { (i, j) } else { (j, i) };
    (u32::from(low) << 8) | (u32::from(high) << 20)
}
/// The first eight bytes of F at the counters 0 to count - 1, each as an integer.
pub(crate) fn coins(key: &crate::Key, label: &Digest, count: usize) -> Wiped<Vec<u64>> {
    let blocks = hash::f(key, COIN, 0, count, label);
    let mut out = Wiped::new(vec![0; count]);
    for j in 0..count {
        let mut word = [0u8; 8];
        word.copy_from_slice(&blocks.0[j][..8]);
        out.0[j] = u64::from_le_bytes(word);
    }
    #[cfg(test)]
    crate::wipe::noted::bytes(&out.0.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>());
    out
}

/// The purposes of F.
pub(crate) const ID: u8 = 1;
pub(crate) const NONCE: u8 = 2;
pub(crate) const MASK: u8 = 3;
pub(crate) const TAG: u8 = 4;
pub(crate) const COIN: u8 = 5;
pub(crate) const PIECE: u8 = 7;
pub(crate) const SEED: u8 = 8;
pub(crate) const BLUR: u8 = 9;
pub(crate) const ESTIMATE: u8 = 10;

/// tr of FIPS 204.
pub(crate) fn key_hash(pk: &[u8]) -> Digest {
    let mut out = [0; 64];
    hash::shake256(pk, &mut out);
    out
}
/// mu of FIPS 204 in the pure mode, for a context of at most 255 bytes.
pub(crate) fn message_hash(tr: &Digest, ctx: &[u8], msg: &[u8]) -> Digest {
    let mut input = tr.to_vec();
    input.push(0);
    input.push(ctx.len() as u8);
    input.extend_from_slice(ctx);
    input.extend_from_slice(msg);
    let mut out = [0; 64];
    hash::shake256(&input, &mut out);
    out
}
/// c-tilde of FIPS 204.
pub(crate) fn commitment_hash(level: &Level, mu: &Digest, w1: &[Poly]) -> Vec<u8> {
    let mut input = mu.to_vec();
    pack::put(&mut input, w1, 4);
    let mut out = vec![0; level.hash];
    hash::shake256(&input, &mut out);
    out
}
