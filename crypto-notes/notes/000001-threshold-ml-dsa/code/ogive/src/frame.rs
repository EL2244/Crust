//! Framed inputs of the hash: a head of 64 bytes, then each part after its length in eight bytes, so that distinct
//! lists of parts never give one input. F is Rime's keyed function.
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::params::Form;
use crate::wipe::Wiped;
use mldsa::Stream;
use mldsa::Xof;

/// The purposes of F.
pub(crate) const ID: u8 = 1;
pub(crate) const TAG: u8 = 4;
pub(crate) const PIECE: u8 = 7;
pub(crate) const POOL: u8 = 17;
pub(crate) const GATE: u8 = 18;
pub(crate) const SEAL: u8 = 19;
pub(crate) const LINK: u8 = 20;

/// A framed input, which secret parts may enter. The sponge is wiped when it is dropped.
pub(crate) struct Framed {
    sponge: Xof,
}
impl Framed {
    fn new(form: &[u8], tag: &[u8]) -> Self {
        let mut head = [0; 64];
        head[..form.len()].copy_from_slice(form);
        head[form.len()..form.len() + tag.len()].copy_from_slice(tag);
        Self { sponge: Xof::shake256().with(&head) }
    }
    /// Appends a part.
    pub(crate) fn part(mut self, x: &[u8]) -> Self {
        self.sponge.absorb(&(x.len() as u64).to_le_bytes());
        self.sponge.absorb(x);
        self
    }
    /// A party, a set of parties or an index, in two bytes.
    pub(crate) fn word(self, x: u16) -> Self {
        self.part(&x.to_le_bytes())
    }
    /// The output, to be read in turn.
    pub(crate) fn open(self) -> Stream {
        self.sponge.finish()
    }
    /// The first N bytes, for a public output.
    pub(crate) fn public<const N: usize>(self) -> [u8; N] {
        let mut out = [0; N];
        self.open().squeeze(&mut out);
        out
    }
    /// The first N bytes, written in place in a holder.
    pub(crate) fn secret<const N: usize>(self) -> Wiped<[u8; N]> {
        let mut out = Wiped::new([0; N]);
        self.open().squeeze(&mut out.0[..]);
        out
    }
    /// The first len bytes, written in place in a holder.
    pub(crate) fn stream(self, len: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(vec![0; len]);
        self.open().squeeze(&mut out.0);
        out
    }
}

/// HK: the hash of key generation's frame, which all forms of Rime share.
pub(crate) fn hk(tag: &[u8]) -> Framed {
    Framed::new(b"rime/keygen/", tag)
}
/// H: the hash of a form.
pub(crate) fn h(form: Form, tag: &[u8]) -> Framed {
    let head: &[u8] = match form {
        Form::Three => b"ogive/three/",
        Form::Pairs => b"ogive/pairs/",
        Form::Slots => b"ogive/slots/",
    };
    Framed::new(head, tag)
}
/// The first N bytes of F(key, purpose, counter, label), for N up to 136.
pub(crate) fn f<const N: usize>(key: &Key, purpose: u8, counter: u32, label: &Digest) -> Wiped<[u8; N]> {
    let mut block = Wiped::new(vec![[0u8; 136]; 1]);
    rime::parts::f(key, purpose, counter, label, &mut block.0);
    crate::wipe::cut(&block.0[0], 0)
}
/// The first counter of F for the parties i and j.
pub(crate) fn pair_number(i: Party, j: Party) -> u32 {
    (u32::from(i.min(j)) << 8) + (u32::from(i.max(j)) << 20)
}
