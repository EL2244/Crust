//! The KEM slot of the sealed-cell design (A.6, Appendix D) and of the standard-parts design (Appendix D).
//!
//! `Kem` is the slot. `Mk`, `Mks`, `L34` and `D87` fill it in the first design, `Ks` in the second,
//! and `Toy` is an insecure stand-in for fast tests.
pub mod d87;
pub mod hash;
pub mod keccak;
pub mod ks;
pub mod l34;
pub mod mk;
pub mod mlkem;
#[cfg(feature = "note3")]
pub mod note3;
pub mod pad;
pub mod selftest;
pub mod toy;

pub use base::{Dg, Z};
pub use d87::D87;
pub use ks::{Ks, KsPlain};
pub use l34::L34;
pub use mk::{Mk, Mks};
pub use selftest::ready;
pub use toy::Toy;

/// A diversifier.
pub type Div = [u8; 16];
/// The payer's seed, or the note seed that KS derives from it.
pub type Seed = [u8; 32];

/// A diversified labeled KEM. `dt` is the detection key, `ad` the label and `sg` the address tag.
pub trait Kem {
    const NAME: &'static str;
    /// The instance's byte in an address.
    const BYTE: u8;
    const EK: usize;
    const CT: usize;
    /// Whether the payee learns the payer's seed, so that Credit and a payee's proof of delivery exist.
    const REENCRYPTS: bool = true;
    /// Everything that `dt` determines, expanded once.
    type Key: Send + Sync;

    /// The DK id.
    fn id() -> &'static [u8; 32];
    fn key(dt: &Dg) -> Self::Key;
    /// sg = F(dt; sg, id, d).
    fn tag(key: &Self::Key, d: &Div) -> Dg;
    /// Addr: the encapsulation key of the address with diversifier `d`.
    fn addr(key: &Self::Key, d: &Div) -> Vec<u8>;
    /// The KEM's part of the test that an address is payable.
    fn accepts(ek: &[u8]) -> bool;
    /// Cuts 32 uniform bytes to a canonical seed.
    fn seed(x: Seed) -> Seed { x }
    fn canonical(mu: &Seed) -> bool { Self::seed(*mu) == *mu }
    /// Enc. Panics unless `accepts(ek)` and `canonical(mu)`.
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8>;
    /// What the payee's Dec recovers from an encryption of `mu`: `mu` itself, or the note seed in KS.
    fn note_seed(mu: &Seed, _ad: &Dg) -> Seed { *mu }
    /// Lab, from the note seed and the last 16 bytes of the ciphertext.
    fn lab(n: &Seed, dx: &[u8; 16], ad: &Dg) -> Div;
    /// The note key, from the note seed.
    fn note_key(n: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg;
    /// Dec.
    fn dec(key: &Self::Key, ct: &[u8], ad: &Dg) -> Decrypted;
    /// Fill, from 32 bytes of secret randomness.
    fn fill(r: &Dg) -> Vec<u8>;
    /// Run once per process by `ready`, which key generation, Addr, the test of a key, Enc and Fill call first.
    fn self_test() -> bool { true }
}

/// The output of Dec. On a rejection `ok` is false and the pair is zero; the caller runs Open on it all the same.
/// Only KS can accept at several scopes, and `more` then holds the later ones.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Decrypted {
    pub ok: bool,
    pub d: Div,
    pub n: Seed,
    pub more: Vec<(Div, Seed)>,
}

impl Decrypted {
    /// The verdict, with the pair zeroed on a rejection.
    pub fn masked(ok: bool, d: &Div, n: &Seed) -> Decrypted {
        let m = hash::mask8(ok | !base::on("dk.zero"));
        Decrypted { ok, d: d.map(|x| x & m), n: n.map(|x| x & m), more: vec![] }
    }
    /// Every accepted pair (d, note seed), least scope first.
    pub fn all(&self) -> Vec<(Div, Seed)> {
        self.ok.then_some((self.d, self.n)).into_iter().chain(self.more.iter().copied()).collect()
    }
}

/// The last 16 bytes of a ciphertext, which are all that Lab reads.
pub fn dx(ct: &[u8]) -> &[u8; 16] { ct[ct.len() - 16..].try_into().unwrap() }
/// The rest.
pub fn bulk(ct: &[u8]) -> &[u8] { &ct[..ct.len() - 16] }
