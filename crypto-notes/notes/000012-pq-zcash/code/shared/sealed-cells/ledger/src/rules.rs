//! Constants of the chain, and what a branch fixes.
use crate::proofs::Verifier;
use std::sync::Arc;

pub type E = &'static str;
pub const WINDOW: i64 = 64;
pub const RIPE: i64 = 11;
pub const FINAL: u64 = 128;
pub const PIN: [u64; 3] = [32, 1216, 8192];
pub const GENESIS: u64 = 8192;
pub const MAX_WEIGHT: u64 = 80;
pub const BARE_ALLOWANCE: u64 = 80;
pub const MAX_MINTS: usize = 16;
pub const MAX_E: u8 = 5;
/// The transparent block limit of the stub, in bytes.
pub const X_BYTES: usize = 2_000_000;

/// A named check: returns its name as the error unless it holds or is deleted.
#[macro_export]
macro_rules! req { ($name:literal, $ok:expr) => { if !base::need($name, $ok) { return Err($name); } } }

/// The three rule sets on this code.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Design {
    /// The sealed-cell design: the preimage-proof signature under a recursive authority proof.
    Sealed,
    /// The standard-parts design: ML-DSA-87 under a flat proof with r checks.
    Standard,
    /// Its hash-based variant: the preimage-proof signature under a flat proof with r checks.
    FlatHash,
}
impl Design {
    pub fn flat(self) -> bool { self != Design::Sealed }
    pub fn suite(self) -> values::Suite { if self.flat() { values::Suite::Standard } else { values::Suite::Sealed } }
    pub fn alg(self) -> u64 { match self { Design::Standard => 2, _ => values::ALG_AP } }
}
/// What evidence a block may carry besides bare proofs.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Form { Bare, OneLayer, Tower }

/// A key version: its byte, its text, and the largest threshold that the text allows.
#[derive(Clone, Debug)]
pub struct KeyVersion { pub ver: u8, pub text: String, pub rv: usize }

#[derive(Clone)]
pub struct Branch {
    pub id: u32, pub start: u64,
    /// fee unit, depth of a block's tree, cap on a block's weight
    pub be: u64, pub d: usize, pub bw: u64,
    /// weight of the authority proof; signature checks of a flat one
    pub wa: u64, pub r: usize,
    pub form: Form, pub seals: usize,
    pub payable: Vec<u8>,
    /// the KEM's ciphertext length and id
    pub ct: usize, pub dk: [u8; 32],
    pub verifier: Arc<dyn Verifier>,
}
impl Branch {
    pub fn weight(&self, c: usize, nx: u64) -> u64 { 2 * c as u64 + self.wa + nx }
    /// The weight that the one-layer seals of a block can always hold.
    pub fn capacity(&self) -> u64 {
        let [n0, n1] = self.verifier.lanes().map(|n| n as u64);
        self.seals as u64 * (2 * (n0 - 32)).min((2 + self.wa) * n1)
    }
    pub fn depth(&self) -> usize { self.d + crate::tree::UPPER }
}

pub struct Rules { pub design: Design, pub versions: Vec<KeyVersion>, pub branches: Vec<Branch>, pub issuance: u64 }
impl Rules {
    pub fn at(&self, height: u64) -> &Branch { self.branches.iter().rev().find(|b| b.start <= height).unwrap() }
    pub fn by_id(&self, id: u32) -> Option<&Branch> { self.branches.iter().find(|b| b.id == id) }
    /// The last height of a branch.
    pub fn last(&self, id: u32) -> u64 {
        let i = self.branches.iter().position(|b| b.id == id);
        i.and_then(|i| self.branches.get(i + 1)).map_or(u64::MAX, |b| b.start - 1)
    }
    pub fn version(&self, ver: u8) -> Option<&KeyVersion> { self.versions.iter().find(|v| v.ver == ver) }
    /// tv: the hash of a version's text.
    pub fn tv(&self, ver: u8) -> Option<base::Dg> { Some(self.design.suite().h2("ver", &[self.version(ver)?.text.as_bytes()])) }
    /// tv, if the branch lists the version as payable.
    pub fn payable(&self, br: &Branch, ver: u8) -> Option<base::Dg> { self.tv(ver).filter(|_| br.payable.contains(&ver)) }
    /// What set-up asserts of the table of branches.
    pub fn check(&self) {
        for (i, b) in self.branches.iter().enumerate() {
            assert!(b.id != 0 && b.start % 64 == 0 && b.be >= 1 && b.bw >= MAX_WEIGHT && b.seals <= 255);
            assert!(self.branches[..i].iter().all(|a| a.id != b.id && a.start < b.start && a.d <= b.d));
            assert!(b.payable.iter().all(|v| self.version(*v).is_some()));
            if self.design.flat() {
                let ever = self.branches[..=i].iter().flat_map(|a| &a.payable);
                assert!(b.wa <= 16 && ever.into_iter().all(|v| self.version(*v).unwrap().rv <= b.r));
                assert!(b.form != Form::Tower || b.seals == 2);
                assert!(b.form != Form::OneLayer || b.bw <= b.capacity() && b.bw >= MAX_WEIGHT + 256);
            } else { assert!(b.wa == 3 && b.seals == 2 && b.form == Form::Tower); }
        }
        assert!(self.branches[0].start == 0);
    }
}
