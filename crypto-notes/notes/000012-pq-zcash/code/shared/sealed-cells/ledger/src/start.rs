//! The tests that a node runs before it checks or makes a proof, against the values of its release.
use crate::{backend::*, proofs::*, scheme::Root, world::Setup};
use base::{bytes, need, words, Dg};

/// What a release stores for one branch: reg, the digest of one key, objects with their roots, seals whose proof verifies
/// and whose accumulator is false, and, in form 1, the format head and a seal on one payment.
#[derive(Clone, Default)]
pub struct Release { pub reg: Dg, pub kd: Dg, pub objects: Vec<(Kind, Dg, Vec<u8>)>, pub refused: Vec<(Dg, Vec<u8>)>,
    pub head: Dg, pub lists: [Dg; 2], pub seal: Vec<u8> }
const KINDS: [Kind; 3] = [Kind::Value, Kind::Authority, Kind::Seal];

macro_rules! files { ($($n:literal),*) => { [$(($n, include_bytes!(concat!("../release/", $n)) as &[u8])),*] } }
const FILES: [(&str, &[u8]); 9] = files!("sealed", "sealed19", "standard-0", "standard-1.5c01", "standard-1.5c02", "standard-T",
    "variant4-T", "variant8-T", "variant16-T");

impl Release {
    /// reg, kd, then kind (1; 3 if refused), root, length (4) and bytes of each object
    pub fn proofs(&self) -> Vec<u8> {
        let object = |k: usize, root: &Dg, b: &[u8]| [&[k as u8][..], &bytes(root), &(b.len() as u32).to_le_bytes(), b].concat();
        let good = self.objects.iter().flat_map(|o| object(KINDS.iter().position(|x| *x == o.0).unwrap(), &o.1, &o.2));
        [bytes(&self.reg), bytes(&self.kd), good.chain(self.refused.iter().flat_map(|o| object(3, &o.0, &o.1))).collect()].concat()
    }
    /// head, the two facts, seal
    pub fn one_layer(&self) -> Vec<u8> { [bytes(&[self.head, self.lists[0], self.lists[1]].concat()), self.seal.clone()].concat() }
    /// Form 1 has the wallet circuits of form 0, and a tag for each branch.
    pub fn stored(name: &str, branch: u32) -> Option<Release> {
        let file = |n: &str| FILES.iter().find(|f| f.0 == n).map(|f| f.1);
        let dg = |b: &[u8], i: usize| -> Option<Dg> { words(b.get(i..i + 32)?).try_into().ok() };
        let b = file(&name.replace("-1", "-0"))?;
        let (mut r, mut at) = (Release { reg: dg(b, 0)?, kd: dg(b, 32)?, ..Default::default() }, 64);
        while at < b.len() {
            let n = u32::from_le_bytes(b.get(at + 33..at + 37)?.try_into().ok()?) as usize;
            let (root, o) = (dg(b, at + 1)?, b.get(at + 37..at + 37 + n)?.to_vec());
            match KINDS.get(b[at] as usize) { Some(k) => r.objects.push((*k, root, o)), None => r.refused.push((root, o)) }
            at += 37 + n;
        }
        if name.ends_with("-1") {
            let b = file(&format!("{name}.{branch:x}"))?;
            (r.head, r.lists, r.seal) = (dg(b, 0)?, [dg(b, 32)?, dg(b, 64)?], b[96..].to_vec());
        }
        Some(r)
    }
}

/// The digest of the key that a fixed seed gives.
pub fn known_key(s: &Setup) -> Dg { s.scheme.kd(&Root { suite: s.design.suite(), seed: &[1, 2, 3, 4], path: b"start", tv: &[5, 6, 7, 8] }) }

/// Err names the tests that fail.
pub fn start(s: &Setup, x: &Release) -> Result<(), Vec<&'static str>> {
    base::failed();
    let (p, r) = (&*s.proofs, &s.proofs.r);
    let run = || {
        let vectors: Vec<_> = x.objects.iter().map(|o| (o.2.clone(), o.1)).collect();
        if !tower::setup::start(r, &p.layout, &x.reg, &vectors) || !need("start.key", known_key(s) == x.kd) { return false; }
        let objects: Option<Vec<_>> = x.objects.iter().map(|o| p.decode(o.0, &o.1, &o.2)).collect();
        let refused = |o: &(Dg, Vec<u8>)| p.decode(Kind::Seal, &o.0, &o.1).is_some_and(|a| r.verify(&a) && !r.check(&a) && r.check_keep(&a).is_none());
        objects.is_some_and(|o| proving::startup::start(r, &o)) && need("start.decide", x.refused.iter().all(refused)) && match &p.sealer {
            Sealer::Lists(l) => {
                let [d, a] = x.lists.map(|f| [f]);
                let flipped = |i: usize| { let mut b = x.seal.clone(); b[(x.seal.len() - 1) * i / 15] ^= 1; b };
                need("start.programs", l.start()) && need("start.head", l.head() == x.head)
                    && need("start.seal.accept", l.check(&d, &a, &x.seal))
                    && need("start.seal.refuse", !l.check(&a, &d, &x.seal) && (0..16).all(|i| !l.check(&d, &a, &flipped(i))))
            }
            _ => true,
        }
    };
    let ok = run();
    let failed: Vec<_> = base::failed().into_iter().filter(|n| n.starts_with("start.")).collect();
    if ok { Ok(()) } else { Err(failed) }
}
