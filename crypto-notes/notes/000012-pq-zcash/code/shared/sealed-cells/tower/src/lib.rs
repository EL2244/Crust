//! The tower of the sealed-cell design (A.3) and of the standard-parts design (form T): its circuits, its planner and its prover.
pub mod apps;
pub mod bench;
pub mod bind;
pub mod dummy;
pub mod plan;
pub mod pool;
pub mod sample;
pub mod setup;
pub mod trees;
use apps::*;
use base::Dg;
use prover::circuit::{Kdf, Shape};
use std::sync::Arc;
use step::{App, Entry, Params, Registry, Slot, System, IDS};

/// The twelve kinds of step.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind { Wx, Ws, Wp, Wm, Wc, Wa, Dr, Da, Dn, Rel, Top, Seal }
use Kind::*;
pub const KINDS: [Kind; 12] = [Wx, Ws, Wp, Wm, Wc, Wa, Dr, Da, Dn, Rel, Top, Seal];
impl Kind {
    pub fn name(self) -> &'static str { ["wx", "ws", "wp", "wm", "wc", "wa", "dr", "da", "dn", "rel", "top", "seal"][self as usize] }
    /// Pairs of wallet proofs, or children. All but dr lay them out as parallel copies.
    pub fn copies(self) -> usize { [32, 8, 64, 8, 4, 8, 2, 4, 1, 1, 1, 1][self as usize] }
    pub fn wide(self) -> bool { matches!(self, Wx | Ws | Wp | Wm | Wc | Wa) }
    pub fn small(self) -> bool { matches!(self, Dr | Da | Dn) }
    /// Canon steps: the number of values and the length of a climb.
    pub fn canon(self) -> (usize, usize) { match self { Wc => (2048, 22), Wa => (2048, 14), Da => (128, 10), _ => panic!("not a Canon step") } }
    /// Blocks outside the copies.
    fn shared(self) -> usize { [352, 256, 320, 256, 256, 256, 0, 192, 0, 0, 0, 0][self as usize] }
}

/// Ids, ranks and shapes of one design's tower.
#[derive(Clone)]
pub struct Layout {
    pub p: usize, pub a: usize,
    /// the rank at which an authority proof leaves a wallet
    pub a_rank: u64,
    /// the id of wx; the ids up to rel follow
    pub first: usize,
    /// ranks of the inner steps
    pub inner: (u64, u64),
    /// ranks of a release of grade 1 and of grade 2
    pub grades: [u64; 2],
    /// shapes W, D, A and S
    pub shapes: [&'static str; 4],
    pub trapdoor: bool,
    /// the joined variant: a wallet sends one proof, whose root has both lanes, and the first level zips such proofs
    pub joined: bool,
    /// the single-proof variant: one lane, six circuits and one id bit less
    pub single: bool,
    pub pers: &'static str,
}
pub const PINNED: [&str; 4] = ["17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5@60", "13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4@61",
    "12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3@62", "11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4@63"];
/// Form T of the standard-parts design, with no seeded pin.
pub const UNPINNED: [&str; 4] = ["17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,10,42,14@60", "14,106,1,0,0,1,640,7,12,62,20,5,12,30,19@61",
    "12,52,1,1,8,1,420,6,14,40,20,5,13,25,21@62", "11,52,1,0,0,1,512,6,14,36,21,4,13,26,19@63"];
/// A first level over 32 payments with sixteen hash-based checks needs a larger shape W.
pub const W16: &str = "17,106,1,0,0,1,912,7,11,229,17,4,10,91,14,4,10,43,15@60";
/// Its pinned option: the sealed-cell shapes, with a larger W.
pub const PINNED_T: [&str; 4] = ["17,106,1,0,0,1,768,7,11,209,16,4,10,84,15,4,9,30,15/81,1029,4@60", PINNED[1], PINNED[2], PINNED[3]];
impl Layout {
    pub fn sealed() -> Layout { Layout { p: 8, a: 2, a_rank: 21, first: 9, inner: (22, 37), grades: [26, 30], shapes: PINNED, trapdoor: true, joined: false, single: false, pers: "pq test sc reg" } }
    /// Its wx takes 64 proofs, in the larger shapes of the hash-node design.
    pub fn joined() -> Layout {
        let shapes = ["17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,9,31,14/90,1132,5@60", "14,106,1,0,0,1,640,7,12,63,17,5,11,21,16/99,935,5@61",
            "12,52,1,1,8,1,400,6,14,40,19,5,13,16,12/87,709,4@62", "11,52,1,0,0,1,464,6,14,36,19,4,13,16,15/95,805,4@63"];
        Layout { a: authority::JOINED, joined: true, shapes, ..Layout::sealed() }
    }
    pub fn standard(shapes: [&'static str; 4]) -> Layout { Layout { p: 8, a: 9, a_rank: 0, first: 10, inner: (1, 16), grades: [5, 9], shapes, trapdoor: false, joined: false, single: false, pers: "pq test sp reg" } }
    pub fn single() -> Layout { Layout { single: true, trapdoor: true, first: 9, ..Layout::standard(PINNED) } }
    pub fn kinds(&self) -> &'static [Kind] { if self.single { &[Wp, Wm, Wc, Dn, Top, Seal] } else { &KINDS } }
    pub fn id(&self, k: Kind) -> usize {
        match k { Top => 32 >> self.single as usize, Seal => 64 >> self.single as usize, k => self.first + self.kinds().iter().position(|x| *x == k).unwrap_or(IDS) }
    }
    pub fn kind(&self, id: usize) -> Option<Kind> { self.kinds().iter().copied().find(|k| self.id(*k) == id) }
    pub fn top(&self) -> u64 { self.inner.1 + 1 }
    pub fn seal(&self) -> u64 { self.inner.1 + 2 }
    fn ids(&self, f: fn(Kind) -> bool) -> Vec<usize> { self.kinds().iter().copied().filter(|k| f(*k)).map(|k| self.id(k)).collect() }
    /// The tower's rows of the registry.
    pub fn entries(&self) -> Vec<Entry> {
        let exact = |id, rank, bind| Slot { ids: vec![id], least: 0, exact: Some(rank), bind };
        let least = |ids, least| Slot { ids, least, exact: None, bind: false };
        let (p, a) = (exact(self.p, 0, false), exact(self.a, self.a_rank, !self.joined));
        let (w, d) = (least(self.ids(Kind::wide), self.inner.0), least(self.ids(Kind::small), self.inner.0));
        let rel = least(vec![self.id(Rel)], self.grades[0]);
        self.kinds().iter().map(|&k| {
            let canon = || { let (values, climb) = k.canon(); Arc::new(Canon { values, climb }) };
            let (slots, app): (Vec<Slot>, Arc<dyn App>) = match k {
                Wx | Ws if self.joined => (vec![a.clone()], Arc::new(Zip)),
                Dr if self.joined => (vec![a.clone(), a.clone()], Arc::new(Zip)),
                Wx | Ws => (vec![p.clone(), a.clone()], Arc::new(First { authority: true })),
                Dr => (vec![p.clone(), a.clone(), p.clone(), a.clone()], Arc::new(First { authority: true })),
                Wp => (vec![p.clone()], Arc::new(First { authority: false })),
                Wm => (vec![w.clone()], Arc::new(Zip)),
                Wc => (vec![w.clone()], canon()),
                Wa | Da => (vec![rel.clone()], canon()),
                Dn => (vec![w.clone()], Arc::new(Pass)),
                Rel | Top => (vec![d.clone()], Arc::new(Pass)),
                Seal => (vec![exact(self.id(Top), self.top(), false)], Arc::new(Pass)),
            };
            let (shape, band) = match k {
                Rel => (2, (self.grades[0], self.grades[1])), Top => (2, (self.top(), self.top())), Seal => (3, (self.seal(), self.seal())),
                k => (k.small() as usize, self.inner),
            };
            let (hiding, copies) = (shape == 2, match k { Dr => 1, Wx if self.joined => 64, k => k.copies() });
            Entry { id: self.id(k), name: k.name(), shape: Shape::parse(self.shapes[shape]), band, slots, copies, shared: k.shared() + copies - k.copies().min(copies),
                ib: Some(5 + (k == Seal) as usize - self.single as usize), padded: hiding, trapdoor: hiding && self.trapdoor, app, region: None }
        }).collect()
    }
    /// The registry of the wallet circuits and the tower, with the assertions of set-up.
    pub fn registry(&self, wallet: Vec<Entry>, system: System) -> Registry { self.load(wallet, system, &[]) }
    /// The registry of a wallet or a relay, which takes the digests of the tower's circuits as stored values.
    pub fn load(&self, wallet: Vec<Entry>, system: System, stored: &[(usize, Dg)]) -> Registry {
        let mut r = Registry::partial(Params { kdf: Kdf::Tagged(1), cyclic: false, system, pers: self.pers }, [wallet, self.entries()].concat(), stored);
        r.hashes = self.hashes();
        if !self.single { setup::assert_table(&r, self); }
        r
    }
    /// The standard-parts design, which has no trapdoor, draws the prover's randomness from BLAKE2b.
    pub fn hashes(&self) -> Option<step::Hashes> { (!self.trapdoor).then_some(proving::coins::STANDARD) }
    pub fn digests(&self, r: &Registry) -> Vec<(usize, Dg)> { self.kinds().iter().map(|&k| (self.id(k), r.digest[self.id(k)])).collect() }
}
/// The pinned shape of A at three checks.
pub const A_PINNED: &str = "12,52,1,1,8,1,416,6,13,47,19,5,12,17,19/79,673,4@71";
/// A design by name, with its wallet circuits: standard, pinned (form T's option), deep (the sealed-cell design at d = 24), or else the sealed-cell design.
pub fn design(name: &str) -> (Layout, Vec<Entry>) {
    match name {
        "standard" => (Layout::standard(UNPINNED), sample::standard_wallet(dummy::P_UNPINNED, 3, mldsa::SHAPES[2]).0),
        "pinned" => (Layout::standard(PINNED_T), sample::standard_wallet(dummy::P_PINNED, 3, A_PINNED).0),
        "deep" => (Layout::sealed(), authority::Wallet::new(24, values::signature::Scheme::Ap).entries()),
        _ => (Layout::sealed(), authority::Wallet::new(15, values::signature::Scheme::Ap).entries()),
    }
}
