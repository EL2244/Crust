//! What the tests share: the steps of a test chain, tables, plain evaluation of constraints, and wired challenges.
use circuits::host::{setting, System};
use ledger::{scenario, stamp, witness::Witness};
use prover::block::{narrow, trace16, RW};
use prover::field::{omega, F};
use prover::hash::{blake2b_512, Dg, Stream};
use prover::matrix::{Circuit, Table};
use prover::node::{App, Frames, Inputs, Object, Provers, Strings};
use prover::{shape::Shape, wide::triple};
use std::{cell::Cell, collections::HashMap, rc::Rc};

/// Pseudorandom words from a fixed seed, so that runs repeat.
pub struct Rng(pub [u64; 8]);
impl Rng {
    pub fn new(a: u64, b: u64) -> Rng {
        Rng([a, b, 0, 0, 0, 0, 0, 0])
    }
    pub fn words(&mut self, n: usize) -> Vec<u64> {
        self.0[7] += 1;
        Stream::new(&self.0, "test", n).words()
    }
    pub fn word(&mut self) -> u64 {
        self.words(1)[0]
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.word() % n as u64) as usize
    }
    pub fn digest(&mut self) -> Dg {
        self.words(4).try_into().unwrap()
    }
    pub fn strings(&mut self) -> Strings {
        Strings { hw: self.digest(), code: self.digest(), os: [self.digest(), self.digest()] }
    }
}

/// One step of the test chain.
#[derive(Clone)]
pub struct Step {
    pub id: u64,
    pub children: Vec<Object>,
    pub wit: Witness,
    pub object: Object,
}
impl Step {
    pub fn kids(&self) -> Vec<&Object> {
        self.children.iter().collect()
    }
}
/// A prover that keeps its steps.
pub struct Recorder<'a>(pub &'a System, pub Vec<Step>, pub Rng);
impl stamp::Prover for Recorder<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (id, strings) = (wit.id as u64, self.2.strings());
        let object =
            self.0.proofs.step(id, children, &self.0.relations.filling(wit), &strings).expect("an honest step");
        self.1.push(Step {
            id,
            children: children.iter().map(|a| (*a).clone()).collect(),
            wit: wit.clone(),
            object: object.clone(),
        });
        object
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
/// The circuits, and all steps of the ledger's scenario.
pub struct Chain {
    pub sys: System,
    pub steps: Vec<Step>,
    pub circuits: HashMap<u64, Circuit>,
}
impl Chain {
    /// tau replaces the constant of the trapdoor branch; wide payments go through the wide circuits.
    pub fn new(dir: &str, tau: Option<[u64; 8]>, wide: usize) -> Chain {
        let (net, mut frames) = setting(dir);
        frames.consts.tau = tau.unwrap_or(frames.consts.tau);
        let circuits = frames
            .specs
            .iter()
            .map(|s| (s.id, Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).unwrap()))
            .collect();
        let mut sys = System::load(&net, dir, frames);
        sys.relations.salt = Some([1; 4]);
        let (mut h, mut lane) =
            (stamp::Host::new(&net, Recorder(&sys, vec![], Rng::new(1, 0))), scenario::ToyLane(ledger::Rng::seeded(2)));
        scenario::run(&mut h, &mut lane, wide, 2);
        let steps = std::mem::take(&mut h.prover.1);
        drop(h);
        Chain { sys, steps, circuits }
    }
    pub fn frames(&self) -> &Frames {
        &self.sys.proofs.frames
    }
    pub fn key(&self) -> Dg {
        self.sys.proofs.key
    }
    pub fn ids(&self, masked: bool) -> Vec<u64> {
        self.frames().specs.iter().filter(|s| s.shape.zk || !masked).map(|s| s.id).collect()
    }
    pub fn name(&self, id: u64) -> &'static str {
        self.frames().spec(id).name
    }
    pub fn shape(&self, id: u64) -> &Shape {
        &self.frames().spec(id).shape
    }
    /// The first n steps of circuit id.
    pub fn of(&self, id: u64, n: usize) -> Vec<&Step> {
        self.steps.iter().filter(|s| s.id == id).take(n).collect()
    }
    /// Fold draws for circuit id.
    pub fn draws(&self, id: u64, rng: &mut Rng) -> Vec<u64> {
        rng.words(self.frames().dims(self.frames().spec(id).iota).coins())
    }
    /// The table of a step under these fold draws, the object without its proof, and whether the tests on values
    /// passed.
    pub fn table(&self, s: &Step, app: &dyn App, coins: &[u64], trapdoor: Option<(Dg, Dg)>) -> (Table, Object, bool) {
        let inp = Inputs { key: self.key(), children: &s.kids(), root: s.wit.out, trapdoor, coins };
        let (mut c, ports, a) = self.frames().witness(s.id, &inp, &mut *self.sys.proofs.oracle());
        app.fill(&mut c, &ports);
        let ok = c.ok;
        (c.finish(s.id).0, a, ok)
    }
}

/// The filler, run on all blocks outside the zone.
pub fn filled(sh: &Shape, t: &Table) -> Table {
    if sh.wide() {
        let stride = t.off + t.stride;
        let mut w: Vec<u64> = t.w.chunks(t.stride).flat_map(|b| [&vec![0; t.off], b].concat()).collect();
        w.chunks_mut(stride).for_each(triple::fill);
        return Table { w, stride, off: 0 };
    }
    let (mut t, mut o) = (t.clone(), vec![0; 32 * RW]);
    let (st, a) = (t.stride, sh.zb() * t.stride);
    t.w[a..].chunks_mut(16 * st).take((sh.cap() - sh.zb()).div_ceil(16)).for_each(|w| trace16(w, st, &mut o));
    t
}
/// The number of blocks, of stride st, that fail a bit constraint. The matrices are applied to 64 blocks at a time.
pub fn bit_failures(w: &[u64], st: usize, wide: bool) -> usize {
    let (m, mut bad) = (narrow(), 0);
    for g in w.chunks(64 * st) {
        let mut z = vec![0u64; 1 << 14];
        for (l, b) in g.chunks(st).enumerate() {
            for (j, x) in b.iter().enumerate() {
                (0..64).for_each(|i| z[256 * i + j] |= (x >> i & 1) << l);
            }
        }
        let row = |k: usize, r: usize| m.row(k, r).iter().fold(0, |s, &y| s ^ z[y as usize]);
        let [a, b, c] = if wide {
            triple::apply(|y| z[y], |a, b| a ^ b)
        } else {
            [0, 1, 2].map(|k| (0..1 << 14).map(|r| row(k, r)).collect())
        };
        bad += (0..1 << 14).fold(0, |s, r| s | a[r] & b[r] ^ c[r]).count_ones() as usize;
    }
    bad
}
/// Failing rows of the matrices M_s and failing blocks, after filling.
pub fn failures(c: &Circuit, t: &Table) -> usize {
    let t = filled(&c.sh, t);
    c.failures(&t).len() + bit_failures(&t.w[c.sh.zb() * t.stride..c.sh.cap() * t.stride], t.stride, c.sh.wide())
}
/// f on each item, on all cores, with results in order.
pub fn par<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let n = std::thread::available_parallelism().map_or(1, |n| n.get());
    let work = || {
        let take = || Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|i| *i < items.len());
        std::iter::from_fn(take).map(|i| (i, f(&items[i]))).collect::<Vec<_>>()
    };
    let mut o: Vec<(usize, U)> = std::thread::scope(|s| {
        (0..n).map(|_| s.spawn(work)).collect::<Vec<_>>().into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    o.sort_by_key(|x| x.0);
    o.into_iter().map(|x| x.1).collect()
}

// The hash steps of a masked proof's transcript after which the challenges are read. A step takes 124 words.
pub const RHO: usize = 2;
pub const Z: usize = 4;
pub const Y: usize = 5;
pub const L1: usize = 25;
pub const ELL: usize = 27;
pub const L2: usize = 35;
pub const SIGMA: usize = 37;
pub const THETA: usize = 38;
pub const L3: usize = 44;
pub const TEST: [(usize, usize); 2] = [(50, 21), (65, 16)];
pub const ZETA: usize = 60;
pub const LAST: usize = 78;

/// Challenges that do not depend on the messages: pseudorandom words, but for those set by hand.
#[derive(Clone, Default)]
pub struct Wired {
    pub seed: u64,
    /// by (fold or proof, step, output block)
    pub set: HashMap<(bool, usize, u64), [u64; 8]>,
    /// whether the low bits are cleared at every step, for shapes that grind elsewhere
    pub ground: bool,
}
impl Wired {
    pub fn new(seed: u64) -> Wired {
        Wired { seed, ..Default::default() }
    }
    pub fn at(&self, fold: bool, step: usize, block: u64) -> [u64; 8] {
        let mut w = blake2b_512(self.seed, &[fold as u64, step as u64, block]);
        let g = if self.ground { 24 } else { TEST.iter().find(|t| t.0 == step).map_or(0, |t| t.1) };
        if !fold && block == 0 {
            w[0] &= !0 << g;
        }
        self.set.get(&(fold, step, block)).copied().unwrap_or(w)
    }
    pub fn f(&self, step: usize) -> F {
        F::at(&self.at(false, step, 0))
    }
    pub fn fs(&self, step: usize, n: usize) -> Vec<F> {
        (step..step + n).map(|s| self.f(s)).collect()
    }
    pub fn put(&mut self, fold: bool, step: usize, block: u64, x: F) {
        let mut w = self.at(fold, step, block);
        w[..3].copy_from_slice(&x.0);
        self.set.insert((fold, step, block), w);
    }
    pub fn with(&self, step: usize, x: F) -> Wired {
        let mut w = self.clone();
        w.put(false, step, 0, x);
        w
    }
    /// Runs f with these challenges wired in. Also returns the last step of a proof's transcript that was reached.
    pub fn run<T>(&self, go_on: bool, f: impl FnOnce() -> T) -> (T, usize) {
        let (w, last) = (self.clone(), Rc::new(Cell::new(0)));
        let seen = last.clone();
        let feed = move |fold: bool, step: usize, block| {
            seen.set(seen.get().max(step * !fold as usize));
            Some(w.at(fold, step, block))
        };
        prover::feed::set(Some(Box::new(feed)), go_on);
        let r = f();
        prover::feed::set(None, false);
        (r, last.get())
    }
}
/// 0, 1, one of the 64 points, a word, or nothing.
pub fn corner(rng: &mut Rng, odds: usize) -> Option<F> {
    let w = rng.word();
    [F::ZERO, F::ONE, F::k(omega(w & 63)), F::k(w)].get(rng.below(odds)).copied()
}
