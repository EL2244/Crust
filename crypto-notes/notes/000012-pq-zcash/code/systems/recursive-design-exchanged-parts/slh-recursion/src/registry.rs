//! The registry with the circuits sl and fw, and the ledger's prover on it.
use crate::fips205::Key;
use crate::leaf::{self, Leaf, Lie};
use circuits::host::System;
use circuits::variant::{self, Variant};
use ledger::net::{tag, Net, Other};
use ledger::witness::Witness;
use ledger::{stamp, W};
use prover::cx::{Cx, Mode};
use prover::node::{sixteen_at, Constants, Failure, Frames, Object, Pass, Provers, Spec, Strings};
use prover::shape::{Ring, Shape};
use std::sync::Arc;
use std::time::Instant;

pub const FORWARD: u64 = 13;

/// The eighteen lines, in the order of the key. In the 81 kB variant these are the numbers of Lean's shpSlh; in the 128 kB variant
/// the two new shapes come from shapes.py.
pub fn specs(v: Variant) -> Vec<Spec> {
    let mut s = sixteen_at(v);
    let (sl, fw): (&[u64], &[u64]) = match v {
        Variant::Seeded => (
            &[14, 52, 1, 2, 0, 1, 5 << 32 | 1792, 2, 6, 12, 87, 18, 5, 12, 22, 19, 250, 2562, 5],
            &[12, 52, 1, 2, 0, 1, 6 << 32 | 400, 2, 6, 13, 46, 20, 5, 13, 15, 19, 88, 664, 4],
        ),
        Variant::CubeRoot => (
            &[14, 52, 1, 0, 0, 1, 5 << 32 | 448, 3, 6, 12, 114, 18, 4, 10, 78, 16, 3, 10, 51, 16],
            &[13, 52, 1, 0, 0, 1, 6 << 32 | 592, 2, 6, 13, 70, 19, 5, 11, 47, 17],
        ),
        _ => unimplemented!("shapes for this variant"),
    };
    for x in &mut s {
        match x.id {
            6 => x.copies = x.copies.map(|c| (c.0 - 4, c.1)),
            8 => x.slots = vec![vec![FORWARD]; 2],
            9 | 11 => x.slots.push(vec![FORWARD]),
            _ => {}
        }
    }
    let ring = Some(Ring { base: 1, end: 511, s: 9, e: 0, kc: 5, table: 0 });
    let line = |id, name, shape, iota, slots, passes| Spec { id, name, shape, rank: 0, iota, slots, trap: false, passes, copies: None };
    let sl = line(leaf::ID, "sl", Shape { ring, ..Shape::from_words(sl) }, 0, vec![], false);
    s.splice(12..12, [sl, line(FORWARD, "fw", Shape::from_words(fw), 4, vec![vec![leaf::ID]], true)]);
    s
}
pub fn frames(v: Variant, net: &Net) -> Frames {
    Frames { specs: specs(v), consts: Constants::new(&net.cv(tag::TRAP)) }
}
/// The test network with SLH-DSA keys.
pub fn net(v: Variant) -> Net {
    let mut net = Net::test();
    net.sizes = variant::sizes(v);
    net.other = Some(Other { key: |s| Key::new(s).vk, sign: |s, m| Key::new(s).sign(m) });
    net
}

pub struct Prover {
    pub system: System,
    pub leaf: Leaf,
    /// (id, seconds) of each step
    pub times: Vec<(usize, f64)>,
    /// If set, the first step of each circuit that takes signatures is also forced: with its own children, then with a thief's
    /// signature in each place. It collects (id, whether each proof passes Check).
    pub thefts: Option<Vec<(u64, Vec<bool>)>>,
}
impl Prover {
    pub fn load(dir: &str) -> (Net, Prover) {
        let v = variant::of_dir(dir);
        let net = net(v);
        let leaf = Leaf::new(net.cv(tag::ROW));
        let system = System::with_regions(&net, dir, frames(v, &net), vec![Arc::new(leaf.sha.region.clone())]);
        (net, Prover { system, leaf, times: vec![], thefts: None })
    }
    /// The object of sl for a key, a message and a signature.
    pub fn signature(&self, vk: &W, m: &W, sig: &[u64]) -> Result<Object, Failure> {
        let frames = &self.system.proofs.frames;
        for attempt in 0..8 {
            let mut c = Cx::new(Mode::Witness, &frames.spec(leaf::ID).shape);
            let mut a = self.leaf.lay(frames, &mut c, &self.system.proofs.key, Some((vk, m, sig, Lie::None))).ok_or(Failure::Relation)?.1;
            if !c.ok {
                return Err(Failure::Circuit);
            }
            match self.system.proofs.prove(leaf::ID, c.finish(leaf::ID).0, None, attempt) {
                Ok(p) => a.proof = p,
                Err(prover::prove::Stop::Invalid) => return Err(Failure::Circuit),
                Err(_) => continue,
            }
            return Ok(a);
        }
        Err(Failure::Attempts)
    }
    pub fn forward(&self, a: &Object) -> Result<Object, Failure> {
        self.system.proofs.frames.step(&self.system.proofs, FORWARD, &[a], &Pass, &Strings::default(), None)
    }
    fn steal(&mut self, children: &[&Object], wit: &Witness) -> Vec<bool> {
        let (thief, first) = (Key::new(&[9; 4]), children.len() - wit.sigs.len());
        let mut tries = vec![children.to_vec()];
        let sign = |m: &W| self.forward(&self.signature(&thief.vk, m, &thief.sign(m)).unwrap()).unwrap();
        let stolen: Vec<Object> = wit.sigs.iter().map(|s| sign(s[4..8].try_into().unwrap())).collect();
        tries.extend(stolen.iter().enumerate().map(|(i, x)| [&children[..first + i], &[x], &children[first + i + 1..]].concat()));
        tries.iter().map(|c| self.system.forced(c, wit)).collect::<Vec<_>>().iter().map(|o| self.system.proofs.check(o)).collect()
    }
    fn timed<T>(&mut self, id: u64, f: impl FnOnce(&Prover) -> Result<T, Failure>) -> T {
        let t = Instant::now();
        let o = f(self).unwrap_or_else(|e| panic!("a step of circuit {id}: {e:?}"));
        self.times.push((id as usize, t.elapsed().as_secs_f64()));
        o
    }
}
impl stamp::Prover for &mut Prover {
    type Object = Object;
    /// Each signature gets its two steps first.
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let mut more = vec![];
        for s in &wit.sigs {
            let a = self.timed(leaf::ID, |p| p.signature(s[..4].try_into().unwrap(), s[4..8].try_into().unwrap(), &s[8..]));
            more.push(self.timed(FORWARD, |p| p.forward(&a)));
        }
        let all: Vec<&Object> = children.iter().copied().chain(&more).collect();
        if !more.is_empty() && self.thefts.as_ref().is_some_and(|t| t.iter().all(|x| x.0 != wit.id as u64)) {
            let passed = self.steal(&all, wit);
            self.thefts.as_mut().unwrap().push((wit.id as u64, passed));
        }
        self.timed(wit.id as u64, |p| p.system.step(&all, wit))
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
