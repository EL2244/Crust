//! Two provers for the same circuits: the real one, and an ideal one that only evaluates the exported relations.
use crate::registry::*;
use crate::steps::Plain;
use circuits::fill::{Inputs, Plan};
use circuits::host::Relations;
use circuits::program::{parse, words, Part, Reader};
use ledger::net::Net;
use ledger::stamp::Prover;
use ledger::witness::{Witness, FREE};
use ledger::W;
use prover::cx::{Cx, Mode};
use prover::matrix::Circuit;
use prover::node::{App, Failure, Frames, Ports, Object, Provers, Spec, Strings, System};
use prover::prove::Stop;
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

/// A prover that also makes leaves, and the verifier of its objects. A step that fails gives an object that nothing accepts.
pub trait Proofs: Prover {
    fn leaf(&mut self, p: &Plain) -> Self::Object;
    /// Whether the bytes are an accepted object of circuit id with this output.
    fn accepts(&self, id: usize, out: &W, evidence: &[u8]) -> bool;
}
fn parts(dir: &str, id: u64) -> Vec<Part> {
    parse(&words(&std::fs::read(format!("{dir}/p.{id}")).expect("a file of parts")))
}
/// The variables of a leaf's parts, given its header.
struct Values<'a>(&'a Plain, [u64; 10], W);
impl Inputs for Values<'_> {
    fn var(&self, name: &str, _: usize) -> Box<dyn Fn(u32) -> u64 + '_> {
        match (name, name.strip_prefix("tie")) {
            (_, Some(n)) => {
                let t = &self.0.ties[n.parse().unwrap_or(0)];
                Box::new(move |i| t[i as usize])
            }
            ("frame", _) => Box::new(|i| if i < 10 { self.1[i as usize] } else { self.0.frame[i as usize - 20] }),
            _ => Box::new(|i| if i < 4 { self.2[i as usize] } else { self.0.list.limb(i as usize) }),
        }
    }
    fn column(&self, _: u32) -> u64 {
        unreachable!()
    }
}

/// The circuits, as provers and validators load them.
pub struct Loaded {
    pub system: System,
    relations: Relations,
    leaves: HashMap<usize, (Vec<Part>, Plan)>,
    /// words in a proof, by id
    lengths: HashMap<u64, usize>,
    forced: bool,
}
impl Loaded {
    pub fn new(net: &Net, dir: &str, ring: Option<&Ring>) -> Loaded {
        let frames = frames(net, ring);
        let relations = Relations::load(net, dir, &frames.specs.iter().map(|s| s.id).collect::<Vec<_>>());
        let lengths = frames.specs.iter().map(|s| (s.id, Frames::proof_words(&s.shape))).collect();
        let load = |s: &Spec| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).expect("a circuit file");
        let circuits = frames.specs.iter().map(load).collect();
        let regions = ring.map_or(vec![], |r| vec![Arc::new(r.link.g.r.clone()), Arc::new(r.row.g.r.clone())]);
        let plan = |id: u64| Plan::read(&mut Reader(&words(&std::fs::read(format!("{dir}/w.{id}")).unwrap()), 0));
        let leaves =
            frames.specs.iter().filter(|s| s.shape.ring.is_some()).map(|s| (s.id as usize, (parts(dir, s.id), plan(s.id))));
        Loaded {
            leaves: leaves.collect(),
            system: System::with_regions(frames, circuits, regions),
            relations,
            lengths,
            forced: false,
        }
    }
    /// For tests: provers go on with tables that fail their constraints.
    pub fn force(&mut self, on: bool) {
        self.forced = on;
        self.system.narrow.iter_mut().for_each(|p| p.force = on);
    }
}
/// An application whose failure is ignored.
struct Anyway<'a>(&'a dyn App);
impl App for Anyway<'_> {
    fn root(&self, children: &[W]) -> Option<W> {
        self.0.root(children)
    }
    fn view(&self) -> Vec<u64> {
        self.0.view()
    }
    fn fill(&self, c: &mut Cx, ports: &Ports) {
        self.0.fill(c, ports);
        c.ok = true;
    }
}
pub struct Real<'a> {
    pub loaded: &'a Loaded,
    pub ring: &'a Ring,
    /// the id and the seconds of each proof
    pub times: Vec<(usize, f64)>,
    pub failures: Vec<(usize, Failure)>,
}
impl<'a> Real<'a> {
    pub fn new(loaded: &'a Loaded, ring: &'a Ring) -> Real<'a> {
        Real { loaded, ring, times: vec![], failures: vec![] }
    }
}
impl Prover for Real<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (t, l) = (Instant::now(), self.loaded);
        let app = l.relations.filling(wit);
        let anyway = Anyway(&app);
        let o =
            l.system.step(wit.id as u64, children, if l.forced { &anyway } else { &app }, &Strings::new(&[0; 4], None, [0; 4]));
        self.failures.extend(o.as_ref().err().map(|e| (wit.id, *e)));
        self.times.push((wit.id, t.elapsed().as_secs_f64()));
        o.unwrap_or_default()
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
impl Proofs for Real<'_> {
    fn leaf(&mut self, p: &Plain) -> Object {
        let (t, sys, id) = (Instant::now(), &self.loaded.system, p.id as u64);
        let mut a = Object { id, rank: 0, out: p.out, ..Default::default() };
        let mut c = Cx::new(Mode::Witness, &sys.frames.spec(id).shape);
        let x = sys.frames.statement(&sys.key, &a);
        self.ring.place(&mut c, p.id == LK, &p.words, &x);
        let head = [&[id, 0][..], &sys.key, &p.out].concat().try_into().unwrap();
        let (parts, plan) = &self.loaded.leaves[&p.id];
        let filled = plan.fill(parts, &Values(p, head, x[1..5].try_into().unwrap()), &mut |col, v| c.set(col, v)).is_ok();
        let table = c.finish(id).0;
        let proof = (0..8).map(|i| sys.prove(id, table.clone(), None, i)).find(|r| !matches!(r, Err(Stop::Unlucky)));
        self.times.push((p.id, t.elapsed().as_secs_f64()));
        match proof {
            Some(Ok(proof)) if filled => a.proof = proof,
            _ => {
                self.failures.push((p.id, Failure::Circuit));
                a = Object::default()
            }
        }
        a
    }
    fn accepts(&self, id: usize, out: &W, evidence: &[u8]) -> bool {
        let (sys, id) = (&self.loaded.system, id as u64);
        let (s, n) = (sys.frames.spec(id), sys.frames.acc_words(id));
        evidence.len() == 8 * (n + self.loaded.lengths[&id]) && {
            let w = words(evidence);
            sys.check(&Object { id, rank: s.rank, out: *out, acc: w[..n].to_vec(), proof: w[n..].to_vec() })
        }
    }
}

/// An ideal proof: the id and the output of a step whose relation holds on accepted children of the ids that its slots allow.
/// The steps that prove value are taken on trust.
pub struct Ideal<'a> {
    ring: &'a Ring,
    specs: Vec<Spec>,
    parts: HashMap<usize, Vec<Part>>,
    without: usize,
}
impl<'a> Ideal<'a> {
    pub fn new(dir: &str, ring: &'a Ring) -> Ideal<'a> {
        let specs = specs(Some(ring));
        let ids = [6, 7, 8, 9, 11, LJ, LK, JN].into_iter().chain(RA.iter().flat_map(|r| [r.1, r.2]));
        Ideal { ring, specs, parts: ids.map(|i| (i, parts(dir, i as u64))).collect(), without: 0 }
    }
    /// For controls: removes a numbered check. 37 and 43 (rj and wq read a row leaf's output), 38 (R) and 39 (L) lie outside the
    /// relations.
    pub fn remove(&mut self, dir: &str, k: usize) {
        self.without = k;
        let dir = format!("{dir}/without-{k}");
        for i in [9, 11, LJ, 13, 22, JN].into_iter().filter(|i| std::path::Path::new(&format!("{dir}/p.{i}")).exists()) {
            self.parts.insert(i, parts(&dir, i as u64));
        }
    }
    /// Whether all parts hold, and agree on their named ports with each other and with `named`.
    fn holds(&self, id: usize, mut named: HashMap<u32, u64>, inputs: &dyn Inputs) -> bool {
        self.parts[&id].iter().all(|p| {
            let (bad, ports) = p.check(&inputs.var(&p.name, 0));
            bad.is_empty() && p.ports.iter().zip(ports).all(|(q, v)| *named.entry(q.1).or_insert(v) == v)
        })
    }
}
struct Steps<'a>(&'a Witness);
impl Inputs for Steps<'_> {
    fn var(&self, name: &str, _: usize) -> Box<dyn Fn(u32) -> u64 + '_> {
        if let Some(n) = name.strip_prefix("sig") {
            let s = &self.0.sigs[n.parse::<usize>().unwrap()];
            return Box::new(move |i| s[i as usize]);
        }
        let v = self.0.part(name);
        Box::new(move |i| if i as usize / 6 == FREE { 0 } else { v.limb(i as usize) })
    }
    fn column(&self, _: u32) -> u64 {
        unreachable!()
    }
}
impl Prover for Ideal<'_> {
    type Object = Option<(usize, W)>;
    fn step(&mut self, children: &[&Self::Object], wit: &Witness) -> Self::Object {
        let s = self.specs.iter().find(|s| s.id == wit.id as u64)?;
        let mut named: HashMap<u32, u64> = (0..4).map(|i| (i, wit.out[i as usize])).collect();
        for (j, (c, ids)) in children.iter().zip(&s.slots).enumerate() {
            if self.without == 37 && j == 1 && matches!(wit.id, 13 | 22) || self.without == 43 && wit.id == RA[2].2 {
                continue;
            }
            let c = (**c).filter(|c| ids.contains(&(c.0 as u64)))?;
            named.extend((0..4).map(|i| (4 + 10 * j as u32 + i, c.1[i as usize])));
        }
        let ok = if s.passes {
            children[0].unwrap().1 == wit.out
        } else {
            !self.parts.contains_key(&wit.id) || self.holds(wit.id, named, &Steps(wit))
        };
        (ok && children.len() == s.slots.len()).then_some((wit.id, wit.out))
    }
    fn bytes(&self, o: &Self::Object) -> Vec<u8> {
        o.map_or(vec![], |o| ledger::bytes(&[ledger::num(o.0 as u64), o.1]))
    }
}
impl Proofs for Ideal<'_> {
    fn leaf(&mut self, p: &Plain) -> Self::Object {
        let link = p.id == LK;
        let (region, ties) = (if link { &self.ring.link.g.r } else { &self.ring.row.g.r }, self.ring.ties(link));
        let named =
            p.words.iter().flat_map(|w| ties.iter().map(|i| w[*i as usize])).enumerate().map(|(i, v)| (i as u32, v)).collect();
        let head = [&[p.id as u64, 0, 0, 0, 0, 0][..], &p.out].concat().try_into().unwrap();
        let ring = self.without == if link { 39 } else { 38 } || p.words.iter().all(|w| region.holds(w));
        (ring && self.holds(p.id, named, &Values(p, head, [0; 4]))).then_some((p.id, p.out))
    }
    fn accepts(&self, id: usize, out: &W, evidence: &[u8]) -> bool {
        evidence == self.bytes(&Some((id, *out)))
    }
}
