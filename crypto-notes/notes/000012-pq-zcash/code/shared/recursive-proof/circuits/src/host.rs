//! The ledger's steps on the sixteen circuits: the application's part of a table, the prover, and Check.
use crate::fill::{Inputs, Plan};
use crate::program::{parse, words, Kind, Part, Reader};
use crate::variant;
use inner::{Columns, Format};
use ledger::bundle::Body;
use ledger::net::{tag, Net};
use ledger::stamp;
use ledger::witness::{Inner, Witness, FREE};
use ledger::W;
use prover::cx::Cx;
use prover::hash::os_seed;
use prover::matrix::Circuit;
use prover::node::{self, App, Constants, Failure, Frames, Object, Ports, Provers, Strings};
use prover::prove::Coins;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::time::Instant;

/// A witness, with the columns of the inner proof's verifier.
pub struct Filling<'a> {
    wit: &'a Witness,
    columns: Option<Columns>,
    parts: &'a [Part],
    plan: &'a Plan,
}
/// The same with the header digest, which is each relation's public word.
struct Values<'a>(&'a Filling<'a>, W);
impl Inputs for Values<'_> {
    fn var(&self, name: &str, copy: usize) -> Box<dyn Fn(u32) -> u64 + '_> {
        let wit = self.0.wit;
        if let Some(n) = name.strip_prefix("sig") {
            let s = &wit.sigs[n.parse::<usize>().unwrap()];
            return Box::new(move |i| s[i as usize]);
        }
        let v = if matches!(name, "kid" | "slots") { wit.part(&format!("{name}{copy}")) } else { wit.part(name) };
        let public = if name == "file" || name.starts_with("row") { 6 * FREE } else { 0 };
        Box::new(move |i| match (i as usize).checked_sub(public) {
            Some(l) if l < 4 => self.1[l],
            _ => v.limb(i as usize),
        })
    }
    fn column(&self, c: u32) -> u64 {
        self.0.columns.as_ref().expect("an inner proof").get(c as usize)
    }
}
impl Filling<'_> {
    /// Fills the relations' words, after the frame. `seen` is shown each column.
    pub fn fill_seen(&self, c: &mut Cx, seen: &mut dyn FnMut(u32)) -> Result<(), String> {
        let (zone, header) = (c.one() & !255, std::array::from_fn(|i| c.get(c.one() + 1 + i as u32)));
        self.plan.fill(self.parts, &Values(self, header), &mut |col, v| {
            seen(zone + col);
            c.set(zone + col, v)
        })
    }
}
impl Filling<'_> {
    /// Evaluates the relations without a table: every check holds, and ports of one name show one value.
    pub fn holds(&self, children: &[W]) -> bool {
        let (values, mut named) = (Values(self, [0; 4]), HashMap::new());
        named.extend((0..4).map(|i| (i as u32, self.wit.out[i])));
        named.extend(children.iter().enumerate().flat_map(|(j, c)| (0..4).map(move |i| ((4 + 10 * j + i) as u32, c[i]))));
        let copies = |p: &Part| if p.repeated { self.plan.copies } else { 1 };
        self.parts.iter().filter(|p| p.kind == Kind::Relation).flat_map(|p| (0..copies(p)).map(move |c| (p, c))).all(
            |(p, copy)| {
                let v = p.eval(&values.var(&p.name, copy as usize));
                let name = |n: u32| n + copy * if n < 1000 { 10 } else { 100000 * (n >= 100000) as u32 };
                let value = |r: u32| v[p.at[r as usize] as usize];
                p.zeros.iter().all(|z| value(*z) == 0)
                    && p.ports.iter().all(|(r, n)| *named.entry(name(*n)).or_insert(value(*r)) == value(*r))
            },
        )
    }
}
impl App for Filling<'_> {
    fn root(&self, _: &[W]) -> Option<W> {
        Some(self.wit.out)
    }
    fn view(&self) -> Vec<u64> {
        // each list follows its length
        let mut o = vec![];
        let mut put = |l: &[u64]| o.extend([&[l.len() as u64], l].concat());
        self.wit.sigs.iter().for_each(|s| put(s));
        for (_, v) in &self.wit.parts {
            let bits: Vec<u64> = v.b.iter().map(|b| *b as u64).collect();
            [v.w.as_flattened(), &v.n, &bits, &v.moved].into_iter().for_each(&mut put);
        }
        if let Some(c) = &self.columns {
            [&c.statement, c.calls.as_flattened(), &c.hints.concat()].into_iter().for_each(&mut put);
        }
        o
    }
    fn fill(&self, c: &mut Cx, _: &Ports) {
        c.ok &= self.fill_seen(c, &mut |_| ()).is_ok();
    }
}

/// The relations of the circuits, with the plans that fill them.
pub struct Relations {
    plans: HashMap<u64, (Vec<Part>, Plan)>,
    history: Format,
    service: Format,
    /// Seconds that the last inner proof took.
    pub inner_time: Cell<f64>,
    /// A fixed salt for the inner proofs, for runs that can be repeated.
    pub salt: Option<W>,
}
impl Relations {
    /// Reads the files p.ID and w.ID for these ids.
    pub fn load(net: &Net, dir: &str, ids: &[u64]) -> Relations {
        let [history, service] = variant::formats(variant::of_dir(dir), net.chid);
        let service = if net.join { Format::list(net.chid) } else { service };
        let read = |x: &str, id: u64| words(&std::fs::read(format!("{dir}/{x}.{id}")).expect("a file of the circuits"));
        let plans = ids.iter().map(|&id| (id, (parse(&read("p", id)), Plan::read(&mut Reader(&read("w", id), 0))))).collect();
        Relations { plans, history, service, inner_time: Cell::new(0.0), salt: None }
    }
    /// Makes the inner proof, and runs its verifier.
    fn columns(&self, x: &Inner) -> Columns {
        let f = if x.service { &self.service } else { &self.history };
        let mut t = inner::Table::new(f, x.hist);
        for (j, reads) in x.reads.iter().enumerate() {
            if f.kind == inner::Kind::List {
                t.list_run(f, j, x.ports[j].1, &x.words[j], reads);
            } else if x.service {
                t.service_run(f, j, &x.words[j], reads);
            } else {
                t.key_run(f, j, x.ports[j].1, reads);
            }
        }
        let start = Instant::now();
        // on a false table no try verifies: its proof goes on untested, and the outer prover refuses it
        let p = inner::prove::prove_salted(f, &mut t, &self.salt.unwrap_or_else(os_seed));
        let p = p.or_else(|| inner::prove::prove(f, &t)).expect("a try ends");
        self.inner_time.set(start.elapsed().as_secs_f64());
        inner::columns(f, &t.statement, &p)
    }
    pub fn filling<'a>(&'a self, wit: &'a Witness) -> Filling<'a> {
        self.filling_of(wit.id as u64, wit)
    }
    /// The same, for a circuit that has the witness's relation under another id.
    pub fn filling_of<'a>(&'a self, id: u64, wit: &'a Witness) -> Filling<'a> {
        let (parts, plan) = &self.plans[&id];
        Filling { wit, columns: wit.inner.as_ref().map(|x| self.columns(x)), parts, plan }
    }
}

/// The test network and the frames of the sixteen circuits, in the variant that DIR names.
pub fn setting(dir: &str) -> (Net, Frames) {
    let (mut net, v) = (Net::test(), variant::of_dir(dir));
    net.sizes = variant::sizes(v);
    if variant::joined(dir) {
        (net.join, net.sizes.bd) = (true, 112);
    }
    let frames = Frames { specs: variant::specs(dir), consts: Constants::new(&net.cv(tag::TRAP)) };
    (net, frames)
}

/// All that provers and validators load.
pub struct System {
    pub relations: Relations,
    pub proofs: node::System,
    /// Fixed draws, for runs that can be repeated.
    pub strings: Option<Strings>,
    /// words in a proof, by id
    lengths: RefCell<HashMap<u64, usize>>,
}
impl System {
    pub fn new(relations: Relations, proofs: node::System) -> System {
        System { relations, proofs, strings: None, lengths: RefCell::default() }
    }
    /// From the circuit files c.ID.
    pub fn load(net: &Net, dir: &str, frames: Frames) -> System {
        System::open(net, dir, frames, None, |_| true)
    }
    /// The same under a stored key, if given, and with provers only for the ids that `proves` selects.
    pub fn open(net: &Net, dir: &str, frames: Frames, key: Option<W>, proves: impl Fn(u64) -> bool) -> System {
        let ids: Vec<u64> = frames.specs.iter().map(|s| s.id).filter(|i| proves(*i)).collect();
        let circuits =
            frames.specs.iter().map(|s| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).expect("a circuit file")).collect();
        let mut proofs = match key {
            Some(k) => node::System::with_key(frames, circuits, k),
            None => node::System::new(frames, circuits),
        };
        proofs.narrow.retain(|p| proves(p.circuit.id));
        proofs.wide.retain(|p| proves(p.0));
        System { relations: Relations::load(net, dir, &ids), proofs, strings: None, lengths: RefCell::default() }
    }
    /// The same, for circuits some of which have regions.
    pub fn with_regions(net: &Net, dir: &str, frames: Frames, regions: Vec<std::sync::Arc<prover::region::Region>>) -> System {
        let ids: Vec<u64> = frames.specs.iter().map(|s| s.id).collect();
        let circuits =
            frames.specs.iter().map(|s| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).expect("a circuit file")).collect();
        System {
            relations: Relations::load(net, dir, &ids),
            proofs: node::System::with_regions(frames, circuits, regions),
            strings: None,
            lengths: RefCell::default(),
        }
    }
    /// From the files that `node::System::save` wrote, with provers for these narrow ids only.
    pub fn stored(net: &Net, dir: &str, frames: Frames, ids: &[u64]) -> System {
        let proofs = node::System::load(frames, dir, ids).expect("stored matrices");
        System { relations: Relations::load(net, dir, ids), proofs, strings: None, lengths: RefCell::default() }
    }
    /// The host's secret and the digest of the code are zero here, so hiding rests on the system's generator.
    pub fn step(&self, children: &[&Object], wit: &Witness) -> Result<Object, Failure> {
        let strings = self.strings.unwrap_or_else(|| Strings::new(&[0; 4], None, [0; 4]));
        self.proofs.step(wit.id as u64, children, &self.relations.filling(wit), &strings)
    }
    /// For tests: a proof made without regard to whether the witness and the children are right. Narrow shapes only.
    pub fn forced(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let id = wit.id as u64;
        self.proofs.narrow.iter_mut().for_each(|p| p.force = true);
        let (p, filling) = (&self.proofs, self.relations.filling(wit));
        let s = p.frames.spec(id);
        let draws = vec![1; if s.shape.zk { p.frames.dims(s.iota).coins() } else { 0 }];
        let attempt = |i: u64| {
            let inp = node::Inputs { key: p.key, children, root: wit.out, trapdoor: None, coins: &draws };
            let (mut c, ports, a) = p.frames.witness(id, &inp, &mut *p.oracle());
            filling.fill(&mut c, &ports);
            let coins = s.shape.zk.then(|| Coins::from_key(&s.shape, &[i; 8]));
            Some(Object { proof: p.prove(id, c.finish(id).0, coins, i).ok()?, ..a })
        };
        let o = (0..8).find_map(attempt).expect("an attempt ends");
        self.proofs.narrow.iter_mut().for_each(|p| p.force = false);
        o
    }
    /// Check, on the bodies of a stamp, its anchor and its evidence.
    pub fn check(&self, net: &Net, bodies: &[Body], anchor: &W, block: bool, evidence: &[u8]) -> bool {
        self.check_words(net, &bodies.iter().map(|b| b.words(net)).collect::<Vec<_>>(), anchor, block, evidence)
    }
    /// The same on the words of each bundle.
    pub fn check_words(&self, net: &Net, bundles: &[Vec<W>], anchor: &W, block: bool, evidence: &[u8]) -> bool {
        let id = stamp::expected_id(bundles.len(), block) as u64;
        let (s, n) = (self.proofs.frames.spec(id), self.proofs.frames.acc_words(id));
        let Some(out) = stamp::root(net, bundles, anchor) else { return false };
        if evidence.len() != 8 * (n + *self.lengths.borrow_mut().entry(id).or_insert_with(|| Frames::proof_words(&s.shape))) {
            return false;
        }
        let w = words(evidence);
        self.proofs.check(&Object { id, rank: s.rank, out, acc: w[..n].to_vec(), proof: w[n..].to_vec() })
    }
}

/// The system as the ledger's prover, with the time of each step in seconds.
pub struct Timed<'a> {
    pub system: &'a System,
    pub times: Vec<(usize, f64)>,
}
impl stamp::Prover for Timed<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let t = Instant::now();
        let o = self.system.step(children, wit).unwrap_or_else(|e| panic!("a step of circuit {}: {e:?}", wit.id));
        self.times.push((wit.id, t.elapsed().as_secs_f64()));
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
