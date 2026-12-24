//! The circuits under one proof key: the frame of the recursive proof on plain calls, with one rank and no trapdoor, around each relation.
use crate::{base::*, circuit::*, hash::*, step::*};
pub use prover::node::Object;
use prover::node::{self, Constants, Frames, Oracle, Ports, Provers, Strings, System};
use prover::prove::{Coins, Stop};
use std::cell::RefCell;

/// Bits of an id in an accumulator.
const IOTA: usize = 4;
thread_local!(static MARKS: RefCell<Vec<u32>> = const { RefCell::new(vec![]) }; static KEY: RefCell<Dv> = RefCell::default());
/// The wires of the proof key, for a relation that reads it.
pub fn proof_key() -> Dv {
    KEY.with_borrow(|k| k.clone())
}
/// Notes the column of a wire while circuits are laid out.
pub fn mark(w: &Kv) {
    MARKS.with_borrow_mut(|m| m.extend(w.column()));
}
/// Columns, blocks and rows of a circuit, for tools that read its file.
#[derive(Clone, Default)]
pub struct Wiring {
    /// Columns of the children's roots, then of the proof key.
    pub kid: Vec<u32>,
    /// Columns of the circuit's own root.
    pub out: Vec<u32>,
    /// For each slot, the blocks of the first two calls of the child's transcript.
    pub ports: Vec<[u32; 2]>,
    pub marks: Vec<u32>,
    /// Linear, product and sum rows of the frame, in one copy and outside the copies.
    pub frame: [[usize; 3]; 2],
    /// The blocks of the relation's hash calls, in order.
    pub calls: Vec<u32>,
    /// Hash calls in all.
    pub blocks: usize,
}
struct Run<'a>(&'a Spec, &'a Wit, Dg);
impl node::App for Run<'_> {
    fn root(&self, kids: &[Dg]) -> Option<Dg> {
        let mut c = Cx::native();
        let k: Vec<Dv> = kids.iter().map(|d| c.cd(d)).collect();
        KEY.set(c.cd(&self.2));
        let r = (self.0.app)(&mut c, &k, self.1);
        c.ok.then(|| val(&r))
    }
    /// The words that the relation writes for this witness.
    fn view(&self) -> Vec<u64> {
        let mut c = Cx::new(Mode::Witness, &self.0.shape);
        let k = vec![c.cd(&Z); self.0.slots.len()];
        (self.0.app)(&mut c, &k, self.1);
        let t = c.finish(0).0;
        let n = t.w.iter().rposition(|x| *x != 0).unwrap() / t.stride + 1;
        (0..n).flat_map(|u| t.block(u)[J_T..].to_vec()).collect()
    }
    fn fill(&self, c: &mut Cx, ports: &Ports) {
        let k: Vec<Dv> = ports.children.iter().map(|p| dv(p)).collect();
        KEY.set(ports.key.clone());
        let r = (self.0.app)(c, &k, self.1);
        c.eqd(&r, &ports.root);
    }
}
fn frames(g: &Cfg) -> Frames {
    let line = |s: &Spec| {
        let slots = s.slots.iter().map(|v| v.iter().map(|n| g.get(n).id).collect()).collect();
        node::Spec {
            id: s.id,
            name: s.name,
            shape: s.shape.clone(),
            rank: 0,
            iota: IOTA,
            slots,
            trap: false,
            passes: false,
            copies: s.par,
        }
    };
    Frames { specs: g.specs.iter().map(line).collect(), consts: Constants::new(&Z) }
}
/// Lays out every circuit.
pub fn lay(g: &Cfg) -> Vec<(Circuit, Wiring)> {
    lay_some(g, &g.specs)
}
/// Lays out some circuits of g.
pub fn lay_some(g: &Cfg, some: &[Spec]) -> Vec<(Circuit, Wiring)> {
    let f = frames(g);
    let one = |s: &Spec| {
        let (mut c, p) = f.setup(s.id);
        let after = |col: u32| c.trace.calls.iter().position(|b| *b == col / 256).unwrap();
        let ports = p
            .children
            .iter()
            .map(|k| after(k[4].column().unwrap()))
            .map(|i| [c.trace.calls[i + 1], c.trace.calls[i + 2]])
            .collect();
        let kid = p.children.iter().flat_map(|k| &k[..4]).chain(&p.key).map(|k| k.column().unwrap()).collect();
        let mut w = Wiring {
            kid,
            ports,
            out: p.root.iter().map(|k| k.column().unwrap()).collect(),
            frame: c.packed(),
            ..Default::default()
        };
        (c.trace.calls, c.trace.on) = (vec![], true);
        MARKS.take();
        node::App::fill(&Run(s, &(), Z), &mut c, &p);
        (w.marks, w.calls, w.blocks) = (MARKS.take(), std::mem::take(&mut c.trace.calls), c.n.hash);
        (c.finish(s.id).1.unwrap(), w)
    };
    some.iter().map(one).collect()
}
/// The circuit file: the words that the proof key hashes.
pub fn image(c: &Circuit) -> Vec<u64> {
    prover::registry::image(c, &prover::wide::image())
}
pub struct Registry {
    pub cfg: Cfg,
    pub system: System,
    /// enters the prover's randomness; drawn at start, in place of the digest of a secret that the host keeps
    host: Dg,
}
impl Registry {
    /// The key is the plain hash of, for each circuit, its id, its slots and the digest of its file.
    pub fn new(cfg: Cfg, circuits: Vec<Circuit>) -> Registry {
        let (f, mut w) = (frames(&cfg), vec![IOTA as u64]);
        for (s, c) in f.specs.iter().zip(&circuits) {
            w.extend([s.id, s.slots.len() as u64]);
            w.extend(s.slots.iter().map(|p| p.iter().fold(0, |m, i| m | 1 << i)));
            w.extend(plain(&image(c)));
        }
        Registry { system: System::with_key(f, circuits, plain(&w)), cfg, host: prover::hash::os_seed() }
    }
    /// One recursive step, with fresh masks if its shape has them; the key stands for the digest of the prover's code. None if a child or the relation fails.
    pub fn step(&self, name: &str, kids: &[&Object], w: &Wit) -> Option<Object> {
        let s = self.cfg.get(name);
        let (app, strings) = (Run(s, w, self.system.key), Strings::new(&self.host, None, self.system.key));
        self.system.frames.step(self, s.id, kids, &app, &strings, None).ok()
    }
    /// What a validator runs: the proof, and the decider on the accumulator.
    pub fn check(&self, a: &Object) -> bool {
        self.system.check(a)
    }
    /// Reads an object whose root the receiver has computed.
    pub fn decode(&self, root: Dg, b: &[u8]) -> Option<Object> {
        let s = self.cfg.specs.iter().find(|s| Some(&(s.id as u8)) == b.first())?;
        let n = self.system.frames.dims(IOTA).words();
        if b.len() != 3 + 8 * (n + Frames::proof_words(&s.shape)) || b[1..3] != [0, 0] {
            return None;
        }
        let w = words(&b[3..]);
        Some(Object { id: s.id, rank: 0, out: root, acc: w[..n].to_vec(), proof: w[n..].to_vec() })
    }
}
impl Provers for Registry {
    fn key(&self) -> Dg {
        self.system.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        self.system.oracle()
    }
    fn checker(&self) -> Box<dyn Oracle + '_> {
        self.system.checker()
    }
    fn salt(&self, id: u64, table: &mut Table, salt: &Dg) -> bool {
        self.system.salt(id, table, salt)
    }
    /// With TABLES=dir, also writes the table of each proof there: its id, the words a block, and each block from word 166 on.
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        let Ok(dir) = std::env::var("TABLES") else { return self.system.prove(id, table, coins, attempt) };
        let (sh, mut t) = (&self.system.frames.spec(id).shape, table.clone());
        let proof = self.system.prove(id, table, coins, attempt)?;
        if !sh.wide() {
            // the adders that no gadget uses
            t.w[sh.zb() * t.stride..]
                .chunks_mut(16 * t.stride)
                .for_each(|b| prover::block::trace16(b, t.stride, &mut [0; 2 * 2 * 192 * 8]));
        }
        let n = sh.words() - J_T;
        let w: Vec<u64> =
            [id, n as u64].into_iter().chain((0..sh.cap()).flat_map(|u| t.block(u)[J_T - t.off..][..n].to_vec())).collect();
        std::fs::write(format!("{dir}/{:04}.tab", std::fs::read_dir(&dir).unwrap().count()), by(&w)).unwrap();
        Ok(proof)
    }
}
/// One byte for the id, two for the rank, the accumulator and the proof. The root is not sent.
pub fn encode(a: &Object) -> Vec<u8> {
    [&[a.id as u8, 0, 0][..], &a.bytes()].concat()
}
