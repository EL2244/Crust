//! Provers and the validator's check.
use crate::host::{root, Bundle, Prover};
use crate::registry::*;
use circuits::program::{parse, words, Part};
use prover::hash::bytes_of;
use prover::matrix::{Circuit, Table, J_IO};
use prover::node::{App, Failure, Frames, Inputs, Object, Oracle, Pass, Provers, Spec, Strings};
use prover::prove::{self, Coins, Stop};
use std::cell::RefCell;
use std::sync::OnceLock;
use tower::word::W;
use trees::net::Net;
use trees::witness::Witness;

pub use circuits::host::{System, Timed};

/// The registry named five or eight, from the files in DIR.
pub fn load(net: &Net, dir: &str, name: &str) -> System {
    System::load(net, dir, frames(net, name))
}

/// The validator's check of a proof, in the mempool or in a block (Lean's `nodeR`).
pub fn check(system: &System, net: &Net, bundles: &[Bundle], anchor: &W, block: bool, evidence: &[u8]) -> bool {
    let frames = &system.proofs.frames;
    let s = frames.spec(if block {
        SEAL
    } else if bundles.len() == 1 {
        MG
    } else {
        MV
    });
    static LENGTHS: OnceLock<[usize; 2]> = OnceLock::new();
    let lengths = LENGTHS.get_or_init(|| [MG, SEAL].map(|id| Frames::proof_words(&frames.spec(id).shape)));
    let n = frames.acc_words(s.id);
    let Some(out) = root(net, bundles, anchor) else { return false };
    if evidence.len() != 8 * (n + lengths[block as usize]) {
        return false;
    }
    let w = words(evidence);
    system.proofs.check(&Object { id: s.id, rank: s.rank, out, acc: w[..n].to_vec(), proof: w[n..].to_vec() })
}

/// No proofs: tests that the children fit the slots, and evaluates the statements of mg and mv on the witness and on
/// the children's outputs. An object is an id and an output.
pub struct Dry {
    specs: Vec<Spec>,
    statements: [Part; 2],
}
impl Dry {
    pub fn load(dir: &str, specs: Vec<Spec>) -> Dry {
        let read = |id| parse(&words(&std::fs::read(format!("{dir}/p.{id}")).unwrap())).remove(0);
        Dry { specs, statements: [read(MG), read(MV)] }
    }
}
impl Prover for Dry {
    type Object = (u64, W);
    fn step(&mut self, children: &[&(u64, W)], wit: &Witness) -> (u64, W) {
        let id = wit.id as u64;
        let slots = &self.specs.iter().find(|s| s.id == id).unwrap().slots;
        assert!(slots.len() == children.len() && slots.iter().zip(children).all(|(s, c)| s.contains(&c.0)));
        if id == MG || id == MV {
            let (false_terms, ports) = self.statements[(id - MG) as usize].check(&|i| wit.part("app").limb(i as usize));
            let roots: Vec<W> = [wit.out].into_iter().chain(children.iter().map(|c| c.1)).collect();
            assert!(false_terms.is_empty() && ports == roots.as_flattened(), "the statement of circuit {id}");
        }
        (id, wit.out)
    }
    fn bytes(&self, _: &(u64, W)) -> Vec<u8> {
        vec![]
    }
}

/// A cheating prover: proves whatever table the children and the witness give, though it fails its rows. `trapdoor` is a
/// claimed preimage, with the output to publish.
pub fn forced(system: &System, dir: &str, children: &[&Object], wit: &Witness, trapdoor: Option<(W, W)>) -> Object {
    let (frames, id) = (&system.proofs.frames, wit.id as u64);
    let s = frames.spec(id);
    let mut prover = prove::Prover::new(Circuit::load(&s.shape, &format!("{dir}/c.{id}")).unwrap());
    prover.force = true;
    let (filling, pads) = (system.relations.filling(wit), vec![7; frames.dims(s.iota).coins()]);
    for attempt in 0.. {
        let inputs = Inputs { key: system.proofs.key, children, root: wit.out, trapdoor, coins: &pads };
        let (mut c, ports, mut object) = frames.witness(id, &inputs, &mut *system.proofs.oracle());
        filling.fill(&mut c, &ports);
        let coins = s.shape.zk.then(|| Coins::from_key(&s.shape, &[attempt; 8]));
        if let Ok(p) = prove::prove(&prover, &system.proofs.key, c.finish(id).0, coins, attempt) {
            object.proof = p;
            return object;
        }
    }
    unreachable!()
}

/// A prover that keeps the table it is given.
struct Keeping<'a>(&'a System, RefCell<Option<Table>>);
impl Provers for Keeping<'_> {
    fn key(&self) -> W {
        self.0.proofs.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        self.0.proofs.oracle()
    }
    fn checker(&self) -> Box<dyn Oracle + '_> {
        self.0.proofs.checker()
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        *self.1.borrow_mut() = Some(table.clone());
        self.0.proofs.prove(id, table, coins, attempt)
    }
}
/// The seal's assignment for this child, as the terminal block proof reads it: words 166 to 207 of each block, the
/// accumulator and the public words.
fn seal_assignment(system: &System, child: &Object) -> Result<Vec<u64>, Failure> {
    let (frames, keeping) = (&system.proofs.frames, Keeping(system, RefCell::default()));
    let seal = frames.step(&keeping, SEAL, &[child], &Pass, &Strings::default(), None)?;
    let (table, shape) = (keeping.1.take().unwrap(), &frames.spec(SEAL).shape);
    let blocks = (0..shape.cap()).flat_map(|u| table.block(u)[J_IO..shape.words()].to_vec());
    Ok(blocks.chain(seal.acc).chain(table.statement(shape)).collect())
}
/// Writes, for the terminal block proof, the statement (the anchor, then each bundle's number of words and its words),
/// the seal's assignment and the seal.
pub fn write_seal(system: &System, prefix: &str, anchor: &W, bundles: &[Bundle], child: &Object, seal: &Object) {
    let mut list = bytes_of(anchor).to_vec();
    for b in bundles {
        list.extend((b.words.len() as u32).to_le_bytes());
        list.extend(bytes_of(b.words.as_flattened()));
    }
    let assignment = seal_assignment(system, child).unwrap();
    for (name, x) in [("list", &list[..]), ("assignment", bytes_of(&assignment)), ("seal", &seal.bytes())] {
        std::fs::write(format!("{prefix}.{name}"), x).unwrap();
    }
}
