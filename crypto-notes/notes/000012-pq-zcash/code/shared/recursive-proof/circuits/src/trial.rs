//! Tools for trying the verifier on altered proofs, tables and circuits.
use crate::host::System;
use ledger::scenario::{self, ToyLane};
use ledger::witness::Witness;
use ledger::{net::Net, stamp, stamp::Host, Rng, W};
use prover::fold::Folder;
use prover::hash::{bytes_of, prg};
use prover::matrix::{Circuit, Table};
use prover::node::{App, Frames, Inputs, Object, Oracle};
use prover::prove::{prove, Coins, Prover};
use prover::registry::Registry;

/// A step of an honest run: what went in, and what came out.
#[derive(Clone)]
pub struct Step {
    pub children: Vec<Object>,
    pub wit: Witness,
    pub object: Object,
}
struct Keeping<'a>(&'a System, &'a mut Vec<Step>);
impl stamp::Prover for Keeping<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let object = self.0.step(children, wit).expect("an honest step");
        self.1.retain(|s| s.object.id != object.id);
        self.1.push(Step { children: children.iter().map(|&c| c.clone()).collect(), wit: wit.clone(), object: object.clone() });
        object
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
/// The last step of each circuit in the ledger's scenario, with this many payments in its wide merge.
pub fn steps(system: &System, net: &Net, wide: usize) -> Vec<Step> {
    let mut kept = vec![];
    scenario::run(&mut Host::new(net, Keeping(system, &mut kept)), &mut ToyLane(Rng::seeded(2)), wide, 3);
    kept.sort_by_key(|s| s.object.id);
    kept
}
pub fn circuits(frames: &Frames, dir: &str) -> Vec<Circuit> {
    frames.specs.iter().map(|s| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).unwrap()).collect()
}
/// Writes an object as Lean's tools read it: id, rank, output, accumulator, proof.
pub fn save(path: &str, a: &Object) {
    std::fs::write(path, bytes_of(&[&[a.id, a.rank][..], &a.out, &a.acc, &a.proof].concat())).unwrap();
}
/// The table of a step, whether or not it satisfies the circuit, and the checks of the frame that it fails.
pub fn table(
    frames: &Frames,
    key: &W,
    id: u64,
    children: &[&Object],
    root: W,
    app: &dyn App,
    oracle: &mut dyn Oracle,
) -> (Table, Object, Vec<(&'static str, usize)>) {
    let coins = prg(&root, id, frames.dims(frames.spec(id).iota).coins());
    let (mut c, ports, a) = frames.witness(id, &Inputs { key: *key, children, root, trapdoor: None, coins: &coins }, oracle);
    app.fill(&mut c, &ports);
    let faults = c.faults.clone();
    (c.finish(id).0, a, faults)
}
/// Proves a table of a narrow circuit. With force, the prover goes on although the table fails some rows.
pub fn attach(c: &Circuit, key: &W, t: &Table, a: &Object, force: bool) -> Option<Object> {
    let mut p = Prover::new(c.clone());
    p.force = force;
    let coins = |i| c.sh.zk.then(|| Coins::from_key(&c.sh, &[i; 8]));
    let proof = (0..8).find_map(|i| prove(&p, key, t.clone(), coins(i), i).ok())?;
    Some(Object { proof, ..a.clone() })
}
/// The verifier's failed checks and the decider's verdict, in words.
pub fn verdict(frames: &Frames, key: &W, reg: &Registry, a: &Object) -> String {
    let f: Vec<&str> = frames.faults(key, a, &mut Folder::new(reg)).iter().map(|x| x.0).collect();
    let proof = if f.is_empty() { "proof accepted".into() } else { format!("proof fails at {}", f.join(", ")) };
    format!("{proof}; accumulator {}", if frames.decide(a, &mut Folder::new(reg)) { "true" } else { "false" })
}
