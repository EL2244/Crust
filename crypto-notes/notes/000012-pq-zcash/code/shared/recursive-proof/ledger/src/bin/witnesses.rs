//! witnesses DIR [WIDE]: runs the scenario without proofs, and writes every step's witness and the chain for Lean's test.

use ledger::net::Net;
use ledger::stamp::{Host, Prover};
use ledger::witness::Witness;
use ledger::{bytes, scenario, Rng, W};

/// Takes every step as proved, and records it.
struct Recorder(Vec<u64>);
impl Prover for Recorder {
    type Object = W;
    fn step(&mut self, children: &[&W], wit: &Witness) -> W {
        let o = &mut self.0;
        o.extend([wit.id as u64, children.len() as u64, wit.parts.len() as u64, wit.sigs.len() as u64]);
        o.extend(wit.out);
        o.extend(children.iter().flat_map(|c| **c));
        for (name, v) in &wit.parts {
            o.extend([ledger::word(name.as_bytes())[0], v.w.len() as u64, v.n.len() as u64, v.b.len() as u64]);
            o.extend(v.w.as_flattened());
            o.extend(&v.n);
            o.extend(v.b.iter().map(|b| *b as u64));
        }
        for s in &wit.sigs {
            o.push(s.len() as u64);
            o.extend(s);
        }
        wit.out
    }
    /// The evidence is the output itself.
    fn bytes(&self, o: &W) -> Vec<u8> {
        bytes(&[*o])
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let net = Net::test();
    let mut h = Host::new(&net, Recorder(vec![]));
    let mut lane = scenario::ToyLane(Rng::seeded(2));
    let run = scenario::run(&mut h, &mut lane, args.get(2).map_or(70, |x| x.parse().unwrap()), 2);
    std::fs::write(format!("{}/chain.bin", args[1]), run.image(&net)).unwrap();
    std::fs::write(format!("{}/steps.bin", args[1]), h.prover.0.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>())
        .unwrap();
    println!("{} blocks, {} steps", run.blocks.len(), h.steps.len());
}
