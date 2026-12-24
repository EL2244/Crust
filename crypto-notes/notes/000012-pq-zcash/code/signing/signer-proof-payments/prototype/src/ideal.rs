//! A proof system that only evaluates the relations: a step is valid if its children are, their circuits are allowed, every
//! term of the exported statements vanishes, and the ports agree. Rules can be switched off, for controls.
use crate::registry::*;
use crate::witness::*;
use crate::Setting;
use circuits::program::{Kind, Part};
use key_proof::text::Check;
use ledger::stamp::Prover;
use ledger::witness::Witness;
use ledger::W;
use prover::node::Spec;
use std::collections::HashMap;

pub struct Object {
    pub id: usize,
    pub out: W,
    pub failed: Vec<Rule>,
}

pub struct Ideal {
    specs: Vec<Spec>,
    parts: HashMap<usize, Vec<Part>>,
    rules: Vec<u64>,
    checks: HashMap<usize, Vec<Check>>,
    pub off: Vec<Rule>,
}

impl Ideal {
    pub fn new(s: &Setting, dir: &str) -> Ideal {
        let specs = fifteen();
        let parts = specs.iter().map(|x| (x.id as usize, parts(dir, x.id as usize))).collect();
        let checks = [MERGER, LINK_ID].map(|i| (i, chk(s, i).check)).into();
        Ideal { specs, parts, rules: rules(dir), checks, off: vec![] }
    }
}

impl Prover for Ideal {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let spec = self.specs.iter().find(|s| s.id == wit.id as u64).unwrap();
        let mut failed = vec![];
        let fits = |(c, ids): (&&Object, &Vec<u64>)| c.failed.is_empty() && ids.contains(&(c.id as u64));
        if children.len() != spec.slots.len() || !children.iter().zip(&spec.slots).all(fits) {
            failed.push(Rule::Child);
        }
        let mut port: HashMap<u32, u64> = (0..4).map(|i| (i, wit.out[i as usize])).collect();
        port.extend(children.iter().enumerate().flat_map(|(j, c)| (0..4).map(move |i| ((4 + 10 * j + i) as u32, c.out[i]))));
        if spec.passes && wit.out != children[0].out {
            failed.push(Rule::Port);
        }
        // inner proofs are taken as given
        for p in self.parts[&wit.id].iter().filter(|p| p.kind == Kind::Relation) {
            for copy in 0..if p.repeated { spec.slots.len() } else { 1 } {
                let (bad, shown) = if p.name == "sig0" {
                    p.check(&|i| wit.sigs[0][i as usize])
                } else {
                    let v = wit.part(&if p.repeated { format!("{}{copy}", p.name) } else { p.name.clone() });
                    p.check(&|i| v.limb(i as usize))
                };
                failed.extend(bad.into_iter().map(|i| match (wit.id, &p.name[..]) {
                    (_, "sig0") => Rule::Chk(self.checks[&wit.id][i]),
                    (LINK_ID, "app") => Rule::Link(self.rules[i]),
                    _ => Rule::Other,
                }));
                for (q, x) in p.ports.iter().zip(shown) {
                    let name = match q.1 {
                        4..14 if p.repeated => q.1 + 10 * copy as u32,
                        100_000.. if p.repeated => q.1 + 100_000 * copy as u32,
                        n => n,
                    };
                    if *port.entry(name).or_insert(x) != x {
                        failed.push(Rule::Port);
                    }
                }
            }
        }
        failed.retain(|r| !self.off.contains(r));
        failed.dedup();
        Object { id: wit.id, out: wit.out, failed }
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        ledger::bytes(&[o.out, [o.id as u64, o.failed.len() as u64, 0, 0]])
    }
}
