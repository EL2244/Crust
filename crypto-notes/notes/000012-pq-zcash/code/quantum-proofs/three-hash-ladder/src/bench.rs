//! The proofs of the page's tables, each with a sample witness.
use crate::authority::*;
use crate::format::*;
use crate::{mirror, value};
use base::{Dg, Rng};
use prover::circuit::*;

pub struct Case {
    pub name: &'static str,
    pub format: Format,
    /// runs the circuit on the sample, and returns the public digest
    pub run: Box<dyn Fn(&mut Cx) -> Dg>,
}

pub fn cases() -> Vec<Case> {
    let mut r = Rng::new(1);
    let policies = [[r.dg(), r.dg()]];
    let [a, b] = [values::value::Params::sealed(15), mirror::PARAMS]
        .map(|p| values::sample::cells(&p, &mut r, &policies, 9).remove(0));
    let mut v = vec![Case { name: "P", format: mirror::base_format(), run: Box::new(move |c| mirror::base_circuit(c, &a)) }];
    for name in ["PK", "PK-unseeded"] {
        let w = value::cells(&mut r, &policies, 9).remove(0);
        let format = value::format(&keccak_shape(shape(name)));
        v.push(Case { name, format, run: Box::new(move |c| value::circuit(c, &w)) });
    }
    let format = mirror::format(&Shape::parse(shape("B3")));
    v.push(Case { name: "B3", format, run: Box::new(move |c| mirror::circuit(c, &b)) });
    for (name, ring, r) in [("AK-F2", Ring::Product, 2), ("AK-F4", Ring::Product, 4), ("AK-S2", Ring::Shared, 2), ("AK-S4", Ring::Shared, 4)] {
        let (format, a) = Authority::new(ring, r, shape(name));
        let w = a.sample(1, 2, 3, 1).1;
        v.push(Case { name, format, run: Box::new(move |c| a.circuit(c, &w)) });
    }
    v
}

impl Case {
    /// Makes the witness and the proof, and returns the public digest and the proof, with a new attempt after challenges that are not good.
    pub fn prove(&self, r: &mut Rng) -> (Dg, Vec<u64>) {
        (0..8).find_map(|_| {
            let mut d = [0; 4];
            let w = self.format.witness(|c| d = (self.run)(c));
            Some((d, self.format.prove(w, &r.dg())?))
        }).expect("a valid witness")
    }
}
