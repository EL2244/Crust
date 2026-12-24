//! The value proof of the mirror ladder B3, and the base's P for comparison. Both keep BLAKE3 in the circuit.
//! The shape of B3 selects the prover's sponge mode, in which SHAKE256 is the oracle.
use crate::format::*;
use base::{val, Dg};
use prover::circuit::*;
use values::value::{self, relation, Params, Witness};
use values::Suite;

/// The base's relation without St and the trapdoor, under rule L2.
pub const PARAMS: Params = Params { suite: Suite::Standard, d: 15, trapdoor: None };

pub fn circuit(c: &mut Cx, w: &Witness) -> Dg {
    let d = relation(c, &PARAMS, w).digest;
    publish(c, &d);
    val(&d)
}
pub fn format(shape: &Shape) -> Format {
    Format::new(shape, value::ID, |c| {
        circuit(c, &Witness::default());
    })
}

/// P, whose public digest is the statement hash St under the circuit digest REG.
pub const REG: Dg = [1, 2, 3, 4];
pub fn base_circuit(c: &mut Cx, w: &Witness) -> Dg {
    let root = value::circuit(c, &Params::sealed(15), &REG, w);
    value::public(value::ID, &REG, &root)[1..5].try_into().unwrap()
}
pub fn base_format() -> Format {
    Format::new(&Shape::parse(value::SHAPE_15), value::ID, |c| {
        base_circuit(c, &Witness::default());
    })
}
