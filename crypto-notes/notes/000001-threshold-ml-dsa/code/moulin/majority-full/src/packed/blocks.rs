//! Linear maps of a packed batch on vectors of wires. `across_units` applies the Paley matrix across the 44
//! units of a block, as in the Block algorithm of the signing layer (section 4.1). `by_coefficient` puts the
//! values of a vector held by slot into the order of their coefficients, following the layout of section 1 of
//! the packed form.
use crate::field::Fp;
use crate::hadamard::{PALEY, pal};
use crate::program::{By, Program, Wires};

/// Applies the Paley matrix `PALEY` across the 44 units of a vector of wires, in the same way at each place
/// of a unit. Place i of unit u is wire c u + i, and the output has the same order.
pub fn across_units(program: &mut Program, x: Wires, c: usize) -> Wires {
    assert!(x.len() == PALEY * c, "a block has 44 units of c polynomials");
    let mut inputs = Vec::with_capacity(PALEY);
    for b in 0..PALEY {
        let (mut wires, mut factors) = (Vec::with_capacity(PALEY * c), Vec::with_capacity(PALEY * c));
        for a in 0..PALEY {
            for i in 0..c {
                wires.push(program.at(x, c * b + i));
                factors.push(Fp::from_i64(pal(a, b)));
            }
        }
        let (wires, factors) = (program.list(&wires), program.keep(&factors));
        inputs.push((wires, By::kept(Fp::ONE, factors)));
    }
    program.lanes(&inputs)
}

/// Returns the first 256 coefficients of each unit in the order of their coefficients, from a vector held by
/// slot with packing factor `k`. Slot s of value j is at place k j + s. Value c u + i is polynomial i of unit
/// u, and its slot s holds coefficient c s + i. Coefficients from 256 on are spare and are left out.
pub fn by_coefficient(program: &mut Program, x: Wires, k: usize, c: usize) -> Wires {
    let units = x.len() / (k * c);
    assert!(
        x.len() == units * k * c && c * k >= 256,
        "a vector by slot holds whole units of 256 coefficients or more"
    );
    let mut wires = Vec::with_capacity(256 * units);
    for u in 0..units {
        for q in 0..256 {
            let (i, s) = (q % c, q / c);
            wires.push(program.at(x, k * (c * u + i) + s));
        }
    }
    program.list(&wires)
}
