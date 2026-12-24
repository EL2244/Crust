//! The engine for large groups, under all rules of the crate: a given wire whose shape asks for more than a pass grants.
#[path = "../../../large-engine/tests/common/mod.rs"]
mod engine;

use attacks_frazil::{each, outcome};
use engine::{Play, batch, honest, planes, share};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Bit, Ring};
use large_engine::keys;
use large_engine::points::Terms;
use large_engine::program::{Form, Program, Shape, To};

/// The dealers of a chosen wire with lanes each put one bit in all lanes and slots, and a cheater may flip one lane. A
/// second batch gives this wire as one with equal slots, and keeps its product with a bit of a key.
fn given(&(n, f, flip, key): &(usize, usize, u64, u64)) -> String {
    let t = Terms::most(n, f);
    let mut p = Program::new(&t);
    let x = p.chosen(Ring::Bit, Shape::Lanes, 1, 1);
    p.keep(Form { linear: Some(x), ..Form::default() });
    let first = p.finish().unwrap();
    let mut p = Program::new(&t);
    let [a, k] = [0, 1].map(|_| p.given(Ring::Bit, Shape::Equal, 1));
    p.keep_values(Form { products: vec![(a, k)], ..Form::default() }, To::Same(Shape::OnePlain));
    let (second, keys, m) = (p.finish().unwrap(), keys::deal(&t, &[5; 64]), &mut Meter::new(n));
    let bits =
        |j: usize| (0..4 * t.slots).map(|v| vec![1 ^ (flip & (j == 0 && v == 1) as u64)]).collect::<Vec<_>>();
    let chosen = (0..n).map(|j| (vec![], vec![planes::<Bit>(&bits(j))])).collect();
    let runs = honest(m, &keys, &first, chosen, Seeds::Fixed("first"));
    let points = share::<Bit>(&t, &[vec![key]], 1).into_iter().zip(&runs);
    let wires = points.map(|(k, run)| (vec![run.output(x).unwrap().clone(), k], vec![])).collect();
    let ends = batch(m, &keys, &second, wires, Seeds::Fixed("second"), Play::default());
    let end = if ends.is_ok_and(|x| x.iter().all(Result::is_ok)) { "all pass" } else { "refused" };
    format!(
        "{n} holders, f = {f}, flipped lanes {flip}, key bit {key}: the first batch passes, the second: {end}"
    )
}

#[test]
fn a_shifted_wire_given_as_equal() {
    let all = [(7, 2), (25, 8)].map(|(n, f)| [(n, f, 0, 0), (n, f, 0, 1), (n, f, 1, 0), (n, f, 1, 1)]);
    outcome("large-given-domain", &each(all.as_flattened(), given));
}
