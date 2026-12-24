use super::*;
use crate::bgv::places;
use crate::kernel::exponent;
use crate::plaintext::ROWS;

/// The diagonals come from one row of values. The full encoding gives the same plaintexts.
#[test]
fn the_diagonals_are_those_of_the_full_encoding() {
    let circuit = Circuit::new();
    let full = |k: usize, turn: usize| {
        // Slot e of diagonal k holds psi^(e a / giant), where a is the index of the slot at e times baby.
        let (giant, baby) = (five(16 * (k / 16 % 8)) * [1, 511][k / 128] % 512, five(k % 16));
        let inverse = (1..512).find(|x| x * giant % 512 == 1).unwrap();
        let index = |e: usize| (0..ROW).find(|&a| exponent(slot_of(a)) == e * baby % 512).unwrap();
        let value = |i: usize| circuit.slots.psi[(exponent(i) * inverse * index(exponent(i)) + turn) % 512];
        let values: Vec<Slot> = (0..ROW).map(value).collect();
        let all = circuit.slots.encode(&values.repeat(ROWS), circuit.cx.power(FULL));
        circuit.cx.plain(&all, TO_COEFFICIENTS).slots.to_vec()
    };
    let equal = |k: usize, turn: usize| {
        let at = |j: usize| {
            circuit.diagonals[k].slots[(j / DEGREE * 4 + class_of(j % DEGREE / ROW)) * ROW + j % ROW]
        };
        full(k, turn).iter().enumerate().all(|(j, &x)| x == at(j))
    };
    assert_eq!(places(TO_COEFFICIENTS, 0).len(), 7);
    assert!([0, 1, 17, 77, 128, 200, 255].into_iter().all(|k| equal(k, 0)));
    assert!(!equal(77, 1), "control: other values give another plaintext");
}
