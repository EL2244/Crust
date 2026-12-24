//! Roots of opened squares, with their inverses, which the coordinator alone forms for the square use of
//! PackedReveal (section 3 of the packed form). Each party reveals its share of a square a a for the source a
//! of each sign, and the coordinator returns a root and its inverse. The opened squares are public at the
//! coordinator.
use crate::field::Fp;

/// Writes a root of each square into `roots` and its inverse into `inverses`, at the same index. One call of
/// `Fp::inverse_roots` serves all values.
///
/// Where a value is 0 or not a square, both outputs are 1 and the index of the first such value is the error.
/// The caller makes the square test, Test::SquareOrBit, and a caller that does not stop on it can go on with
/// these values.
pub fn roots(squares: &[Fp], roots: &mut [Fp], inverses: &mut [Fp]) -> Result<(), usize> {
    assert!(
        roots.len() == squares.len() && inverses.len() == squares.len(),
        "one root and one inverse for each value"
    );
    let over = Fp::inverse_roots(squares);
    let mut first = squares.len();
    for i in 0..squares.len() {
        if over[i] == Fp::ZERO {
            roots[i] = Fp::ONE;
            inverses[i] = Fp::ONE;
            if first == squares.len() {
                first = i;
            }
        } else {
            roots[i] = over[i] * squares[i];
            inverses[i] = over[i];
        }
    }
    if first < squares.len() { Err(first) } else { Ok(()) }
}
