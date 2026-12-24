//! The chi step of Keccak.

use crate::{Abb, Field, Product, Result, Shared};
use tf_core::bits::xor_into;

/// Row `i` becomes `x[i] ^ x[i + 2] ^ x[i + 1] * x[i + 2]`, in one round of five ANDs.
///
/// The ANDs are grouped under three scalars, since a backend that uses triples pays once per scalar.
pub fn chi<A: Abb + ?Sized>(abb: &mut A, x: &Shared) -> Result<Shared> {
    assert_eq!(x.rows(), 5);
    let field = Field::Gf2;
    let products = abb.mul(&[
        Product { field, scalar: &x.select_rows([2]), vector: &x.select_rows([1, 3]) },
        Product { field, scalar: &x.select_rows([4]), vector: &x.select_rows([3, 0]) },
        Product { field, scalar: &x.select_rows([0]), vector: &x.select_rows([1]) },
    ])?;
    let mut out = Shared::stack(&[&products[0], &products[1], &products[2]]);
    for (out, x) in out.planes_mut().iter_mut().zip(x.planes()) {
        for i in 0..5 {
            xor_into(out.row_mut(i), x.row(i));
            xor_into(out.row_mut(i), x.row((i + 2) % 5));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use crate::{Abb, clear::Clear};
    use tf_core::BitMatrix;

    #[test]
    fn matches_the_definition_on_every_input() {
        let mut abb = Clear::alone([0; 32]);
        let bit = |i: usize, input: usize| input >> (i % 5) & 1 == 1;
        let inputs = abb.constant(&BitMatrix::from_fn(5, 32, bit));
        let expected = BitMatrix::from_fn(5, 32, |i, x| bit(i, x) ^ (!bit(i + 1, x) & bit(i + 2, x)));
        assert_eq!(abb.chi(&inputs).unwrap().planes(), [expected]);
    }
}
