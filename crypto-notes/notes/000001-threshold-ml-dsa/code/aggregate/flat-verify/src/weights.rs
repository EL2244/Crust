//! Weights and sums that the forms share: Om and Om' of moraine-flat.md, section 5, steps 4 and 5, and the sums
//! of `cl'` in step 2. Module plain follows the text, and module quick gives all but Om' on eight lanes.
use crate::fp::Fp;

pub mod plain;
#[cfg(feature = "vector")]
pub mod quick;
#[cfg(not(feature = "vector"))]
pub use plain::fields_at;
#[cfg(feature = "vector")]
pub use quick::fields_at;
#[cfg(feature = "vector")]
pub use quick::pairs_at;
#[cfg(feature = "vector")]
pub use quick::transform_weights;

/// The product over b of `1 - y_b + y_b base^(2^b)`, which is the sum over x of `eq(y, x) base^x`.
pub fn power_sum(y: &[Fp], base: Fp) -> Fp {
    let (mut product, mut square) = (Fp::ONE, base);
    for b in 0..y.len() {
        product = product * (Fp::ONE - y[b] + y[b] * square);
        square = square * square
    }
    product
}
