//! Integers that stand for values mod P with lazy reduction, which the transforms of the check take. Sums and
//! differences stay exact while values have size below 2^53. `times` and `least` give the centred residue mod P.
mod integer;

pub use integer::Held;
