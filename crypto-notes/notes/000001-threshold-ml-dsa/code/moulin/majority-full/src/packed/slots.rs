//! Reads the slots of a PackedReveal (section 3 of the packed form). Each party of S sends one value of each
//! polynomial, and the coordinator reads the k slots from all m values, through the polynomial of degree m -
//! 1 that they fix. The weights are public and fixed for a shape, so a read costs one product for each party,
//! slot and value.
use super::shape::Shape;
use crate::field::Scalar;
use crate::shamir::{lagrange, numbers};

/// The Lagrange weights of the parties of S at each slot.
pub struct SlotReader<F> {
    /// One list for each slot, of the weights of the parties of S in their order.
    weights: Vec<Vec<F>>,
}

impl<F: Scalar> SlotReader<F> {
    pub fn new(shape: &Shape) -> Self {
        let (parties, slots) = (numbers(shape.parties()), shape.slot_points::<F>());
        let mut weights = Vec::with_capacity(slots.len());
        for s in 0..slots.len() {
            weights.push(lagrange(&parties, slots[s]));
        }
        Self { weights }
    }

    /// Adds the weighted values of the party at this place of S to the sums of a PackedReveal as its message
    /// is received, so that the coordinator keeps only the sums. `sums` holds slot s of value v at index k v
    /// + s, and holds the slot values once all parties have been added.
    pub fn fold(&self, place: usize, values: &[F], sums: &mut [F]) {
        let k = self.weights.len();
        assert_eq!(sums.len(), values.len() * k, "the slots of each value have a place");
        let mut weight = Vec::with_capacity(k);
        for s in 0..k {
            weight.push(self.weights[s][place]);
        }
        for v in 0..values.len() {
            for s in 0..k {
                sums[k * v + s] = sums[k * v + s] + weight[s] * values[v];
            }
        }
    }
}
