//! Public linear maps that a design supplies. Such a map makes a node with no inputs of its own kind, and the program
//! calls the map to form the node's shares and to hand its weights down. A map whose two directions disagree fails the
//! final check of an honest run.
use std::sync::Arc;

use super::*;

/// A linear map mod P with public entries, from a vector to a vector.
pub trait Linear: Send + Sync {
    /// The map on a party's shares.
    fn apply(&self, inputs: &[Fp]) -> Secret<Vec<Fp>>;

    /// The transposed map, on the public weights of the outputs.
    fn transpose(&self, outputs: &[Fp]) -> Vec<Fp>;

    /// The inputs that an output reads, or None if it may read them all. The audit of programs asks for them.
    fn reads(&self, output: usize) -> Option<Vec<usize>>;
}

/// The number of a node, its input and its map.
pub(super) struct Outside {
    pub(super) node: usize,
    pub(super) input: Wires,
    pub(super) map: supplied::Supplied,
}

impl Program {
    /// The len outputs of a map on a vector that no longer waits.
    pub fn outside<L: Linear + 'static>(&mut self, input: Wires, len: usize, map: Arc<L>) -> Wires {
        let map = supplied::Supplied::new(map);
        assert!(!self.waits(input), "the input has returned");
        let out = self.node(len, Kind::Lanes, self.inputs.len(), 0, false);
        if self.holds_shares {
            let values = map.apply(&self.shares_of(input));
            self.shares[out.at as usize..].copy_from_slice(&values);
        }
        self.outside.push(Outside { node: self.nodes.len() - 1, input, map });
        out
    }

    /// Adds the weights of node n to those of its input, if a design supplied its map.
    pub(super) fn hand_outside(&self, n: usize, weights: &mut [Fp]) {
        for k in 0..self.outside.len() {
            if self.outside[k].node == n {
                let (out, len) = (self.nodes[n].out as usize, self.nodes[n].len as usize);
                let (input, back) =
                    (self.outside[k].input, self.outside[k].map.transpose(&weights[out..out + len]));
                assert!(back.len() == input.len(), "one weight for each input");
                for i in 0..back.len() {
                    let wire = input.wire(&self.lists, i);
                    weights[wire] = weights[wire] + back[i];
                }
            }
        }
    }
}

/// The pointer to a map. Aeneas reads no trait object, so a model by hand reads this type as the map's two functions.
mod supplied {
    use super::*;

    pub struct Supplied(Arc<dyn Linear>);

    impl Supplied {
        pub fn new<L: Linear + 'static>(map: Arc<L>) -> Self {
            Self(map)
        }

        pub fn apply(&self, inputs: &[Fp]) -> Secret<Vec<Fp>> {
            self.0.apply(inputs)
        }

        pub fn transpose(&self, outputs: &[Fp]) -> Vec<Fp> {
            self.0.transpose(outputs)
        }

        #[cfg(any(test, feature = "testing"))]
        pub fn reads(&self, output: usize) -> Option<Vec<usize>> {
            self.0.reads(output)
        }
    }
}
