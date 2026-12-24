//! Cells with a hidden selector and a hidden child, on the base protocol.
pub use base::*;
use prover::circuit::Kv;

pub mod approval;
pub mod cell;
pub mod lineup;
pub mod merge;
pub mod registry;
pub mod sig;
pub mod system;
pub mod wallet;

#[path = "../../../../shared/cell-prototype/sigrows/src/line.rs"]
pub mod line;
#[path = "../../../../shared/cell-prototype/sigrows/src/line_gadget.rs"]
pub mod line_gadget;

/// The name under which the line signature's gadget adds one word to another.
pub trait Acc {
    fn acc(&mut self, o: &Kv);
}
impl Acc for Kv {
    fn acc(&mut self, o: &Kv) {
        self.raw_acc(o)
    }
}
