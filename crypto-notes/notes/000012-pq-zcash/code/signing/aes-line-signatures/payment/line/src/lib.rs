//! The line signature and its circuits, compiled from the cell prototype's sources against the BLAKE3 proof system.
use base::*;
use prover::circuit::Kv;

#[path = "../../../../../shared/cell-prototype/sigrows/src/line.rs"]
pub mod line;
#[path = "../../../../../shared/cell-prototype/sigrows/src/line_gadget.rs"]
pub mod line_gadget;

/// The cell prototype's name for adding one word to another in place.
trait Acc {
    fn acc(&mut self, o: &Kv);
}
impl Acc for Kv {
    fn acc(&mut self, o: &Kv) {
        self.raw_acc(o)
    }
}
