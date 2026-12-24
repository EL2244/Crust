//! Runs the design's sync step on one path of an epoch tree.

use crate::prime_tree::Path;
use crate::Word;
use prime_rows::gadgets::{hd, hroot, hx, nw, val, Cx, SEG, Z};
use prime_rows::history::{shut, sync, Gap, Gw};

/// Whether the step's constraints hold, and give the header which says that `x` is absent from the
/// epoch with this root.
pub fn accepts(root: &Word, path: &Path, x: &Word) -> bool {
    let epoch = 9;
    let gap = Gap { z: path.leaf, up: path.up.clone(), lo: Z, e: epoch, x: *x, fin: Z };
    let mut circuit = Cx::native();
    let output = sync(&mut circuit, 2, None, &Gw { g: vec![gap], ..Default::default() });
    let chain = hx("sq", &[&hx("s0", &[&nw(epoch)]), x]);
    let header = hd(SEG, [epoch, epoch + 1, 0], [Z, shut(&Z, epoch, root, &Z), chain, Z, Z]);
    circuit.ok && val(&output) == hroot(&header)
}
