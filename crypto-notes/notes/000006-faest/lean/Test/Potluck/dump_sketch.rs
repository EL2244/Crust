//! Prints a tree, its sketch and a release, one case per line, for Static.lean. See run.sh.
#![allow(dead_code)]
#[path = "../src/node_code.rs"]
mod node_code;
use faest::{Params, challenge::Chall3, tree::Tree};
use node_code::NodeCode::Sketch;
use tf_core::{BitMatrix, Gf128, Prg};

fn list(values: &[Gf128]) -> String {
    Vec::from_iter(values.iter().map(|x| x.to_u128().to_string())).join(",")
}

fn main() {
    let mut coins = Prg::new([7; 32]);
    for name in ["EM-128f", "EM-128s"] {
        let params = Params::from_name(name).unwrap();
        for bits in [0, u128::MAX, coins.gf128().to_u128()].map(|bits| bits >> params.w_grind()) {
            let (iv, chall3) = (coins.bytes(), Chall3::from_bytes(params, bits.to_le_bytes()).unwrap());
            let tree = Tree::expand(params, coins.gf128(), &iv);
            let sketch = Sketch.encode(params, &BitMatrix::from_elements(&tree.nodes[1..]));
            let released = Sketch.release(params, chall3, |rows| sketch.select_rows(rows).to_elements());
            let (iv, nodes, sketch) = (u128::from_le_bytes(iv), list(&tree.nodes[1..]), list(&sketch.to_elements()));
            println!("{name} {iv} {bits} {nodes} {sketch} {}", list(&released));
        }
    }
}
