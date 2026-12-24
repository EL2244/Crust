//! The memory and the time of Derive in the builds that have the registered form. The cells 64, 1024, 4096 and 16384
//! fill their classes with keys, and 4097 is the shortest list of the largest class. The runner spreads jobs over all
//! processors, in a build that calls it.
#[path = "../../../registry/examples/support/cost.rs"]
mod cost;
#[path = "../../tests/kit/mod.rs"]
mod kit;

use flat_verify::registered::KeyTable;
use kit::*;

pub fn main() {
    let build = format!("category {CATEGORY}, feature vector {}", cfg!(feature = "vector"));
    cost::each(&["64", "1024", "4096", "4097", "16384"], &build, |cell| {
        let keys = listed(cell.parse().unwrap());
        let call = |_| KeyTable::derive(&keys, &Threads).unwrap();
        let id = cost::report(&format!("Derive, {cell} keys"), cost::runs(), call).id();
        // The 64 keys are those of a published set.
        for set in SETS.into_iter().filter(|set| set.0 == Form::Registered && set.2 == keys.len()) {
            assert!(matches!(published(set).verifier, Verifier::Registered { id: known, .. } if known == id));
            println!("    the identifier is the published one")
        }
    })
}
