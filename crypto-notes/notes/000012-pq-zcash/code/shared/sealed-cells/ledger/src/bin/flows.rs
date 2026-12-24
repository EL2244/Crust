//! flows DESIGN KEM [LATER]: the honest histories on real proofs, or a chain that moves from DESIGN to LATER at a new branch.
use sc_ledger::{flows, setups, with_kem, world::BRANCH};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let s = setups::real(&a[1], 4);
    with_kem!(a[2].as_str(), K => match a.get(3) {
        None => flows::all::<K>(&s, &mut |n, l| println!("{} {} {n}: {l}", a[1], a[2])),
        Some(later) => println!("{} {} upgrade: {}", a[1], a[2], flows::upgrade::<K>(&s, &setups::real_on(later, 4, BRANCH + 1))),
    });
}
