//! Nanoseconds for one check of a signature by each library, as the table of costs measures it.
//! code/prototypes/timed-changes runs this on builds that differ in the order of functions alone.
use chain_sim::lattice::Library;

fn main() {
    Library::ALL.iter().for_each(|library| println!("{} {}", library.name(), library.measure().0));
}
