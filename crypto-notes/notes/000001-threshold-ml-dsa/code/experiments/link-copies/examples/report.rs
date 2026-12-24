//! Prints the report for nunatak or serac.
use link_copies::{each, nunatak, serac};

fn print<A: Sync>(items: &[A], play: fn(&A) -> String) {
    items.chunks(1).for_each(|x| println!("{}", each(x, play)[0]));
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("nunatak") {
        print(&nunatak::SETTINGS, nunatak::play);
        print(&nunatak::SEALS, nunatak::seals);
    } else {
        print(&serac::SETTINGS, serac::play);
        print(&serac::SEALS, serac::seals);
    }
}
