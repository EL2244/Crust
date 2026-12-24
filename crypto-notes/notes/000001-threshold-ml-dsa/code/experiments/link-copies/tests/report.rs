//! A part of each stored report runs again.
use link_copies::{each, nunatak, serac};

fn stored<A: Sync>(report: &str, items: &[A], play: fn(&A) -> String) {
    for line in items.chunks(1).map(|x| each(x, play).remove(0)) {
        assert!(report.lines().any(|x| x == line), "{line}");
    }
}

#[test]
fn nunatak_on_cores() {
    stored(include_str!("../runs/nunatak.txt"), &nunatak::SETTINGS[8..9], nunatak::play);
    stored(include_str!("../runs/nunatak.txt"), &nunatak::SEALS, nunatak::seals);
}

#[test]
fn serac() {
    stored(include_str!("../runs/serac.txt"), &serac::SETTINGS[..1], serac::play);
    stored(include_str!("../runs/serac.txt"), &serac::SEALS, serac::seals);
}
