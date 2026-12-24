//! The messages of a whole run on the lattice engine, which vectors/lattice-run.txt holds. The run is too slow for
//! builds without optimization, so it stands apart from tests/vectors.rs.
mod common;
#[path = "vectors/whole.rs"]
mod whole;

#[test]
fn a_whole_run_on_the_lattice_engine_gives_its_vectors() {
    whole::held(
        "lattice-run.txt",
        &whole::run::<moulin_unaided::engine::Lattice>("lattice", common::STANDARD, true),
    );
}

#[cfg(feature = "carries")]
#[test]
fn a_whole_run_by_carries_gives_its_vectors() {
    whole::held(
        "carried-run.txt",
        &whole::run::<moulin_unaided::engine::Carried>("carried", common::STANDARD, true),
    );
}
