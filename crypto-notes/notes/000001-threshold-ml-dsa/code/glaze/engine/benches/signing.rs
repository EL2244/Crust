//! Rows of Glaze on the coins of the lattice engine: the cells and words of the benchmark of glaze, under its designs.
//! Each key uses up a pool of one full layout, once unless repeats= says more. The word blocks= sets another size, and
//! signatures= counts in a quick run alone. A first signature takes a pool of six blocks.
//! Each pool expands the engine's reference string at each party. A cell takes 5 to 20 minutes on a thread for each
//! signer, by estimate.
//! cargo bench -p glaze-engine --bench signing [-- quick | T-of-N ...]
#[allow(dead_code)]
#[path = "../../core/benches/cells/mod.rs"]
mod cells;
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod engine;

use engine::glaze_run as common;

fn main() {
    let (make, attempts) = (engine::prepare, Some(moulin_mpc::layout::SLOTS));
    cells::run(&cells::measure::Source { name: "engine", make, attempts, first: (6, 1) });
}
