//! The start of a session on the long caps.
use super::*;
use crate::engine::long::Serves;

impl<E: Serves> Prep<E> {
    /// The state before round 1, for a design whose tasks are of a kind that only the long engine serves. Other designs
    /// call new or named, which do not build on that engine, so that no task runs on both lists of constants. The
    /// refusal comes in a build, not in cargo check.
    ///
    /// ```
    /// use moulin_mpc::{engine::long::Lattice, layout::Layout, prep::Prep};
    /// Prep::<Lattice>::long(&Layout::new(2, &[[0, 1]], &[], 3, 0));
    /// moulin_mpc::named_prep!(&Layout::new(2, &[[0, 1]], &[], 3, 0)) as Prep<moulin_mpc::engine::Lattice>;
    /// ```
    /// ```compile_fail,E0080
    /// use moulin_mpc::{engine::long::Lattice, layout::Layout, prep::Prep};
    /// Prep::<Lattice>::new(&Layout::new(2, &[[0, 1]], &[], 3, 0));
    /// ```
    /// ```compile_fail,E0080
    /// use moulin_mpc::{engine::long::Lattice, layout::Layout, prep::Prep};
    /// moulin_mpc::named_prep!(&Layout::new(2, &[[0, 1]], &[], 3, 0)) as Prep<Lattice>;
    /// ```
    ///
    /// This start serves no other lattice engine.
    ///
    /// ```compile_fail,E0599
    /// use moulin_mpc::{engine::Lattice, layout::Layout, prep::Prep};
    /// Prep::<Lattice>::long(&Layout::new(2, &[[0, 1]], &[], 3, 0));
    /// ```
    pub fn long(layout: &Layout) -> Self {
        fresh!(layout)
    }
}
