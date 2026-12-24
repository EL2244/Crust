//! Why a step refuses.

/// The test that failed. No refusal names a party, but a failed column test marks its prover at this party.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A test of the channel or of the engine of moulin-mpc.
    Engine(moulin_mpc::error::Abort),
    /// The task, the set, the key, the store, the count or the approval does not fit.
    Task,
    /// Bytes have another length, or a value lies outside its range.
    Form,
    /// The request does not fit the state, or changes what this party sent or bound.
    State,
    /// The fresh bytes of the call are all zero.
    Bytes,
    /// A handed message has no valid tag. It marks nobody.
    Tag,
    /// A secret does not open its commitment or node.
    Opening,
    /// A member of the set is marked.
    Marked,
    /// The list of marks awaits its write.
    Unwritten,
    /// A column test failed, and its prover is marked. In a set-up the run ends with no mark.
    Column,
    /// K2: the matrix is too long, which happens by chance.
    Matrix,
    /// The own projection does not fit its bits, which happens by chance.
    OwnProjection,
    /// K3: the summed projections are too long.
    Projection,
    /// K4: the early test failed.
    Early,
    /// C7: an opened square is zero or has no root.
    Square,
    /// K9, or its like in a set-up: a lane passes its bound.
    LaneBound,
    /// K9: a lane lies in another class, as after a false claim or a partner's mask that is not 0 modulo P.
    LaneClass,
    /// The check of a tree or of a run of transfers failed.
    Transfer,
    /// The sum of the tie in a set-up is false.
    Tie,
    /// A proof of a score fails.
    Proof,
    /// A test failed that names nobody, or a draw ran out.
    Nobody,
    /// A store or a list of marks fails its tag or its form.
    Faulty,
}

impl From<moulin_mpc::error::Abort> for Abort {
    fn from(why: moulin_mpc::error::Abort) -> Abort {
        Abort::Engine(why)
    }
}

/// Refuses unless a test holds. The verdict is public.
pub fn check(why: Abort, holds: bool) -> Result<(), Abort> {
    if ct::open(holds) { Ok(()) } else { Err(why) }
}

// A refusal ends a run and erases it, so the box and the list that overwrite their blocks stand here too.
#[cfg(not(lean))]
mod wiped;
pub use moulin_mpc::channel::Wiped;
#[cfg(lean)]
pub use std::vec::Vec as WipedVec;
#[cfg(not(lean))]
pub use wiped::WipedVec;
