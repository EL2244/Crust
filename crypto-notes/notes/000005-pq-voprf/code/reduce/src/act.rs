//! What a reduction asks of its driver after each step (lean/Sylvanite/Spec/Cost/Drive.lean).

use crate::table::Block;
use alloc::vec::Vec;

pub type Msg = Vec<Vec<u8>>;

pub enum Act {
    /// This many uniform words. If the flag is set, the hash calls of the next step are routed.
    Draw(usize, bool),
    /// A call of the challenger's oracle.
    Ask(Msg),
    /// The message comes back as the next input.
    Echo(Msg),
    Put(Vec<u8>, Block),
    Mark,
    Undo,
    /// The answer to the call that is being served.
    Return(Msg),
}
