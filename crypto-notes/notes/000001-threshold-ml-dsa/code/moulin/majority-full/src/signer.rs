//! The state machines of majority Moulin's parties and coordinator, with one type for each step.
//!
//! A [Signer] is one party's process, and a [Session] is one run at the coordinator. Both work on bytes: the
//! caller carries each message to the coordinator and each [Reply] back. examples/demo.rs and
//! tests/support/mod.rs show a whole caller.
mod party;
mod session;
mod values;

pub use party::{Batch, Next, Run, Signer};
pub use session::{Outcome, Party, ReadyBatch, Session};
pub use values::{Asks, GroupKey, Holding, HostKey, HostSeed, Kept, Message, Opening, PublicKey};
pub use values::{Committee, Report, Reported, Signature, Signed, Task, Title, resharing_word};

pub use crate::error::{Error, Refusal};
pub use crate::task::VERSION;
pub use crate::{Disk, Filled, Finding, Pick, Plan, Reply, Secret};

/// The longest task, opening, message, report or part of a reply in bytes, except an opening that holds a
/// long message. A host refuses longer input before it allocates memory for it.
pub const LONGEST: usize = (1 << 24) + (1 << 15);
