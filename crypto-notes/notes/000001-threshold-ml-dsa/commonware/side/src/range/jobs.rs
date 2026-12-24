//! Long steps, as values that run off the node's thread.

use super::{desk, party};
use crate::ext::{Done, Work};

/// A step that is due. Its seeds stay at one place while it waits.
pub enum Job {
    Step(Box<party::Step>),
    Turn(Box<desk::Turn>),
}

/// Its result.
#[allow(clippy::large_enum_variant)]
pub enum Finished {
    Stepped(party::Stepped),
    Turned(desk::Turned),
}

/// The work that runs the step. A fault sets the mark at once, since a turn drops the result.
pub fn boxed(job: Job) -> Work {
    Work::new(move || match job {
        Job::Step(step) => {
            let mark = step.mark();
            let (stepped, faulty) = step.run();
            if faulty {
                mark.set();
            }
            Finished::Stepped(stepped)
        }
        Job::Turn(turn) => Finished::Turned(turn.run()),
    })
}

/// The result, if it is one of a step of range keys.
pub fn unboxed(done: Done) -> Option<Finished> {
    done.take::<Finished>().ok()
}
