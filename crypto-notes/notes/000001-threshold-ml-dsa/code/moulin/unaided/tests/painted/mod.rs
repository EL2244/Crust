//! Sessions whose parties run each call on a painted stack. The paint lasts only through the first steps of a call.
#[path = "../../../mpc/tests/paint/mod.rs"]
mod paint;

use std::cell::Cell;

use moulin_unaided::{Abort, Coordinator, Party, Session, Step};
pub use paint::MOST;

thread_local! {
    static LONGEST: Cell<usize> = const { Cell::new(0) };
}

/// Runs a call of a party, and notes the longest run of paint in a block that it freed.
pub fn painted<T>(call: impl FnOnce() -> T) -> T {
    let (out, longest) = paint::painted(call);
    LONGEST.set(LONGEST.get().max(longest));
    out
}

/// The longest run since this was last asked.
pub fn longest() -> usize {
    LONGEST.take()
}

/// A party's next message on a reply.
pub type Seat<'a> = (Box<dyn FnMut(&[u8]) -> Option<Vec<u8>> + 'a>, Option<Vec<u8>>);

/// The message of a step. A result goes to done.
pub fn message<T>(step: Result<Step<T>, Abort>, done: &mut Option<T>) -> Option<Vec<u8>> {
    match step.unwrap() {
        Step::Send(message) | Step::Last(message) | Step::Store(_, message) => return Some(message),
        Step::Listen => {}
        Step::Done(value) => *done = Some(value),
    }
    None
}

/// A party that has started. It gets each reply first on the context that lacks, if there is one, and must refuse it.
pub fn seat<'a, S: Session + 'a>(
    context: &'a S::Context,
    lacks: Option<&'a S::Context>,
    start: impl FnOnce() -> Result<(Party<S>, Vec<u8>), Abort>,
    done: &'a mut Option<S::AtParty>,
) -> Seat<'a> {
    let (mut party, first) = painted(start).unwrap();
    let next = move |reply: &[u8]| {
        assert!(lacks.is_none_or(|lacks| party.round(lacks, reply).err() == Some(Abort::Task)));
        message(painted(|| party.round(context, reply)), done)
    };
    (Box::new(next), Some(first))
}

/// Carries a session to its end.
pub fn carry<S: Session>(
    mut at: Coordinator<S>,
    context: &S::Context,
    mut seats: Vec<Seat>,
) -> S::AtCoordinator {
    loop {
        for place in at.owing() {
            at.take(place, &seats[place].1.take().unwrap()).unwrap();
        }
        let turn = at.close(context).unwrap();
        for &place in &turn.readers {
            seats[place].1 = seats[place].0(&turn.replies.to(place));
        }
        if let Some(done) = turn.done {
            painted(|| drop(seats));
            return done;
        }
    }
}
