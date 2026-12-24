//! Why a session ends early. A party that aborts sends nothing more in that session, and learns no culprit. Under
//! Party::round one refusal ends nothing: Task on a context that does not serve the session, which comes before the
//! reply is read and is no check of the specification.

/// The check that failed, with its number in the specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// C1: the task does not fit the committee, the share, the consent or the reference string.
    Task,
    /// C2: a list does not hold what this party sent.
    OwnEntry,
    /// C3: a reply has the wrong length, or a value out of range.
    Form,
    /// C4: a signature or an echo's tag is false, or values that must agree differ, such as handed seeds.
    Echo,
    /// C5: an opening does not meet its commitment.
    Opening,
    /// C6: the shares of a MAC check value do not sum to zero.
    MacCheck,
    /// C7: an opened square, cube or bit is not of its kind.
    OpenedValue,
    /// C7: too few candidate masks were in range, which happens by chance.
    FewCandidates,
    /// C8: a key or a ciphertext fails FIPS 203's input check, or a key is blank.
    KemKey,
    /// C9: the dealt shares mod P lie on no polynomial of degree below T.
    DegreeModP,
    /// C10: the key fails the key test or the range test on t, which happens by chance.
    KeyRefused,
    /// C11: the dealt shares mod q lie on no polynomial of degree below T.
    DegreeModQ,
    /// C12: the request names another batch or message, or attempts that are not left.
    Request,
    /// C13 (E1): the joint product key or its rest is out of range.
    JointKey,
    /// C13 (E2): the summed projections are too long.
    Projection,
    /// C13 (E5): a summed response or error is out of range.
    Response,
    /// C13 (E5): a claim does not meet the responses.
    Claim,
    /// C13 (E6): the projections do not meet the linking claims.
    Link,
    /// C13 (E7): an opened value is false.
    Openings,
    /// C13 (E3): this party's own terms left their range, which happens by chance.
    OwnTerms,
    /// C13 (E2): this party's own projections are too long, which happens by chance.
    OwnProjection,
    /// C13 (E4, E5): this party's own response left its range, which happens by chance.
    OwnResponse,
    /// A draw by rejection ran out of words.
    Draw,
    /// The coordinator got a message of the wrong form, or from a party that owes none.
    Message,
    /// The call does not fit the state of the session.
    OutOfTurn,
}

impl Abort {
    /// Whether an honest session can end so. Some rare honest ends give false: a zero in C7, or a sum past
    /// P/2 in C11. A cheater or the coordinator can force an end that gives true, so it shows no honesty.
    /// A new start takes new seeds and is a session of its own, with its own consent if its kind needs one.
    pub fn by_chance(self) -> bool {
        matches!(
            self,
            Abort::FewCandidates
                | Abort::KeyRefused
                | Abort::OwnTerms
                | Abort::OwnProjection
                | Abort::OwnResponse
        )
    }
}

/// Ends the session unless a check holds. An abort is public.
pub fn check(abort: Abort, holds: bool) -> Result<(), Abort> {
    if ct::open(holds) { Ok(()) } else { Err(abort) }
}

/// The value that a stage left for a later one. Its absence means that calls came out of turn.
pub fn due<T>(value: Option<T>) -> Result<T, Abort> {
    match value {
        Some(value) => Ok(value),
        None => Err(Abort::OutOfTurn),
    }
}

/// The same for a borrow of the value.
#[macro_export]
macro_rules! held {
    ($value:expr) => {
        match $value {
            Some(value) => value,
            None => return Err($crate::error::Abort::OutOfTurn),
        }
    };
}
pub use held;
