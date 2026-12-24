//! The runs of a party's process as one value: what each run reads beside its line, how its link is built,
//! and its steps.
//!
//! The runs are key generation, a batch, the old and the new side of resharing, and a signing session. The
//! Lean model treats a waiting run as these steps, replayed on the replies that its line has received.
use std::sync::Arc;

use crate::batch::{self, Prepared, Ready};
use crate::key_share::{Committee, KeyShare};
use crate::link::{Base, Line, Link, placed};
use crate::quorum::Quorum;
use crate::resharing::{self, approval::Joining};
use crate::signing::{self, Signing};
use crate::task::Task;
use crate::{End, key};

/// What a run reads beside its line: its task, its place among the parties of the task, and what its kind of
/// run needs.
#[allow(clippy::large_enum_variant)]
pub enum Duty {
    Key {
        task: Task,
        place: usize,
        committee: Committee,
    },
    Batch {
        task: Task,
        place: usize,
        key_share: KeyShare,
    },
    Reshare {
        task: Task,
        place: usize,
        key_share: KeyShare,
        new: Committee,
    },
    Join {
        task: Task,
        place: usize,
        joining: Joining,
    },
    /// A signing session on a ready batch, on the base formed from the attempts and the message of its
    /// opening.
    Signing {
        base: Base,
        signing: Signing,
    },
}

/// What a run ends with.
pub enum Done {
    /// The report of a key generation, or of a new party after resharing.
    Key(Vec<u8>),
    Batch(Box<Ready>),
    /// The last message of a signing session, which holds the shares of round 6. It is present only if some
    /// attempt passed the pick and opened b = 1.
    Signing(Option<Vec<u8>>),
    /// The last message of an old party in a resharing.
    Reshared(Vec<u8>),
    /// The last message of a helper of a packed batch, the echo committed.
    Helped(Vec<u8>),
}

/// Builds the link of a run on its line. A batch takes the pairwise keys of its stored share, key generation
/// and resharing start with none, and a signing session reuses the link of its base.
pub fn link_of(line: Line, duty: &Duty) -> Result<Link, End> {
    Ok(match duty {
        Duty::Key { task, place, committee } => {
            Link::new(line, Arc::new(Quorum::of(task, committee, None)), *place, Arc::default())
        }
        Duty::Batch { task, place, key_share } => {
            let quorum = Arc::new(Quorum::of(task, &key_share.committee, None));
            let keys = Arc::new(placed(key_share.keys.clone(), &quorum));
            Link::new(line, quorum, *place, keys)
        }
        Duty::Reshare { task, place, key_share, new } => Link::new(
            line,
            Arc::new(Quorum::of(task, &key_share.committee, Some(new))),
            *place,
            Arc::default(),
        ),
        Duty::Join { task, place, joining } => Link::new(
            line,
            Arc::new(Quorum::of(task, &joining.old, Some(&joining.new))),
            *place,
            Arc::default(),
        ),
        Duty::Signing { base, .. } => base.link(line),
    })
}

/// Runs the steps of a run on its link, up to its end.
pub async fn run(link: &mut Link, duty: Duty) -> Result<Done, End> {
    match duty {
        Duty::Key { task, committee, .. } => Ok(Done::Key(key::generate_on(link, &task, committee).await?)),
        Duty::Batch { task, key_share, .. } => Ok(match batch::prepare_on(link, &task, key_share).await? {
            Prepared::Ready(ready) => Done::Batch(ready),
            Prepared::Helped(last) => Done::Helped(last),
        }),
        Duty::Reshare { task, key_share, new, .. } => {
            Ok(Done::Reshared(resharing::reshare_old(link, &task, key_share, new).await?))
        }
        Duty::Join { task, joining, .. } => Ok(Done::Key(resharing::join_on(link, &task, joining).await?)),
        Duty::Signing { signing, .. } => Ok(Done::Signing(signing::sign_on(link, signing).await?)),
    }
}
