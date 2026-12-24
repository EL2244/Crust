//! The state that the coordinator's steps hold: the port on which they wait for each round, the steps as they
//! wait between rounds, the flag that a batch shares with its signing sessions, and the threads of a replay
//! after a disclosure (Algorithm 10 of specs/moulin-majority.md).
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Mutex};

use super::{Coordinator, Finished, Inbound, Job, Outbound, Relay, join, run};
use crate::End;
use crate::batch::replayed_on;
use crate::hash::Digest;
use crate::link::{Got, Line, Link, Port, Sent, Stand, Steps};
use crate::packed::deal::PackedDeals;
use crate::plan::Finding;
use crate::quorum::Quorum;
use crate::replay::{First, Inquiry, Sides, Waiting};
use crate::secret::Secret;
use crate::task::Task;

/// The port through which the coordinator's steps exchange rounds, and the place where they leave the
/// findings of their tests.
pub struct Channel {
    port: Port<Outbound, Inbound>,
    left: Arc<Mutex<Finding>>,
}

impl Channel {
    /// Sends the outbound fields of a round and waits until the round is received.
    pub async fn trade(&mut self, outbound: Outbound) -> Result<Inbound, End> {
        Ok(self.port.trade(outbound).await)
    }

    /// Leaves the findings of tests, for the coordinator to take once the steps stand still.
    pub fn leave(&mut self, found: Finding) {
        join(&mut self.left.lock().expect("no step panics under this lock"), found);
    }
}

/// The steps of a run or a signing session at the coordinator, as they wait between rounds.
pub struct Course {
    steps: Steps<Outbound, Inbound, Finished>,
    left: Arc<Mutex<Finding>>,
}

impl Course {
    /// Starts the steps of `job` from the run identifier and the transcript hash in `start`.
    pub fn new(quorum: Arc<Quorum>, start: [Digest; 2], job: Job) -> Self {
        Self::on(quorum, start, async |mut relay| run(&mut relay, job).await)
    }

    /// Starts these steps on a new relay.
    pub fn on<F>(quorum: Arc<Quorum>, [rid, digest]: [Digest; 2], steps: impl FnOnce(Relay) -> F) -> Self
    where
        F: Future<Output = Result<Finished, End>> + Send + 'static,
    {
        let left: Arc<Mutex<Finding>> = Arc::default();
        let relay = |port| Relay::new(Channel { port, left: left.clone() }, quorum, rid, digest);
        Self { steps: Steps::new(|port| steps(relay(port))), left }
    }

    /// Runs the steps on to the next round or to the end, on the inbound fields of the last round if there
    /// are any.
    pub fn run(&mut self, inbound: Option<Inbound>) -> Result<Stand<Outbound, Finished>, End> {
        self.steps.run(inbound)
    }

    /// Takes the findings that the steps have left since the last call.
    pub fn left(&mut self) -> Finding {
        core::mem::take(&mut *self.left.lock().expect("no step panics under this lock"))
    }
}

/// A flag that is raised once and stays raised, which a batch shares with its signing sessions. Each holder
/// knows whether it was the first to raise it.
pub struct Flag {
    shared: Arc<AtomicBool>,
    first: bool,
}

impl Flag {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self { shared: Arc::default(), first: false }
    }

    pub fn raise(&mut self) {
        self.first |= !self.shared.swap(true, Relaxed);
    }

    pub fn raised(&self) -> bool {
        self.shared.load(Relaxed)
    }

    /// Whether another holder was the first to raise the flag.
    pub fn raised_apart(&self) -> bool {
        self.raised() && !self.first
    }

    /// Returns the same flag, for a signing session.
    pub fn share(&self) -> Self {
        Self { shared: self.shared.clone(), first: false }
    }
}

/// The steps of a party as the coordinator runs them again, on the nonce that the party listed and the seeds
/// and keys that it disclosed.
pub struct Replay(Steps<Sent, Got, ()>);

impl Replay {
    pub fn new(
        task: Task,
        quorum: Arc<Quorum>,
        params: usize,
        place: usize,
        nonce: Vec<u8>,
        seeds: Secret<Vec<u8>>,
        keys: Vec<u8>,
        deals: Option<Arc<PackedDeals>>,
    ) -> Self {
        Self(Steps::new(async move |port| {
            let mut link = Link::replaying(Line::bare(port), quorum, place, &keys, deals);
            replayed_on(&mut link, &task, params, nonce, seeds).await
        }))
    }

    pub fn run(&mut self, answer: Option<Got>) -> Result<Stand<Sent, ()>, End> {
        self.0.run(answer)
    }
}

/// The work of a replay, which takes one party after another until none is left. Several threads may call it
/// at once.
pub type Work<'a> = &'a (dyn Fn() + Sync);

/// Replays the parties with work that the given function may run on several threads. Once the function has
/// returned, the calling thread replays the parties that are left.
struct SideBySide<'a>(&'a dyn Fn(Work));

impl Sides for SideBySide<'_> {
    fn follow(&self, inquiry: &Inquiry, parties: Vec<Option<Waiting>>) -> Vec<usize> {
        let left = Mutex::new(Vec::from_iter(parties.into_iter().flatten().enumerate()));
        let first = Mutex::new(First::new(inquiry));
        let work = || loop {
            let Some((place, party)) = left.lock().expect("no step runs under this lock").pop() else {
                break;
            };
            let last = first.lock().expect("no step runs under this lock").round;
            let differs = inquiry.follow(party, place, last);
            first.lock().expect("no step runs under this lock").note(place, differs);
        };
        self.0(&work);
        work();
        let mut places = first.into_inner().expect("no step runs under this lock").places;
        places.sort_unstable();
        places
    }
}

impl Coordinator {
    /// Does the same as `finding`, but lets `side_by_side` run the work of the replay on several threads.
    pub fn finding_by(&mut self, late: bool, side_by_side: &dyn Fn(Work)) -> Finding {
        self.finding_on(late, &SideBySide(side_by_side))
    }
}
