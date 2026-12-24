//! Connects a run to the world: the port to the caller, and the process of its participant. The steps of a
//! run reach both through `Line` alone, so each effect of a run goes through one value. The Lean model stops
//! at this file and replays a run from its start on the answers that the line has received.
use core::hint::black_box;
use core::mem::MaybeUninit;
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use std::sync::{Arc, Mutex};

use crate::End;
use crate::engine::DrawKey;
use crate::hash::{Digest, Stream};
use crate::link::{Got, Sent};
use crate::participant::host::Process;
use crate::secret::{Secret, Wiped};

/// Where the steps of a run leave their outgoing values and find incoming ones.
pub struct Port<Out, In>(pub(crate) Arc<Mutex<Slots<Out, In>>>);

type Slots<Out, In> = Wiped<(Option<Out>, Option<In>)>;

impl<Out, In> Port<Out, In> {
    /// Leaves a value for the caller and waits for the caller's answer.
    pub async fn trade(&self, out: Out) -> In {
        self.0.lock().expect("no step panics under this lock").0 = Some(out);
        let answer = || self.0.lock().expect("no step panics under this lock").1.take();
        core::future::poll_fn(|_| answer().map_or(Poll::Pending, Poll::Ready)).await
    }

    /// Leaves a last value, which the caller takes after the steps end early. Only `Line::leave` calls it.
    fn leave(&self, out: Out) {
        self.0.lock().expect("no step panics under this lock").0 = Some(out);
    }
}

/// The steps of a run, written in a row as one future. They run up to each trade and wait there, so each step
/// runs once, in order, and only on the answer to the step before. Dropping them wipes what they hold.
pub struct Steps<Out, In, Done> {
    port: Port<Out, In>,
    future: Pin<Box<dyn Frame<Output = Result<Done, End>> + Send>>,
}

pin_project_lite::pin_project! {
    /// The place of a future. It can hold copies of values that moved out of the future and bytes that came
    /// from the stack, so a wipe overwrites all of it.
    #[project = Held]
    enum Place<F> {
        Live { #[pin] future: F },
        Wiped { zeros: MaybeUninit<F> },
    }
}

trait Frame: Future {
    /// Drops the future where it lies, and writes zeros over its place.
    fn wipe(self: Pin<&mut Self>);
}

impl<F: Future> Future for Place<F> {
    type Output = F::Output;
    fn poll(self: Pin<&mut Self>, context: &mut Context) -> Poll<F::Output> {
        let Held::Live { future } = self.project() else { return Poll::Pending };
        future.poll(context)
    }
}

impl<F: Future> Frame for Place<F> {
    fn wipe(mut self: Pin<&mut Self>) {
        self.set(Self::Wiped { zeros: MaybeUninit::zeroed() });
        black_box(self);
    }
}

impl<Out, In, Done> Drop for Steps<Out, In, Done> {
    fn drop(&mut self) {
        self.future.as_mut().wipe();
    }
}

/// Where the steps stand after a call of `run`: waiting with a value for the caller, or done.
pub enum Stand<Out, Done> {
    Waiting(Out),
    Done(Done),
}

impl<Out, In, Done> Steps<Out, In, Done> {
    pub fn new<F: Future<Output = Result<Done, End>> + Send + 'static>(
        steps: impl FnOnce(Port<Out, In>) -> F,
    ) -> Self {
        // The port and the frame are built on the stack, and their unused bytes take in what lay there, so
        // each is built under a clearing.
        let port = clearing!(Arc::new(Mutex::new(Wiped::new((None, None)))));
        Self {
            future: clearing!(Box::pin(Place::Live { future: steps(Port(port.clone())) })),
            port: Port(port),
        }
    }

    /// Runs on, with the answer to the last trade if there was one. The caller drops the steps once they are
    /// done.
    pub fn run(&mut self, answer: Option<In>) -> Result<Stand<Out, Done>, End> {
        self.port.0.lock().expect("no step panics under this lock").1 = answer;
        // A value that leaves the cleared frames takes its unused bytes along, so waiting steps give none
        // away. Inside the poll, each awaited step is built on the stack and moved into the frame with its
        // unused bytes. So steps on secrets between two rounds run under a clearing of their own. Some copies
        // of shares and keys do not, and what they leave can stay in the frame until it is wiped.
        let (mut done, mut context) = (None, Context::from_waker(Waker::noop()));
        clearing!(_ = self.future.as_mut().poll(&mut context).map(|end| done = Some(end)));
        // The marks of a guard and of a spent draw are read and cleared here, on the thread that ran the steps,
        // so that no mark outlives its steps and fails another run, a coordinator's among them.
        let (found, spent) = (crate::guard::clear(), crate::hash::unspent());
        found?;
        spent?;
        match done {
            Some(done) => done.map(Stand::Done),
            None => self
                .port
                .0
                .lock()
                .expect("no step panics under this lock")
                .0
                .take()
                .map(Stand::Waiting)
                .ok_or(End::NoRun),
        }
    }

    /// What the steps left as they ended early.
    pub fn left(&mut self) -> Option<Out> {
        self.port.0.lock().expect("no step panics under this lock").0.take()
    }
}

/// A participant's line: its port, and its process, which the coordinator's replay of a party lacks.
pub struct Line {
    port: Port<Sent, Got>,
    process: Option<Arc<Process>>,
}

impl Line {
    /// The line of a participant's run.
    pub fn new(port: Port<Sent, Got>, process: Arc<Process>) -> Self {
        Self { port, process: Some(process) }
    }

    /// The line of the coordinator's replay of a party, which draws nothing and stores nothing.
    pub fn bare(port: Port<Sent, Got>) -> Self {
        Self { port, process: None }
    }

    fn process(&self) -> &Process {
        self.process.as_ref().expect("only a party's run draws, stores or decapsulates")
    }

    /// Leaves a message, or None in a round in which the party has no field, and waits for the coordinator's
    /// answer. It never returns an `End` of its own.
    pub(super) async fn trade(&mut self, message: Sent) -> Result<Got, End> {
        Ok(self.port.trade(message).await)
    }

    /// Leaves a last word for the caller, a disclosure or a complaint, as the run ends.
    pub(super) fn leave(&mut self, word: Sent) {
        self.port.leave(word);
    }

    /// A stream of fresh bytes. The step ends here if the source has failed, before any draw or test.
    pub fn fresh(&mut self, purpose: u64) -> Result<Stream, End> {
        self.process().fresh(purpose)
    }

    /// Counts a key of draws with a half of zeros as a failed source, since a fill that was skipped or cut
    /// short leaves it so.
    pub fn filled(&mut self, draws: DrawKey) -> Result<DrawKey, End> {
        self.process().filled(draws)
    }

    /// Whether the disk is known to hold no stored share under this committee hash.
    pub fn lacks(&mut self, committee: &Digest) -> bool {
        self.process().disk.lacks(committee)
    }

    /// Writes a stored share under a new name. It returns true once the bytes are durable.
    pub fn create(&mut self, committee: &Digest, key_share: &[u8]) -> bool {
        self.process().disk.create(committee, key_share)
    }

    /// The secret that an ML-KEM-1024 ciphertext under the host key carries. It panics unless the ciphertext
    /// has 1,568 bytes, which `Test::Encoding` has checked.
    pub fn decapsulate(&mut self, ciphertext: &[u8]) -> Secret<[u8; 32]> {
        crate::participant::host::decapsulate(&self.process().host, ciphertext)
    }
}
