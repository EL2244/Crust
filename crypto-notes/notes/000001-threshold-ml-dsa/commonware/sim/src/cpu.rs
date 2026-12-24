//! Processor time on a simulated clock.
//!
//! On the deterministic runtime a task takes no time. Here each validator has a set number of cores, each
//! poll of a task takes a free core, and the core stays busy for the work that the poll did. That work is
//! either read from a table of unit costs, so that a seed repeats a run, or measured as the poll runs.
//! In real time nothing is charged, and the threads of each validator are noted for the kernel's counts.
use crate::fabric::Fabric;
use commonware_utils::sync::Mutex;
use futures::task::{ArcWake, AtomicWaker, waker_ref};
use rustix::time::{ClockId, clock_gettime};
#[cfg(target_os = "linux")]
use std::cell::OnceCell;
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeSet, VecDeque},
    future::{Future, poll_fn},
    pin::Pin,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
    task::{Context, Poll, Waker},
};

/// Encrypting a write to a peer, a kind of work that costs in proportion to its bytes.
pub const SEAL: usize = 0;
/// Decrypting a read from a peer.
pub const OPEN: usize = 1;
/// Taking a message from a channel and decoding it.
pub const DECODE: usize = 2;
/// Writing to the store, with its checksum.
pub const STORE: usize = 3;
/// Hashing in the relay.
pub const RELAY: usize = 4;
/// Hashing a block.
pub const HASH: usize = 5;

/// The unit costs of work that does not depend on the size of the committee, in nanoseconds.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Units {
    /// The cost of each poll of a task.
    pub poll: f64,
    /// The cost of each byte, for each kind of work.
    pub byte: [f64; 6],
    /// One ML-DSA verification.
    pub verify: f64,
    /// The means of sixteen equal shares of ML-DSA signing times, from the fastest to the slowest.
    pub sign: [f64; 16],
}

/// How a run counts processor time.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Charge {
    /// Tasks take no time, as on the plain deterministic runtime.
    Nothing,
    /// Work is charged by a table.
    Table(Units),
    /// Each poll is charged the processor time that it took.
    Measured,
    /// The clock is the real one.
    Real,
}

thread_local! {
    /// The cores of the task that is being polled, the time at which its poll began, and its charge so far.
    static POLL: RefCell<Option<(Arc<Cores>, u64)>> = const { RefCell::new(None) };
    static CHARGED: Cell<u64> = const { Cell::new(0) };
    static BEGAN: Cell<u64> = const { Cell::new(0) };
    static PAYING: Cell<bool> = const { Cell::new(false) };
    #[cfg(target_os = "linux")]
    static NOTED: OnceCell<Noted> = const { OnceCell::new() };
}

/// A thread of a validator on the real clock. It hands in its time when it ends, since the kernel forgets it.
#[cfg(target_os = "linux")]
struct Noted(Arc<Cores>, i32);

#[cfg(target_os = "linux")]
impl Noted {
    fn new(cores: &Arc<Cores>) -> Self {
        let thread = rustix::thread::gettid().as_raw_nonzero().get();
        cores.state.lock().threads.insert(thread);
        Self(cores.clone(), thread)
    }
}

#[cfg(target_os = "linux")]
impl Drop for Noted {
    fn drop(&mut self) {
        let mut state = self.0.state.lock();
        state.threads.remove(&self.1);
        state.busy += thread_time();
    }
}

/// The processor time of the calling thread.
pub fn thread_time() -> u64 {
    let now = clock_gettime(ClockId::ThreadCPUTime);
    now.tv_sec as u64 * 1_000_000_000 + now.tv_nsec as u64
}

fn mode() -> Option<Charge> {
    POLL.with_borrow(|poll| poll.as_ref().map(|poll| poll.0.charge))
}

/// The unit costs, if the running task is charged by a table.
pub fn table() -> Option<Units> {
    if let Some(Charge::Table(units)) = mode() { Some(units) } else { None }
}

/// Charges the running task for work of one kind on this many bytes, if the run charges by a table.
pub fn charge(unit: usize, bytes: usize) {
    if let Some(Charge::Table(units)) = mode() {
        CHARGED.set(CHARGED.get() + (units.byte[unit] * bytes as f64) as u64);
    }
}

/// Charges the running task this time, if the run charges by a table.
pub fn charge_time(nanos: u64) {
    if let Some(Charge::Table(_)) = mode() {
        CHARGED.set(CHARGED.get() + nanos);
    }
}

/// Spends this time in every mode: as a charge on the simulated clock, or in a busy loop on the real one.
pub fn burn(nanos: u64) {
    if mode().is_some() {
        CHARGED.set(CHARGED.get() + nanos);
    } else {
        let end = thread_time() + nanos;
        while thread_time() < end {
            std::hint::spin_loop();
        }
    }
}

/// The work of the running poll so far.
pub fn so_far() -> u64 {
    match mode() {
        Some(Charge::Measured) => CHARGED.get() + thread_time() - BEGAN.get(),
        Some(_) => CHARGED.get(),
        None => 0,
    }
}

/// Ends the poll, so that what follows happens after the work so far is done.
pub async fn pay() {
    let mut owed = so_far() > 0;
    poll_fn(|cx| {
        if !std::mem::take(&mut owed) {
            return Poll::Ready(());
        }
        PAYING.set(true);
        cx.waker().wake_by_ref();
        Poll::Pending
    })
    .await
}

/// Keeps the other tasks of the consensus engine from running until the work so far is done. It serves
/// where a task hands on the result of a long call with no await between.
pub fn fence() {
    let done = so_far();
    POLL.with_borrow(|poll| {
        if let Some((cores, began)) = poll {
            let mut state = cores.state.lock();
            state.fence = state.fence.max(began + done);
        }
    })
}

#[derive(Default)]
struct State {
    free: Vec<u64>,
    queue: VecDeque<(u64, Waker)>,
    tickets: u64,
    fence: u64,
    busy: u64,
    polls: u64,
    threads: BTreeSet<i32>,
}

/// The cores of one validator.
pub struct Cores {
    charge: Charge,
    fabric: Arc<Fabric>,
    state: Mutex<State>,
}

impl Cores {
    /// A validator with this many cores.
    pub fn new(cores: usize, charge: Charge, fabric: Arc<Fabric>) -> Arc<Self> {
        Arc::new(Self {
            charge,
            fabric,
            state: Mutex::new(State { free: vec![0; cores], ..State::default() }),
        })
    }

    /// The processor time that the validator has used, and the number of its polls.
    pub fn used(&self) -> (u64, u64) {
        let state = self.state.lock();
        let read = |thread| std::fs::read_to_string(format!("/proc/self/task/{thread}/schedstat")).ok();
        let on_core = |stat: String| stat.split(' ').next().and_then(|time| time.parse::<u64>().ok());
        let real: u64 = state.threads.iter().filter_map(read).filter_map(on_core).sum();
        (state.busy + real, state.polls)
    }

    /// Wraps a task of this validator. Tasks of the consensus engine respect its fence.
    pub fn task<F: Future>(self: &Arc<Self>, future: F, engine: bool) -> Task<F> {
        Task {
            cores: self.clone(),
            future: Box::pin(future),
            bell: Arc::default(),
            done: None,
            engine,
            ready: moment(),
            alarm: 0,
            ticket: None,
            resume: false,
        }
    }

    fn wake_first(state: &State) {
        if let Some((_, waker)) = state.queue.front() {
            waker.wake_by_ref();
        }
    }
}

/// The time that the running task has reached in its poll, or zero outside a charged poll.
fn moment() -> u64 {
    POLL.with_borrow(|poll| poll.as_ref().map(|poll| poll.1)).map_or(0, |began| began + so_far())
}

/// The waker that a task hands out. It notes the time that the waking task had reached.
#[derive(Default)]
struct Bell {
    waker: AtomicWaker,
    rung: AtomicU64,
}

impl ArcWake for Bell {
    fn wake_by_ref(bell: &Arc<Self>) {
        bell.rung.fetch_max(moment(), Relaxed);
        bell.waker.wake();
    }
}

/// A task that waits for a core. It starts, wakes and ends no earlier than the work before allows.
pub struct Task<F: Future> {
    cores: Arc<Cores>,
    future: Pin<Box<F>>,
    bell: Arc<Bell>,
    done: Option<Box<F::Output>>,
    engine: bool,
    /// The end of the task's last poll.
    ready: u64,
    alarm: u64,
    ticket: Option<u64>,
    /// The task yielded to let time pass. It rejoins at the front, and a queued task may take its core first.
    resume: bool,
}

impl<F: Future> Task<F> {
    fn wait(&mut self, until: u64, cx: &Context<'_>) {
        if std::mem::replace(&mut self.alarm, until) != until {
            self.cores.fabric.alarm(until, cx.waker().clone());
        }
    }

    /// Takes a free core, or arranges to be woken for one.
    fn take_core(&mut self, now: u64, cx: &Context<'_>) -> Option<usize> {
        let cores = self.cores.clone();
        let mut state = cores.state.lock();
        let ready =
            self.ready.max(self.bell.rung.load(Relaxed)).max(if self.engine { state.fence } else { 0 });
        if self.ticket.is_none() && ready > now {
            drop(state);
            self.wait(ready, cx);
            return None;
        }
        let ticket = match self.ticket {
            Some(ticket) => ticket,
            None => {
                state.tickets += 1;
                let place = (state.tickets, cx.waker().clone());
                if self.resume {
                    state.queue.push_front(place)
                } else {
                    state.queue.push_back(place)
                }
                *self.ticket.insert(state.tickets)
            }
        };
        if state.queue[0].0 != ticket {
            return None;
        }
        let (core, free) = state.free.iter().copied().enumerate().min_by_key(|core| core.1).expect("a core");
        if free > now {
            drop(state);
            self.wait(free, cx);
            return None;
        }
        state.queue.pop_front();
        self.ticket = None;
        if ready > now {
            Cores::wake_first(&state);
            drop(state);
            self.wait(ready, cx);
            return None;
        }
        Some(core)
    }
}

impl<F: Future> Future for Task<F> {
    type Output = F::Output;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
        let charge = self.cores.charge;
        #[cfg(target_os = "linux")]
        if charge == Charge::Real {
            NOTED.with(|noted| _ = noted.get_or_init(|| Noted::new(&self.cores)));
        }
        if matches!(charge, Charge::Real | Charge::Nothing) {
            return self.future.as_mut().poll(cx);
        }
        let now = self.cores.fabric.now();
        if let Some(output) = self.done.take() {
            if self.ready <= now {
                return Poll::Ready(*output);
            }
            self.done = Some(output);
            return Poll::Pending;
        }
        let Some(core) = self.take_core(now, cx) else { return Poll::Pending };
        let resumed = self.resume;
        POLL.set(Some((self.cores.clone(), now)));
        CHARGED.set(0);
        PAYING.set(false);
        BEGAN.set(if charge == Charge::Measured { thread_time() } else { 0 });
        let bell = self.bell.clone();
        bell.waker.register(cx.waker());
        let result = self.future.as_mut().poll(&mut Context::from_waker(&waker_ref(&bell)));
        let mut work = so_far();
        POLL.set(None);
        if let (Charge::Table(units), false) = (charge, resumed) {
            work += units.poll as u64;
        }
        (self.ready, self.resume) = (now + work, PAYING.get());
        let mut state = self.cores.state.lock();
        state.free[core] = now + work;
        state.busy += work;
        state.polls += u64::from(!resumed);
        Cores::wake_first(&state);
        drop(state);
        match result {
            Poll::Ready(output) if work > 0 => {
                self.done = Some(Box::new(output));
                self.wait(now + work, cx);
                Poll::Pending
            }
            result => result,
        }
    }
}

impl<F: Future> Drop for Task<F> {
    fn drop(&mut self) {
        if let Some(ticket) = self.ticket {
            let mut state = self.cores.state.lock();
            state.queue.retain(|place| place.0 != ticket);
            Cores::wake_first(&state);
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::wire::Links;
    use std::time::Duration;

    #[test]
    fn a_thread_that_has_ended_still_counts_once() {
        let fabric = Fabric::new(Links::new(Duration::from_millis(1), 1000), 1, 0, || 0);
        let cores = Cores::new(1, Charge::Real, fabric);
        let work = || futures::executor::block_on(cores.task(async { burn(20_000_000) }, false));
        std::thread::scope(|scope| scope.spawn(work).join().unwrap());
        assert!((20_000_000..30_000_000).contains(&cores.used().0), "{:?}", cores.used());
        assert!(cores.state.lock().threads.is_empty());
    }
}
