//! The clock, the alarms and the connections that all validators of a run share.
//!
//! The published peer-to-peer stack runs unchanged on these connections, with its queues and rate limits.
//! The form picks the handshake. On the table clock, encryption is charged and not done.
use crate::{
    cpu,
    wire::{Event, Links, Timed, Wire},
};
use commonware_runtime::{Error, IoBuf, IoBufs};
use commonware_utils::{channel::mpsc, sync::Mutex};
use futures::task::AtomicWaker;
use std::{
    collections::{BinaryHeap, HashMap, VecDeque},
    future::poll_fn,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
    task::{Poll, Waker},
};

/// The address of a validator. Each has a subnet of its own, so that no limit on subnets applies.
pub fn address(node: usize) -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, (node / 250) as u8, (node % 250) as u8, 1)), 3000)
}

/// The receiving end of one direction of a connection.
#[derive(Default)]
struct Inbox {
    /// Bytes with the time from which they can be read.
    slices: VecDeque<(u64, IoBuf)>,
    bytes: usize,
    closed: Option<u64>,
    /// A reader that waits for this many bytes.
    reader: Option<(usize, Waker)>,
    writer: Option<Waker>,
    dropped: bool,
}

impl Inbox {
    /// The time at which this many bytes can be read or the stream ends, if it is known.
    fn ready(&self, need: usize) -> Option<u64> {
        if self.bytes < need {
            return self.closed;
        }
        let mut sum = 0;
        self.slices.iter().find(|(_, bytes)| (sum += bytes.len(), sum >= need).1).map(|slice| slice.0)
    }
}

/// What happens at a set time.
enum Alarm {
    Wake(Waker),
    Call(Box<dyn FnOnce() + Send>),
}

#[derive(Default)]
struct Alarms {
    due: BinaryHeap<Timed<Alarm>>,
    count: u64,
}

#[derive(Default)]
struct Flood {
    on: bool,
    readers: Vec<Waker>,
}

/// A connection as its listener receives it, with the address of the dialer.
type Call = (SocketAddr, Sink, Stream);

/// The shared state of a run.
pub struct Fabric {
    clock: Box<dyn Fn() -> u64 + Send + Sync>,
    wire: Mutex<(Wire, Vec<Arc<Mutex<Inbox>>>)>,
    alarms: Mutex<Alarms>,
    /// The last validator to bind each address, and the queue of its listener.
    doors: Mutex<HashMap<SocketAddr, (usize, mpsc::UnboundedSender<Call>)>>,
    floods: Vec<Mutex<Flood>>,
    /// The time for which the driver has set its own timer.
    armed: AtomicU64,
    tick: u64,
    driver: AtomicWaker,
    late: [AtomicU64; 2],
}

impl Fabric {
    /// Connections among n validators, on a clock that gives nanoseconds.
    pub fn new(
        links: Links,
        n: usize,
        seed: u64,
        clock: impl Fn() -> u64 + Send + Sync + 'static,
    ) -> Arc<Self> {
        Arc::new(Self {
            clock: Box::new(clock),
            tick: links.tick(),
            wire: Mutex::new((Wire::new(links, n, seed), Vec::new())),
            alarms: Mutex::default(),
            doors: Mutex::default(),
            floods: (0..n).map(|_| Mutex::default()).collect(),
            armed: AtomicU64::new(0),
            driver: AtomicWaker::new(),
            late: Default::default(),
        })
    }

    /// The time in nanoseconds.
    pub fn now(&self) -> u64 {
        (self.clock)()
    }

    /// Wakes a task at this time.
    pub fn alarm(&self, at: u64, waker: Waker) {
        self.set(at, Alarm::Wake(waker));
    }

    /// Makes a call at this time.
    pub fn later(&self, at: u64, call: impl FnOnce() + Send + 'static) {
        self.set(at, Alarm::Call(Box::new(call)));
    }

    /// Drops all alarms, at the end of a run.
    pub fn clear(&self) {
        let due = std::mem::take(&mut self.alarms.lock().due);
        drop(due);
    }

    fn set(&self, at: u64, alarm: Alarm) {
        let mut alarms = self.alarms.lock();
        alarms.count += 1;
        let id = alarms.count;
        alarms.due.push(Timed(at, id, alarm));
        drop(alarms);
        self.call_driver(at);
    }

    /// Waits until this time.
    pub async fn sleep_until(&self, at: u64) {
        let mut set = false;
        poll_fn(|cx| {
            if self.now() >= at {
                return Poll::Ready(());
            }
            if !std::mem::replace(&mut set, true) {
                self.alarm(at, cx.waker().clone());
            }
            Poll::Pending
        })
        .await
    }

    fn call_driver(&self, at: u64) {
        if self.armed.fetch_min(at, Relaxed) > at {
            self.driver.wake();
        }
    }

    /// Moves the links on, wakes each task that is due, and gives the time for the next call.
    pub fn step(&self) -> u64 {
        let now = self.now();
        self.armed.store(u64::MAX, Relaxed);
        let links = self.with_wire(|wire, out| wire.advance(now, out));
        let mut wake = Vec::new();
        let mut alarms = self.alarms.lock();
        while alarms.due.peek().is_some_and(|first| first.0 <= now) {
            wake.push(alarms.due.pop().expect("an alarm that is due"));
        }
        let next = [links, alarms.due.peek().map(|first| first.0)].into_iter().flatten().min();
        self.armed.fetch_min(next.unwrap_or(u64::MAX), Relaxed);
        drop(alarms);
        for Timed(at, _, alarm) in wake {
            match alarm {
                Alarm::Wake(waker) => waker.wake(),
                Alarm::Call(call) => call(),
            }
            self.late[0].fetch_add(1, Relaxed);
            self.late[1].fetch_add(self.now() - at, Relaxed);
        }
        self.next()
    }

    /// The time for the next step.
    pub fn next(&self) -> u64 {
        self.armed.load(Relaxed)
    }

    /// Resolves when a step is wanted sooner than the given time.
    pub async fn sooner(&self, than: u64) {
        poll_fn(|cx| {
            self.driver.register(cx.waker());
            if self.next() < than { Poll::Ready(()) } else { Poll::Pending }
        })
        .await
    }

    /// The number of alarms and the sum of their lateness, since the last call.
    pub fn lateness(&self) -> [u64; 2] {
        [0, 1].map(|i| self.late[i].swap(0, Relaxed))
    }

    /// Bytes that a validator has written to its connections, with framing, tags and handshakes.
    pub fn sent(&self, node: usize) -> u64 {
        self.wire.lock().0.sent(node)
    }

    /// Starts or ends a flood that keeps a validator from sending and receiving.
    pub fn flood(&self, node: usize, on: bool) {
        let now = self.now();
        self.with_wire(|wire, out| wire.pause(now, node, on, out));
        let mut flood = self.floods[node].lock();
        flood.on = on;
        let readers = if on { Vec::new() } else { std::mem::take(&mut flood.readers) };
        drop(flood);
        readers.into_iter().for_each(Waker::wake);
        self.call_driver(now);
    }

    /// Holds or releases the bytes from one validator to another.
    pub fn cut(&self, from: usize, to: usize, cut: bool) {
        let now = self.now();
        self.with_wire(|wire, out| wire.cut(now, from, to, cut, out));
        self.call_driver(now);
    }

    /// Holds or releases all bytes between two groups.
    pub fn partition(&self, a: &[usize], b: &[usize], cut: bool) {
        for (&x, &y) in a.iter().flat_map(|x| b.iter().map(move |y| (x, y))) {
            self.cut(x, y, cut);
            self.cut(y, x, cut);
        }
    }

    /// Runs a call on the links and hands what arrives to the readers.
    fn with_wire<T>(&self, call: impl FnOnce(&mut Wire, &mut Vec<Event>) -> T) -> T {
        let (mut events, mut alarms, mut writers) = (Vec::new(), Vec::new(), Vec::new());
        let mut guard = self.wire.lock();
        let (wire, inboxes) = &mut *guard;
        let value = call(wire, &mut events);
        for event in events {
            let (Event::Bytes(pipe, ..) | Event::Closed(pipe, _) | Event::Room(pipe)) = event;
            let mut inbox = inboxes[pipe].lock();
            match event {
                Event::Bytes(..) if inbox.dropped => {}
                Event::Bytes(_, at, bytes) => {
                    inbox.bytes += bytes.len();
                    inbox.slices.push_back((at, bytes));
                }
                Event::Closed(_, at) => inbox.closed = Some(at),
                Event::Room(_) => writers.extend(inbox.writer.take()),
            }
            if let Some(at) = inbox.reader.as_ref().and_then(|reader| inbox.ready(reader.0)) {
                alarms.extend(inbox.reader.take().map(|reader| (at, reader.1)));
            }
        }
        drop(guard);
        alarms.into_iter().for_each(|(at, waker)| self.alarm(at, waker));
        writers.into_iter().for_each(Waker::wake);
        value
    }

    /// Lets a validator listen at an address, in place of any listener before.
    pub fn bind(self: &Arc<Self>, node: usize, at: SocketAddr) -> Listener {
        let (door, calls) = mpsc::unbounded_channel();
        self.doors.lock().insert(at, (node, door));
        Listener { at, calls }
    }

    /// Connects a validator to an address, which takes one round trip.
    pub async fn dial(self: &Arc<Self>, from: usize, to: SocketAddr) -> Result<(Sink, Stream), Error> {
        let found = self.doors.lock().get(&to).cloned();
        let peer = found.as_ref().map_or(from, |found| found.0);
        let trip = 2 * self.wire.lock().0.links().between(from, peer);
        self.sleep_until(self.now() + trip).await;
        let cut = self.wire.lock().0.is_cut(from, peer);
        let (_, door) = found.filter(|(_, door)| !cut && !door.is_closed()).ok_or(Error::ConnectionFailed)?;
        let (sink, far_stream) = self.pipe(from, peer);
        let (far_sink, stream) = self.pipe(peer, from);
        self.wire.lock().0.join(sink.pipe, far_sink.pipe);
        door.send((address(from), far_sink, far_stream)).map_err(|_| Error::ConnectionFailed)?;
        Ok((sink, stream))
    }

    fn pipe(self: &Arc<Self>, from: usize, to: usize) -> (Sink, Stream) {
        let inbox = Arc::new(Mutex::new(Inbox::default()));
        let mut guard = self.wire.lock();
        let pipe = guard.0.open(from, to);
        guard.1.push(inbox.clone());
        let sink = Sink { fabric: self.clone(), pipe, inbox: inbox.clone() };
        (sink, Stream { fabric: self.clone(), node: to, inbox })
    }
}

/// Takes the connections to one address.
pub struct Listener {
    at: SocketAddr,
    calls: mpsc::UnboundedReceiver<Call>,
}

impl commonware_runtime::Listener for Listener {
    type Sink = Sink;
    type Stream = Stream;

    async fn accept(&mut self) -> Result<Call, Error> {
        self.calls.recv().await.ok_or(Error::Closed)
    }

    fn local_addr(&self) -> std::io::Result<SocketAddr> {
        Ok(self.at)
    }
}

/// The sending end of a connection.
pub struct Sink {
    fabric: Arc<Fabric>,
    pipe: usize,
    inbox: Arc<Mutex<Inbox>>,
}

impl commonware_runtime::Sink for Sink {
    async fn send(&mut self, bufs: impl Into<IoBufs> + Send) -> Result<(), Error> {
        let bytes = bufs.into().coalesce();
        cpu::charge(cpu::SEAL, bytes.len());
        cpu::pay().await;
        if self.inbox.lock().dropped {
            return Err(Error::SendFailed);
        }
        if bytes.is_empty() {
            return Ok(());
        }
        let now = self.fabric.now();
        let room = self.fabric.with_wire(|wire, out| wire.write(now, self.pipe, bytes, out));
        self.fabric.call_driver(now + self.fabric.tick);
        if room {
            return Ok(());
        }
        poll_fn(|cx| {
            let wire = self.fabric.wire.lock();
            let mut inbox = self.inbox.lock();
            if inbox.dropped {
                return Poll::Ready(Err(Error::SendFailed));
            }
            if wire.0.has_room(self.pipe) {
                return Poll::Ready(Ok(()));
            }
            inbox.writer = Some(cx.waker().clone());
            Poll::Pending
        })
        .await
    }
}

impl Drop for Sink {
    fn drop(&mut self) {
        let now = self.fabric.now();
        self.fabric.wire.lock().0.close(now, self.pipe);
        self.fabric.call_driver(now);
    }
}

/// The receiving end of a connection.
pub struct Stream {
    fabric: Arc<Fabric>,
    node: usize,
    inbox: Arc<Mutex<Inbox>>,
}

impl commonware_runtime::Stream for Stream {
    async fn recv(&mut self, len: usize) -> Result<IoBufs, Error> {
        let mut alarm = None;
        let bytes = poll_fn(|cx| {
            let mut flood = self.fabric.floods[self.node].lock();
            if flood.on {
                flood.readers.push(cx.waker().clone());
                return Poll::Pending;
            }
            drop(flood);
            let mut inbox = self.inbox.lock();
            let Some(at) = (if len == 0 { Some(0) } else { inbox.ready(len) }) else {
                inbox.reader = Some((len, cx.waker().clone()));
                return Poll::Pending;
            };
            if at > self.fabric.now() {
                drop(inbox);
                if alarm.replace(at) != Some(at) {
                    self.fabric.alarm(at, cx.waker().clone());
                }
                return Poll::Pending;
            }
            if inbox.bytes < len {
                return Poll::Ready(Err(Error::RecvFailed));
            }
            let (mut parts, mut need) = (Vec::new(), len);
            while need > 0 {
                let front = &mut inbox.slices.front_mut().expect("the bytes are there").1;
                let part = front.split_to(need.min(front.len()));
                if front.is_empty() {
                    inbox.slices.pop_front();
                }
                need -= part.len();
                parts.push(part);
            }
            inbox.bytes -= len;
            Poll::Ready(Ok(IoBufs::from(parts)))
        })
        .await?;
        cpu::charge(cpu::OPEN, len);
        cpu::pay().await;
        Ok(bytes)
    }

    fn peek(&self, _: usize) -> &[u8] {
        &[]
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        let mut inbox = self.inbox.lock();
        inbox.dropped = true;
        inbox.slices.clear();
        let writer = inbox.writer.take();
        drop(inbox);
        writer.into_iter().for_each(Waker::wake);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn lateness_holds_the_step_that_delivers() {
        let clock = Arc::new(AtomicU64::new(100));
        let (read, links) = (clock.clone(), Links::new(Duration::from_millis(1), 1000));
        let fabric = Fabric::new(links, 1, 0, move || read.load(Relaxed));
        for at in [90, 100] {
            let clock = clock.clone();
            fabric.later(at, move || _ = clock.fetch_add(5, Relaxed));
        }
        fabric.step();
        assert_eq!(fabric.lateness(), [2, 15 + 10]);
    }
}
