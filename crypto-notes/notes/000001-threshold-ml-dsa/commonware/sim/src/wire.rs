//! The model of the links: when each byte that a validator sends reaches its peer.
//!
//! Each validator has an uplink and a downlink of a set rate. The uplink serves the connections that
//! hold bytes in turn, one slice at a time, as a fair queue does. A slice then travels for the delay of
//! the pair and passes the receiver's downlink in the order of arrival. A segment can be lost on the way.
//! It is then sent again when TCP would notice the loss, and later bytes wait for it at the receiver.
//! Times are nanoseconds.
use commonware_runtime::IoBuf;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BinaryHeap, VecDeque, binary_heap::PeekMut},
    time::Duration,
};

/// The links between all validators.
#[derive(Clone, Debug, PartialEq)]
pub struct Links {
    /// The mean one-way delay from each region to each region. Validator i stands in region i modulo
    /// the number of regions.
    pub delays: Vec<Vec<Duration>>,
    /// Each write draws its delay evenly from the mean plus or minus this many hundredths of it.
    pub jitter: u64,
    /// The rate of each uplink and each downlink, in bits a second.
    pub rate: u64,
    /// Bytes that a connection may hold unsent before a write waits.
    pub send_buffer: usize,
    /// The congestion window of each connection.
    pub window: Control,
    /// The time from which windows shrink when idle, where they do.
    pub idle_from: Duration,
    /// Segments in a million that are lost, each by its own draw.
    pub loss: u64,
}

/// What bounds the bytes that a connection has in flight.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Control {
    /// Nothing.
    Open,
    /// A window that shrinks at a loss and grows again, as in CUBIC.
    Kept,
    /// The same window, which also shrinks when it is not used, as Linux has it by default.
    Linux,
}

impl Control {
    /// All kinds.
    pub const ALL: [Self; 3] = [Self::Open, Self::Kept, Self::Linux];

    /// The name in rows.
    pub fn name(self) -> &'static str {
        ["open", "kept", "linux"][self as usize]
    }
}

impl Links {
    /// Links of one delay and one rate, with a jitter of 2%.
    pub fn new(delay: Duration, megabits: u64) -> Self {
        Self {
            delays: vec![vec![delay]],
            jitter: 2,
            rate: megabits * 1_000_000,
            send_buffer: 4 << 20,
            window: Control::Open,
            idle_from: Duration::ZERO,
            loss: 0,
        }
    }

    /// Five regions on three continents: South Carolina, Oregon, Belgium, Finland and Japan. The delays
    /// are half the round trips in Table 5 of Yu et al., arXiv 2606.14404.
    pub fn five_regions(megabits: u64) -> Self {
        let round_trips: [[u64; 5]; 5] = [
            [70, 6417, 9221, 11195, 15779],
            [6430, 84, 13067, 15978, 8857],
            [9222, 13069, 59, 3117, 22067],
            [11196, 15977, 3116, 72, 26290],
            [15707, 9094, 22060, 26286, 93],
        ];
        let delays =
            round_trips.map(|row| row.map(|hundredths| Duration::from_micros(5 * hundredths)).to_vec());
        Self { delays: delays.to_vec(), ..Self::new(Duration::ZERO, megabits) }
    }

    /// The mean one-way delay between two validators.
    pub fn between(&self, a: usize, b: usize) -> u64 {
        self.delays[a % self.delays.len()][b % self.delays.len()].as_nanos() as u64
    }

    /// The mean one-way delay over all pairs of regions.
    pub fn mean(&self) -> Duration {
        self.delays.iter().flatten().sum::<Duration>() / self.delays.len().pow(2) as u32
    }

    /// No slice arrives sooner than this after it leaves.
    pub fn least(&self) -> u64 {
        let least = self.delays.iter().flatten().min().expect("a region").as_nanos() as u64;
        least - least * self.jitter / 100
    }

    /// The longest time between two steps while bytes wait to leave.
    pub fn tick(&self) -> u64 {
        (self.least() / 2).min(1_000_000)
    }

    /// Whether windows that are not used shrink at this time.
    fn decays(&self, now: u64) -> bool {
        self.window == Control::Linux && now >= self.idle_from.as_nanos() as u64
    }

    /// The time that a slice holds a link, with 66 bytes of headers for each segment of 1,448 bytes.
    fn holds(&self, bytes: usize) -> u64 {
        let framed = (bytes + 66 * bytes.div_ceil(SEGMENT)) as u128;
        (framed * 8_000_000_000 / self.rate as u128) as u64
    }
}

/// The bytes of a full segment.
const SEGMENT: usize = 1448;

/// The uplink serves one connection for at most three segments before it turns to the next.
const SLICE: usize = 3 * SEGMENT;

/// The first window of a connection: ten segments.
const FIRST_WINDOW: usize = 10 * SEGMENT;

/// The step of the kernel's clock at 250 Hz.
const JIFFY: u64 = 4_000_000;

/// The longest time for which a receiver holds back the acknowledgement of a lone segment.
const ACK_DELAY: u64 = 40_000_000;

/// The time without acknowledgement after which a tail is sent again, and without sending after which a
/// connection counts as idle: a round trip and 200 ms, up to the next step.
fn timeout(trip: u64) -> u64 {
    ((trip + 200_000_000) / JIFFY + 1) * JIFFY
}

/// The curve on which a window grows after a loss, in segments and seconds. The constants are those of
/// RFC 9438 and of Linux's CUBIC.
struct Curve {
    start: u64,
    /// The time from the start until the curve meets its plateau.
    turn: f64,
    plateau: f64,
    /// The window that Reno would have reached.
    reno: f64,
    /// The step of the clock in which the growth for each acknowledged byte was set, and this growth.
    step: (u64, f64),
}

/// A segment that arrives, until it is acknowledged.
struct Flight {
    sent: u64,
    delay: u64,
    charge: usize,
    /// Whether it lands beside a gap, so that the receiver answers at once.
    urgent: bool,
}

/// A congestion window. Up to its threshold it doubles in each round trip that fills it, and above it
/// follows the curve. A short segment counts whole, unless it has waited with bytes that fill it.
struct Window {
    size: usize,
    threshold: usize,
    /// The size in segments to which the curve returns.
    former: f64,
    curve: Option<Curve>,
    /// Lost segments count in flight and have no entry.
    flight: VecDeque<Flight>,
    flying: usize,
    /// The smoothed time of a round trip.
    trip: u64,
    /// Whether the receiver waits for bytes of its own to carry an acknowledgement, and whether the next
    /// segment is acknowledged with the one before.
    waits: bool,
    paired: bool,
    /// The most bytes in flight since the connection was last empty, and since the last review.
    peak: usize,
    used: usize,
    reviewed: u64,
    last_sent: u64,
    /// Whether the window was full, and the bytes to be acknowledged before this is forgotten.
    full: bool,
    owed: usize,
    /// The time of the last cut, and the time until which the window does not grow.
    cut: u64,
    calm: u64,
}

impl Window {
    fn new() -> Self {
        Self {
            size: FIRST_WINDOW,
            threshold: usize::MAX,
            former: 0.0,
            curve: None,
            flight: VecDeque::new(),
            flying: 0,
            trip: 0,
            waits: false,
            paired: false,
            peak: 0,
            used: 0,
            reviewed: 0,
            last_sent: 0,
            full: false,
            owed: 0,
            cut: 0,
            calm: 0,
        }
    }

    /// Takes the acknowledgements that have come by this time, and gives a time at which to look again. A
    /// receiver that has lately answered with bytes of its own holds back that of a lone segment until a second
    /// segment comes, it sends again or its patience ends. The replies are the times at which it has sent.
    fn settle(&mut self, now: u64, replies: &VecDeque<u64>) -> u64 {
        while let Some(&Flight { sent, delay, charge: acknowledged, urgent }) = self.flight.front() {
            let (arrival, next) = (sent + delay, self.flight.get(1).map(|next| next.sent + next.delay));
            let reply = replies.get(replies.partition_point(|&reply| reply < arrival)).copied();
            let (next, reply) = (next.unwrap_or(u64::MAX).max(arrival), reply.unwrap_or(u64::MAX));
            let lone = self.waits && !self.paired && !urgent;
            let answered = if lone { next.min(reply).min(arrival + ACK_DELAY) } else { arrival };
            let at = answered + delay;
            if at > now {
                return at.min((arrival + delay).max(now + JIFFY / 4));
            }
            self.flight.pop_front();
            self.paired = lone && answered == next;
            self.waits = reply < arrival + ACK_DELAY || self.waits && answered < arrival + ACK_DELAY;
            self.trip = if self.trip == 0 { at - sent } else { (7 * self.trip + at - sent) / 8 };
            self.flying -= acknowledged;
            self.owed = self.owed.saturating_sub(acknowledged);
            self.reviewed = self.reviewed.max(at);
            if at < self.calm {
                continue;
            }
            if self.size < self.threshold {
                let more = if self.size < 2 * self.peak { acknowledged } else { 0 };
                self.size = (self.size + more).min(self.threshold);
            } else if self.full {
                self.size += self.growth(at, acknowledged, delay);
            }
        }
        u64::MAX
    }

    fn timeout(&self, delay: u64) -> u64 {
        timeout(self.trip.max(2 * delay))
    }

    /// The bytes that an acknowledgement adds above the threshold.
    fn growth(&mut self, at: u64, acknowledged: usize, delay: u64) -> usize {
        let (size, former) = (self.size as f64 / SEGMENT as f64, self.former);
        let curve = self.curve.get_or_insert_with(|| {
            let turn = ((former - size).max(0.0) / 0.4).cbrt();
            Curve { start: at, turn, plateau: former.max(size), reno: size, step: (u64::MAX, 0.0) }
        });
        let time = (at.saturating_sub(curve.start) + 2 * delay) as f64 / 1e9 - curve.turn;
        curve.reno += acknowledged as f64 / SEGMENT as f64 / (size * 15.0 / 8.0);
        if curve.step.0 != at / JIFFY {
            curve.step = (at / JIFFY, (curve.plateau + 0.4 * time.powi(3)) / size - 1.0);
        }
        let each = curve.step.1.max(curve.reno / size - 1.0);
        (acknowledged as f64 * each.clamp(0.01 / size, 0.5)) as usize
    }

    /// Admits up to this many bytes at this time, or gives the time at which to try again.
    fn admit(&mut self, now: u64, bytes: usize, delay: u64, decays: bool, again: u64) -> Result<usize, u64> {
        if self.flying == 0 {
            let rest = now - self.last_sent.min(now);
            self.curve.iter_mut().for_each(|curve| curve.start = (curve.start + rest).min(now));
            let idle = if decays { (rest / self.timeout(delay)).min(20) } else { 0 };
            self.peak = 0;
            if idle > 0 {
                self.shrink((self.size >> idle).max(FIRST_WINDOW));
                (self.used, self.reviewed) = (0, now);
            }
        } else if self.flying + SEGMENT > self.size {
            (self.peak, self.used, self.reviewed) = (self.size, 0, now);
            (self.full, self.owed) = (true, self.flying);
            return Err(again);
        }
        Ok(bytes.min((self.size - self.flying) / SEGMENT * SEGMENT))
    }

    /// Notes a segment that leaves.
    fn sent(&mut self, segment: Flight, lost: bool, decays: bool) {
        let (now, delay) = (segment.sent, segment.delay);
        self.flying += segment.charge;
        self.flight.extend((!lost).then_some(segment));
        (self.peak, self.used, self.last_sent) =
            (self.peak.max(self.flying), self.used.max(self.flying), now);
        let full = self.flying + SEGMENT > self.size;
        if full || self.owed == 0 {
            (self.full, self.owed) = (full, self.flying);
        }
        if decays && now >= self.calm && now - self.reviewed.min(now) >= self.timeout(delay) {
            self.shrink((self.size + self.used.max(FIRST_WINDOW)) / 2);
            (self.used, self.reviewed) = (0, now);
        }
    }

    /// Lowers a window that was not used. The threshold keeps three quarters of it.
    fn shrink(&mut self, size: usize) {
        if size < self.size {
            (self.threshold, self.size) = (self.threshold.max(self.size / 4 * 3), size);
        }
    }

    /// Notes a loss. The window is cut once for all segments that were in flight together.
    fn lose(&mut self, now: u64, lost: &Lost) {
        self.flying -= lost.charge;
        self.owed = self.owed.saturating_sub(lost.charge);
        self.calm = self.calm.max(now + 2 * lost.delay);
        if lost.sent >= self.cut {
            let size = self.size as f64 / SEGMENT as f64;
            self.former = if size < self.former { 0.85 * size } else { size };
            self.size = (self.size * 7 / 10).max(2 * SEGMENT);
            (self.threshold, self.curve, self.cut) = (self.size, None, now);
        }
    }
}

/// A segment that did not arrive.
struct Lost {
    place: u64,
    bytes: IoBuf,
    charge: usize,
    delay: u64,
    sent: u64,
    /// The time at which the sender notices.
    due: u64,
    /// The segments that it has sent since and that arrive, and the time at which the first is acknowledged.
    later: u32,
    seen: u64,
}

/// One direction of a connection.
struct Pipe {
    from: usize,
    to: usize,
    /// Unsent writes, each with the delay that it drew.
    unsent: VecDeque<(IoBuf, u64)>,
    bytes: usize,
    last_arrival: u64,
    /// Whether the pipe stands in its uplink's turn or waits for its window, and the time for which it waits.
    waiting: bool,
    held: Option<u64>,
    closed: bool,
    window: Window,
    /// Lost segments, before and after the sender has noticed.
    lost: Vec<Lost>,
    again: VecDeque<Lost>,
    /// The time of the last acknowledgement to come.
    last_ack: u64,
    /// The other direction of the connection.
    back: Option<usize>,
    /// The place in the stream of the next slice to leave and of the next to be read.
    next: u64,
    expected: u64,
    /// Slices that came ahead of a lost one.
    early: BTreeMap<u64, Option<IoBuf>>,
}

#[derive(Default)]
struct Port {
    turn: VecDeque<usize>,
    /// Pipes that wait for their windows to open or, where the mark is set, to notice a loss.
    held: BinaryHeap<Timed<bool>>,
    up_free: u64,
    down_free: u64,
    paused: bool,
    sent: u64,
}

/// What reaches the far end of a pipe.
pub enum Event {
    /// Bytes that can be read from this time on.
    Bytes(usize, u64, IoBuf),
    /// The end of the stream.
    Closed(usize, u64),
    /// The pipe has room for another write.
    Room(usize),
}

/// A slice on its way. One without bytes ends the stream.
struct Slice {
    pipe: usize,
    place: u64,
    held: u64,
    bytes: Option<IoBuf>,
}

/// An item in a queue by time. Items of one time keep the order of their numbers.
pub(crate) struct Timed<T>(pub u64, pub u64, pub T);

impl<T> PartialEq for Timed<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.0, self.1) == (other.0, other.1)
    }
}

impl<T> Eq for Timed<T> {}

impl<T> PartialOrd for Timed<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Timed<T> {
    /// The earliest item is the greatest, so that it stands on top of the heap.
    fn cmp(&self, other: &Self) -> Ordering {
        (other.0, other.1).cmp(&(self.0, self.1))
    }
}

/// The replies on a pipe that has no other direction.
static NONE: VecDeque<u64> = VecDeque::new();

/// The state of all links.
pub struct Wire {
    links: Links,
    rng: StdRng,
    losses: StdRng,
    ports: Vec<Port>,
    pipes: Vec<Pipe>,
    /// For each pipe with a window, the times at which it has sent in the last two seconds.
    left: Vec<VecDeque<u64>>,
    cut: Vec<bool>,
    flying: BinaryHeap<Timed<Slice>>,
    count: u64,
}

impl Wire {
    /// Links among n validators. The seed fixes the jitter and the losses.
    pub fn new(links: Links, n: usize, seed: u64) -> Self {
        assert!(links.least() >= 100_000, "a delay of at least 0.1 ms");
        Self {
            links,
            rng: StdRng::seed_from_u64(seed),
            losses: StdRng::seed_from_u64(!seed),
            ports: (0..n).map(|_| Port::default()).collect(),
            pipes: Vec::new(),
            left: Vec::new(),
            cut: vec![false; n * n],
            flying: BinaryHeap::new(),
            count: 0,
        }
    }

    /// The setting of the links.
    pub fn links(&self) -> &Links {
        &self.links
    }

    /// Opens one direction of a connection.
    pub fn open(&mut self, from: usize, to: usize) -> usize {
        self.pipes.push(Pipe {
            from,
            to,
            unsent: VecDeque::new(),
            bytes: 0,
            last_arrival: 0,
            waiting: false,
            held: None,
            closed: false,
            window: Window::new(),
            lost: Vec::new(),
            again: VecDeque::new(),
            last_ack: 0,
            back: None,
            next: 0,
            expected: 0,
            early: BTreeMap::new(),
        });
        self.left.push(VecDeque::new());
        self.pipes.len() - 1
    }

    /// Makes two pipes the directions of one connection, so that each carries acknowledgements for the other.
    pub fn join(&mut self, a: usize, b: usize) {
        (self.pipes[a].back, self.pipes[b].back) = (Some(b), Some(a));
    }

    /// Queues a write, and tells whether the pipe has room for another.
    pub fn write(&mut self, now: u64, pipe: usize, bytes: IoBuf, out: &mut Vec<Event>) -> bool {
        let (from, to) = (self.pipes[pipe].from, self.pipes[pipe].to);
        self.serve(from, now, out);
        let mean = self.links.between(from, to);
        let jitter = mean * self.links.jitter / 100;
        let delay = mean - jitter + self.rng.random_range(0..=2 * jitter);
        self.ports[from].sent += bytes.len() as u64;
        self.pipes[pipe].bytes += bytes.len();
        self.pipes[pipe].unsent.push_back((bytes, delay));
        self.enter(now, pipe);
        self.has_room(pipe)
    }

    /// Whether the pipe has room for another write.
    pub fn has_room(&self, pipe: usize) -> bool {
        self.pipes[pipe].bytes <= self.links.send_buffer
    }

    /// Ends the stream after the bytes already written.
    pub fn close(&mut self, now: u64, pipe: usize) {
        self.pipes[pipe].closed = true;
        if self.pipes[pipe].unsent.is_empty() {
            let delay = self.links.between(self.pipes[pipe].from, self.pipes[pipe].to);
            self.end(now + delay, pipe);
        }
    }

    /// Stops or restarts the uplink of a validator.
    pub fn pause(&mut self, now: u64, node: usize, paused: bool, out: &mut Vec<Event>) {
        self.serve(node, now, out);
        self.ports[node].paused = paused;
        self.ports[node].up_free = self.ports[node].up_free.max(now);
    }

    /// Holds or releases all bytes from one validator to another.
    pub fn cut(&mut self, now: u64, from: usize, to: usize, cut: bool, out: &mut Vec<Event>) {
        self.serve(from, now, out);
        let n = self.ports.len();
        self.cut[from * n + to] = cut;
        for pipe in 0..self.pipes.len() {
            if !cut && self.pipes[pipe].from == from && self.pipes[pipe].to == to {
                self.enter(now, pipe);
            }
        }
    }

    /// Whether either direction between two validators is cut.
    pub fn is_cut(&self, a: usize, b: usize) -> bool {
        let n = self.ports.len();
        self.cut[a * n + b] || self.cut[b * n + a]
    }

    /// Bytes that a validator has written to all its connections.
    pub fn sent(&self, node: usize) -> u64 {
        self.ports[node].sent
    }

    /// Moves the links on to this time, and gives the latest time for the next call.
    ///
    /// A slice that has not left by now arrives later than now plus the least delay, so all arrivals up
    /// to that time are known and can pass their downlinks in order.
    pub fn advance(&mut self, now: u64, out: &mut Vec<Event>) -> Option<u64> {
        let mut backlog = false;
        for node in 0..self.ports.len() {
            self.serve(node, now, out);
            let port = &self.ports[node];
            backlog |= !(port.paused || port.turn.is_empty() && port.held.is_empty());
        }
        let least = self.links.least();
        while self.flying.peek().is_some_and(|first| first.0 <= now + least) {
            let Timed(arrival, _, slice) = self.flying.pop().expect("a slice in flight");
            let port = &mut self.ports[self.pipes[slice.pipe].to];
            let done = arrival.max(port.down_free + slice.held);
            port.down_free = done;
            let pipe = &mut self.pipes[slice.pipe];
            if slice.place != pipe.expected {
                pipe.early.insert(slice.place, slice.bytes);
                continue;
            }
            let mut ready = Some(slice.bytes);
            while let Some(bytes) = ready {
                out.push(match bytes {
                    Some(bytes) => Event::Bytes(slice.pipe, done, bytes),
                    None => Event::Closed(slice.pipe, done),
                });
                pipe.expected += 1;
                ready = pipe.early.remove(&pipe.expected);
            }
        }
        let tick = backlog.then(|| now + self.links.tick());
        let known = self.flying.peek().map(|first| first.0 - least / 2);
        [tick, known].into_iter().flatten().min()
    }

    /// Puts a pipe with unsent bytes in its uplink's turn.
    fn enter(&mut self, now: u64, pipe: usize) {
        let (from, to, n) = (self.pipes[pipe].from, self.pipes[pipe].to, self.ports.len());
        let empty = self.pipes[pipe].unsent.is_empty() && self.pipes[pipe].again.is_empty();
        if !self.pipes[pipe].waiting && !empty && !self.cut[from * n + to] {
            self.pipes[pipe].waiting = true;
            let port = &mut self.ports[from];
            if port.turn.is_empty() {
                port.up_free = port.up_free.max(now);
            }
            port.turn.push_back(pipe);
        }
    }

    /// Sends each slice that starts before this time.
    fn serve(&mut self, node: usize, now: u64, out: &mut Vec<Event>) {
        let n = self.ports.len();
        while !self.ports[node].paused && self.ports[node].up_free < now {
            let port = &mut self.ports[node];
            let due = if port.turn.is_empty() { now - 1 } else { port.up_free };
            if let Some(Timed(at, id, notice)) =
                port.held.peek_mut().filter(|first| first.0 <= due).map(PeekMut::pop)
            {
                self.wake(at, id as usize, notice);
                continue;
            }
            let Some(id) = port.turn.pop_front() else { break };
            let pipe = &mut self.pipes[id];
            if self.cut[pipe.from * n + pipe.to] {
                pipe.waiting = false;
                continue;
            }
            // A lost segment goes first, whatever the window.
            let again = pipe.again.pop_front();
            let fresh = again.is_none();
            if let Some(Lost { place, bytes, charge, delay, .. }) = again {
                self.depart(id, place, bytes, charge, delay, true);
            } else {
                let (front, delay) = pipe.unsent.front_mut().expect("a waiting pipe holds bytes");
                let (mut size, delay) = (SLICE.min(front.len()), *delay);
                if self.links.window != Control::Open {
                    let replies = pipe.back.map_or(&NONE, |back| &self.left[back]);
                    let again = pipe.window.settle(port.up_free, replies);
                    match pipe.window.admit(port.up_free, size, delay, self.links.decays(port.up_free), again)
                    {
                        Ok(admitted) => size = admitted,
                        Err(at) => {
                            pipe.held = Some(at);
                            port.held.extend((at < u64::MAX).then_some(Timed(at, id as u64, false)));
                            continue;
                        }
                    }
                }
                let mut bytes = front.split_to(size);
                if front.is_empty() {
                    pipe.unsent.pop_front();
                }
                let full = pipe.bytes > self.links.send_buffer;
                pipe.bytes -= bytes.len();
                if full && pipe.bytes <= self.links.send_buffer {
                    out.push(Event::Room(id));
                }
                let filled = pipe.window.full && !pipe.unsent.is_empty();
                let plain = self.links.loss == 0 && self.links.window == Control::Open;
                while !bytes.is_empty() {
                    let part = bytes.split_to(bytes.len().min(if plain { SLICE } else { SEGMENT }));
                    let charge = if filled { part.len() } else { SEGMENT };
                    let place = self.pipes[id].next;
                    self.pipes[id].next += 1;
                    self.depart(id, place, part, charge, delay, false);
                }
            }
            let pipe = &mut self.pipes[id];
            pipe.waiting = !(pipe.unsent.is_empty() && pipe.again.is_empty());
            if pipe.waiting {
                self.ports[node].turn.push_back(id);
            }
            if fresh && pipe.unsent.is_empty() && pipe.closed {
                self.end(0, id);
            }
        }
    }

    /// Returns a pipe to its uplink's turn, when its window may have opened or it notices a loss.
    fn wake(&mut self, at: u64, id: usize, notice: bool) {
        let pipe = &mut self.pipes[id];
        if notice {
            // Once one loss is noticed, a single later segment shows the others.
            if pipe.lost.iter().any(|lost| lost.due <= at) {
                for lost in pipe.lost.iter_mut().filter(|lost| lost.seen < lost.due) {
                    lost.due = lost.seen;
                    self.ports[pipe.from].held.push(Timed(lost.due.max(at), id as u64, true));
                }
            }
            for lost in pipe.lost.extract_if(.., |lost| lost.due <= at) {
                if self.links.window != Control::Open {
                    pipe.window.settle(at, pipe.back.map_or(&NONE, |back| &self.left[back]));
                    pipe.window.lose(at, &lost);
                }
                pipe.again.push_back(lost);
            }
        }
        let woken =
            if notice { !pipe.again.is_empty() && pipe.held.is_some() } else { pipe.held == Some(at) };
        if woken {
            (pipe.held, pipe.waiting) = (None, false);
        }
        if woken || notice {
            self.enter(at, id);
        }
    }

    /// Sends bytes on the uplink. A lost segment is noticed when three later ones are acknowledged, or one
    /// later one if 1.25 round trips have passed since it left, or else after a timeout (RFC 8985).
    fn depart(&mut self, id: usize, place: u64, bytes: IoBuf, charge: usize, delay: u64, again: bool) {
        let (held, pipe) = (self.links.holds(bytes.len()), &mut self.pipes[id]);
        let port = &mut self.ports[pipe.from];
        let chance = self.links.loss * charge as u64;
        let lost = chance > 0 && self.losses.random_range(0..1_000_000 * SEGMENT as u64) < chance;
        if self.links.window != Control::Open {
            let urgent = again || !(pipe.lost.is_empty() && pipe.again.is_empty());
            let segment = Flight { sent: port.up_free, delay, charge, urgent };
            pipe.window.sent(segment, lost, self.links.decays(port.up_free));
            let left = &mut self.left[id];
            while left.pop_front_if(|first| *first + 2_000_000_000 < port.up_free).is_some() {}
            left.push_back(port.up_free);
        }
        port.up_free += held;
        let (sent, trip) = (port.up_free, 2 * delay);
        if lost {
            let due = sent.max(pipe.last_ack) + pipe.window.timeout(delay);
            port.held.push(Timed(due, id as u64, true));
            pipe.lost.push(Lost { place, bytes, charge, delay, sent, due, later: 0, seen: u64::MAX });
            return;
        }
        pipe.last_ack = pipe.last_ack.max(sent + trip);
        for lost in &mut pipe.lost {
            (lost.later, lost.seen) = (lost.later + 1, lost.seen.min(sent + trip));
            let due = (sent + trip).max(if lost.later >= 3 { 0 } else { lost.sent + trip + trip / 4 });
            if due < lost.due {
                lost.due = due;
                port.held.push(Timed(due, id as u64, true));
            }
        }
        let arrival = (sent + delay).max(pipe.last_arrival);
        pipe.last_arrival = arrival;
        self.fly(arrival, Slice { pipe: id, place, held, bytes: Some(bytes) });
    }

    /// Sends the end of a stream, which arrives no sooner than this.
    fn end(&mut self, arrival: u64, pipe: usize) {
        let place = self.pipes[pipe].next;
        self.pipes[pipe].next += 1;
        self.fly(arrival, Slice { pipe, place, held: 0, bytes: None });
    }

    fn fly(&mut self, arrival: u64, slice: Slice) {
        let arrival = arrival.max(self.pipes[slice.pipe].last_arrival);
        self.count += 1;
        self.flying.push(Timed(arrival, self.count, slice));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MS: u64 = 1_000_000;

    /// Runs the wire to its end and gives the time at which each pipe has read all its bytes.
    fn finish(wire: &mut Wire, mut now: u64, pipes: usize) -> Vec<u64> {
        let (mut done, mut out) = (vec![0; pipes], Vec::new());
        loop {
            let next = wire.advance(now, &mut out);
            for event in out.drain(..) {
                if let Event::Bytes(pipe, at, _) = event {
                    assert!(at >= now, "an arrival is known before it is due");
                    done[pipe] = at;
                }
            }
            let Some(next) = next else { return done };
            now = next.max(now + 1);
        }
    }

    fn wire(n: usize) -> Wire {
        let mut links = Links::new(Duration::from_millis(50), 1000);
        links.jitter = 0;
        Wire::new(links, n, 0)
    }

    fn near(time: u64, ms: f64) {
        assert!((time as f64 / MS as f64 - ms).abs() < 0.1, "{time} ns is not near {ms} ms");
    }

    #[test]
    fn one_write_takes_delay_and_transmission() {
        let mut wire = wire(2);
        let pipe = wire.open(0, 1);
        wire.write(0, pipe, vec![0; 1_448_000].into(), &mut Vec::new());
        near(finish(&mut wire, 0, 1)[0], 50.0 + 1514.0 * 8.0 / 1000.0);
    }

    #[test]
    fn an_uplink_is_shared_evenly() {
        let mut wire = wire(3);
        let pipes = [wire.open(0, 1), wire.open(0, 2)];
        for pipe in pipes {
            wire.write(0, pipe, vec![0; 1_448_000].into(), &mut Vec::new());
        }
        for done in finish(&mut wire, 0, 2) {
            near(done, 50.0 + 2.0 * 1514.0 * 8.0 / 1000.0);
        }
    }

    #[test]
    fn a_downlink_is_shared() {
        let mut wire = wire(3);
        let pipes = [wire.open(0, 2), wire.open(1, 2)];
        for pipe in pipes {
            wire.write(0, pipe, vec![0; 1_448_000].into(), &mut Vec::new());
        }
        for done in finish(&mut wire, 0, 2) {
            near(done, 50.0 + 2.0 * 1514.0 * 8.0 / 1000.0);
        }
    }

    #[test]
    fn a_short_write_passes_a_long_one_to_another_peer() {
        let mut wire = wire(3);
        let pipes = [wire.open(0, 1), wire.open(0, 2)];
        wire.write(0, pipes[0], vec![0; 1_448_000].into(), &mut Vec::new());
        wire.write(MS, pipes[1], vec![0; 100].into(), &mut Vec::new());
        near(finish(&mut wire, MS, 2)[1], 51.05);
    }

    #[test]
    fn a_window_opens_with_use_and_closes_without() {
        let mut wire = wire(2);
        wire.links.window = Control::Linux;
        let pipe = wire.open(0, 1);
        let mut send = |at: u64| {
            wire.write(at * MS, pipe, vec![0; 100_000].into(), &mut Vec::new());
            finish(&mut wire, at * MS, 1)[0] / MS - at
        };
        assert_eq!([send(0), send(300), send(5000)], [250, 50, 250]);
    }

    #[test]
    fn a_window_stays_open_until_the_rule_on_idle_connections_starts() {
        let mut wire = wire(2);
        (wire.links.window, wire.links.idle_from) = (Control::Linux, Duration::from_secs(6));
        let pipe = wire.open(0, 1);
        let mut send = |at: u64| {
            wire.write(at * MS, pipe, vec![0; 100_000].into(), &mut Vec::new());
            finish(&mut wire, at * MS, 1)[0] / MS - at
        };
        assert_eq!([send(0), send(5000), send(10_000)], [250, 50, 250]);
    }

    #[test]
    fn short_messages_keep_a_window_open() {
        let mut wire = wire(2);
        wire.links.window = Control::Linux;
        let pipe = wire.open(0, 1);
        let mut send = |at: u64, bytes: usize| {
            wire.write(at * MS, pipe, vec![0; bytes].into(), &mut Vec::new());
            finish(&mut wire, at * MS, 1)[0] / MS - at
        };
        send(0, 100_000);
        assert!((3..40).all(|step| send(100 * step, 3000) == 50));
        assert_eq!(send(4000, 100_000), 50);
    }

    #[test]
    fn one_idle_timeout_halves_a_window_once() {
        let mut wire = wire(2);
        wire.links.window = Control::Linux;
        let pipe = wire.open(0, 1);
        let mut send = |(at, bytes): (u64, usize)| {
            wire.write(at * MS, pipe, vec![0; bytes].into(), &mut Vec::new());
            finish(&mut wire, at * MS, 1)[0] / MS - at
        };
        assert_eq!([(0, 100_000), (650, 3000), (1100, 25_000)].map(&mut send), [250, 50, 50]);
    }

    /// Sends writes of these sizes at these times, loses the segments at these places in the order of
    /// departure, and gives the time in ms at which each write has been read.
    fn repaired(window: Control, writes: &[(u64, usize)], lost: &[u64]) -> Vec<u64> {
        let seeded = |seed| {
            let links =
                Links { jitter: 0, window, loss: 100_000, ..Links::new(Duration::from_millis(50), 1000) };
            Wire::new(links, 2, seed)
        };
        // The first seed whose draws lose just these segments.
        let draws =
            writes.iter().map(|write| write.1.div_ceil(SEGMENT) as u64).sum::<u64>() + lost.len() as u64;
        let fits = |seed: &u64| {
            let mut losses = seeded(*seed).losses;
            let mut draw = || losses.random_range(0..1_000_000 * SEGMENT as u64) < 100_000 * SEGMENT as u64;
            (0..draws).all(|place| draw() == lost.contains(&place))
        };
        let mut wire = seeded((0..).find(fits).expect("a seed"));
        let (pipe, mut out, mut now) = (wire.open(0, 1), Vec::new(), 0);
        for &(at, bytes) in writes {
            while now < at * MS {
                now = wire.advance(now, &mut out).map_or(at * MS, |next| next.clamp(now + 1, at * MS));
            }
            wire.write(now, pipe, vec![0; bytes].into(), &mut out);
        }
        while let Some(next) = wire.advance(now, &mut out) {
            now = next.max(now + 1);
        }
        let (mut read, mut ends, mut times) =
            (0, writes.iter().scan(0, |sum, w| Some((*sum += w.1, *sum).1)), vec![]);
        let mut end = ends.next();
        for event in out {
            if let Event::Bytes(_, at, bytes) = event {
                read += bytes.len();
                while end.is_some_and(|end| end <= read) {
                    times.push(at / MS);
                    end = ends.next();
                }
            }
        }
        times
    }

    #[test]
    fn a_lost_segment_is_sent_again_when_tcp_would_notice() {
        let (one, open) = (SEGMENT, Control::Open);
        assert_eq!(repaired(open, &[(0, 5 * one)], &[]), [50]);
        // Three later segments, one later segment, and none.
        assert_eq!(repaired(open, &[(0, 5 * one)], &[0]), [150]);
        assert_eq!(repaired(open, &[(0, 2 * one)], &[0]), [175]);
        assert_eq!(repaired(open, &[(0, one)], &[0]), [354]);
        assert_eq!(repaired(open, &[(0, 2 * one)], &[1]), [454]);
        // A second loss in one flight.
        assert_eq!(repaired(open, &[(0, 10 * one)], &[0, 8]), [150]);
        // A later write shows the loss, and waits for the repair.
        assert_eq!(repaired(open, &[(0, one), (60, one)], &[0]), [210, 210]);
        // The repair is lost as well.
        assert_eq!(repaired(open, &[(0, 5 * one)], &[0, 5]), [454]);
    }

    #[test]
    fn a_loss_cuts_a_window_once() {
        let writes = [(0, 10 * SEGMENT), (1000, 14 * SEGMENT)];
        assert_eq!(repaired(Control::Kept, &writes, &[]), [50, 1050]);
        assert_eq!(repaired(Control::Open, &writes, &[5, 6]), [150, 1050]);
        // Five acknowledgements open the window to 15 segments, and the three that show the loss to 18.
        assert_eq!(repaired(Control::Kept, &writes, &[5, 6]), [150, 1150]);
        let writes = [(0, 10 * SEGMENT), (1000, 12 * SEGMENT)];
        assert_eq!(repaired(Control::Kept, &writes, &[5, 6]), [150, 1050]);
    }

    #[test]
    fn a_long_transfer_under_loss_keeps_the_rate_of_its_window() {
        for (loss, least, most) in [(10_000, 9.0, 15.0), (1_000, 30.0, 50.0)] {
            let mut wire = wire(2);
            (wire.links.window, wire.links.loss) = (Control::Kept, loss);
            let pipe = wire.open(0, 1);
            wire.write(0, pipe, vec![0; 100_000 * SEGMENT].into(), &mut Vec::new());
            let segments = 100_000.0 / (finish(&mut wire, 0, 1)[0] as f64 / (100 * MS) as f64);
            assert!((least..most).contains(&segments), "{segments} segments in a round trip");
        }
    }

    #[test]
    fn a_cut_holds_bytes_until_it_heals() {
        let mut wire = wire(2);
        let pipe = wire.open(0, 1);
        wire.cut(0, 0, 1, true, &mut Vec::new());
        wire.write(0, pipe, vec![0; 100].into(), &mut Vec::new());
        assert_eq!(finish(&mut wire, 0, 1)[0], 0);
        wire.cut(200 * MS, 0, 1, false, &mut Vec::new());
        near(finish(&mut wire, 200 * MS, 1)[0], 250.0);
    }
}
