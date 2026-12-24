//! Runs any protocol over a simulated network on which one party cheats. For tests only.
//!
//! The usual pattern is to [`simulate`] an honest run, derive from it every [`Attack`] worth trying
//! with [`Run::wire_attacks`] and [`Run::hook_attacks`], and try them in a [`Sweep`].
//!
//! The environment variable `TF_FAULT_SECONDS` is the time allowed per sweep.

use crate::{Error, Link, Net, Result, cheat};
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::ErrorKind;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};
use tf_core::Prg;

/// A change to a byte string. Positions wrap around.
#[derive(Clone, Copy, Debug)]
pub enum Damage {
    /// Flips this bit.
    Flip(usize),
    /// Flips one bit in each of two neighbouring words, which cancels in an unweighted sum.
    FlipPair(usize),
    /// Flips every bit, padding included.
    Invert,
    /// Writes zeros.
    Zero,
    /// Writes random bytes.
    Garbage,
}

impl Damage {
    /// One damage of each sort for a string of `length` bytes, the most telling first.
    pub fn assortment(length: usize, coins: &mut Prg) -> [Self; 7] {
        let (first, second, last_byte) = (draw(coins), draw(coins), 8 * length.saturating_sub(1));
        use Damage::*;
        [Flip(first), Flip(0), Invert, FlipPair(second), Flip(last_byte), Zero, Garbage]
    }

    /// Applies the change and returns whether it made a difference.
    pub fn apply(self, bytes: &mut [u8]) -> bool {
        if bytes.is_empty() {
            return false;
        }
        let before = bytes.to_vec();
        let mut flip = |bit: usize| bytes[bit / 8 % before.len()] ^= 1 << (bit % 8);
        match self {
            Self::Flip(bit) => flip(bit),
            Self::FlipPair(bit) => [bit, bit + 64].into_iter().for_each(flip),
            Self::Invert => bytes.iter_mut().for_each(|byte| *byte ^= 0xff),
            Self::Zero => bytes.fill(0),
            Self::Garbage => Prg::from_os().fill(bytes),
        }
        bytes != before
    }
}

/// A 32-bit number, for choosing positions.
pub fn draw(coins: &mut Prg) -> usize {
    u32::from_le_bytes(coins.bytes()) as usize
}

/// One of the cheater's messages: its receiver, and how many it sent to that receiver before.
pub type Slot = (usize, usize);

/// The cheater's deviation.
#[derive(Clone, Debug, Default)]
pub enum Fault {
    /// None, or one that the test's own code makes.
    #[default]
    None,
    /// Damages these messages in the same way. Naming one copy of a broadcast is equivocation.
    Wire(Vec<Slot>, Damage),
    /// Drops the last byte of a message.
    Truncate(Slot),
    /// Repeats the latest earlier message of the same length.
    Replay(Slot),
    /// From this message on, replaces each message by one of the same length that the receiver has sent, if there is one.
    Mirror(Slot),
    /// Damages the value at a [`cheat::point`], after this many earlier visits.
    Hook(&'static str, usize, Damage),
}

/// Who cheats and how. The default is an honest run.
#[derive(Clone, Debug, Default)]
pub struct Attack {
    /// Parties that ignore their own failed checks. The first commits the fault.
    pub corrupt: Vec<usize>,
    /// The deviation.
    pub fault: Fault,
}

/// A message that was sent.
#[derive(Clone, Debug)]
pub struct Message {
    /// The sender.
    pub from: usize,
    /// The receiver and the position on that link.
    pub slot: Slot,
    /// The length in bytes.
    pub length: usize,
    /// Its first 32 bytes.
    pub prefix: Vec<u8>,
    /// The sender's [`Probe::step`] at the time.
    pub step: usize,
}

/// What the simulator observed.
#[derive(Default)]
pub struct Log {
    /// Every message, in the order sent.
    pub messages: Vec<Message>,
    /// The length of the value at each visit to a [`cheat::point`], by party and site.
    pub visits: BTreeMap<(usize, &'static str), Vec<usize>>,
    /// Every check that honest parties made, with the number of failures.
    pub checks: BTreeMap<&'static str, usize>,
    /// The cheater's [`Probe::step`] (for [`Fault::Mirror`], the receiver's) when the fault last changed something.
    /// In a protocol that retries at random, the slots of one fault can fall in different steps.
    pub fault_step: Option<usize>,
    /// Whether at some point every remaining party was waiting. They then all get an I/O error.
    pub deadlock: bool,
    /// After [`Probe::record`], every message in full as its receiver gets it, by sender and receiver.
    pub wire: BTreeMap<(usize, usize), Vec<Vec<u8>>>,
    /// After [`Probe::record`], the value at each visit to a [`cheat::point`], by party and site.
    pub values: BTreeMap<(usize, &'static str), Vec<Vec<u8>>>,
}

impl Log {
    /// The recorded messages as lines `msg FROM TO HEX`, for the replay in `lean/Test/Replay`.
    pub fn transcript(&self) -> String {
        let line = |(from, to), bytes: &Vec<u8>| format!("msg {from} {to} {}\n", hex(bytes));
        self.wire
            .iter()
            .flat_map(|(&link, messages)| messages.iter().map(move |bytes| line(link, bytes)))
            .collect()
    }
}

/// Hexadecimal digits, or `-` for no bytes.
pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() { "-".into() } else { bytes.iter().map(|byte| format!("{byte:02x}")).collect() }
}

/// The outcome of [`simulate`].
pub struct Run<T> {
    /// The honest parties and their results.
    pub honest: Vec<(usize, T)>,
    /// What the simulator observed.
    pub log: Log,
}

impl<T> Run<T> {
    /// Attacks on every message that `corrupt[0]` sent in this honest run, grouped by message.
    pub fn wire_attacks(&self, corrupt: &[usize], coins: &mut Prg) -> Vec<Vec<Attack>> {
        let sent: Vec<_> = self.log.messages.iter().filter(|message| message.from == corrupt[0]).collect();
        let mut groups = Vec::new();
        for copies in
            sent.chunk_by(|a, b| a.slot.0 != b.slot.0 && (a.length, &a.prefix) == (b.length, &b.prefix))
        {
            let damages = Damage::assortment(copies[0].length, coins);
            let slots: Vec<_> = copies.iter().map(|message| message.slot).collect();
            for &slot in &slots {
                let mut faults = damages.map(|damage| Fault::Wire(vec![slot], damage)).to_vec();
                faults.splice(1..1, [Fault::Mirror(slot), Fault::Replay(slot), Fault::Truncate(slot)]);
                groups.push(faults);
            }
            if slots.len() > 1 {
                groups.push(damages.map(|damage| Fault::Wire(slots.clone(), damage)).to_vec());
            }
        }
        let attack = |fault| Attack { corrupt: corrupt.to_vec(), fault };
        groups.into_iter().map(|faults| faults.into_iter().map(attack).collect()).collect()
    }

    /// Attacks on every [`cheat::point`] that `corrupt[0]` passed in this honest run, grouped by visit.
    pub fn hook_attacks(&self, corrupt: &[usize], coins: &mut Prg) -> Vec<Vec<Attack>> {
        let mut groups = Vec::new();
        for (&(_, site), lengths) in self.log.visits.iter().filter(|(key, _)| key.0 == corrupt[0]) {
            for (visit, &length) in lengths.iter().enumerate() {
                let attack =
                    |damage| Attack { corrupt: corrupt.to_vec(), fault: Fault::Hook(site, visit, damage) };
                groups.push(Damage::assortment(length, coins).map(attack).to_vec());
            }
        }
        groups
    }
}

#[derive(Default)]
struct Pipe {
    queue: VecDeque<(u32, Vec<u8>)>,
    sent: usize,
    received: usize,
    closed: bool,
    awaited: bool,
    /// Earlier messages by length, kept only where the fault needs them.
    history: HashMap<usize, VecDeque<Vec<u8>>>,
}

struct State {
    /// Indexed by sender, then receiver.
    pipes: Vec<Vec<Pipe>>,
    steps: Vec<usize>,
    running: usize,
    recording: bool,
    log: Log,
}

struct World {
    attack: Attack,
    state: Mutex<State>,
    changed: Condvar,
}

/// One party's handle on the simulator.
#[derive(Clone)]
pub struct Probe {
    world: Arc<World>,
    me: usize,
}

impl Probe {
    /// Labels what this party does from now on, for the [`Log`].
    pub fn step(&self, step: usize) {
        self.state().steps[self.me] = step;
    }

    /// Fills [`Log::wire`] and [`Log::values`]. Every party calls it before its first message.
    pub fn record(&self) {
        self.state().recording = true;
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.world.state.lock().expect("the simulator does not panic")
    }

    fn fault_of(&self, party: usize) -> &Fault {
        if self.world.attack.corrupt.first() == Some(&party) {
            &self.world.attack.fault
        } else {
            &Fault::None
        }
    }
}

impl cheat::Script for Probe {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        let state = &mut *self.state();
        let visits = state.log.visits.entry((self.me, site)).or_default();
        if let Fault::Hook(target, visit, damage) = *self.fault_of(self.me)
            && (target, visit) == (site, visits.len())
            && damage.apply(value)
        {
            state.log.fault_step = Some(state.steps[self.me]);
        }
        visits.push(value.len());
        if state.recording {
            state.log.values.entry((self.me, site)).or_default().push(value.to_vec());
        }
    }

    fn verdict(&mut self, check: &'static str, passed: bool) -> bool {
        if self.world.attack.corrupt.contains(&self.me) {
            return true;
        }
        *self.state().log.checks.entry(check).or_default() += usize::from(!passed);
        passed
    }
}

struct SimulatedLink {
    probe: Probe,
    peer: usize,
}

impl Link for SimulatedLink {
    /// Never fails: a cheater would keep listening whatever happened.
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        let (from, state) = (self.probe.me, &mut *self.probe.state());
        let (pipe, step) = (&mut state.pipes[from][self.peer], state.steps[from]);
        let (slot, length, mut bytes) = ((self.peer, pipe.sent), message.len(), message.to_vec());
        match self.probe.fault_of(from) {
            Fault::Wire(slots, damage) if slots.contains(&slot) => _ = damage.apply(&mut bytes),
            Fault::Truncate(target) if *target == slot => _ = bytes.pop(),
            Fault::Replay(target) if target.0 == self.peer => {
                if let Some(mut earlier) = pipe.history.insert(length, [bytes.clone()].into())
                    && *target == slot
                {
                    bytes = earlier.pop_back().expect("inserted with one message");
                }
            }
            _ => {}
        }
        if matches!(self.probe.fault_of(self.peer), Fault::Mirror((victim, _)) if *victim == from) {
            pipe.history.entry(length).or_default().push_back(bytes.clone());
        }
        if bytes != message {
            state.log.fault_step = Some(step);
        }
        state.log.messages.push(Message {
            from,
            slot,
            length,
            prefix: message[..length.min(32)].to_vec(),
            step,
        });
        if state.recording {
            state.log.wire.entry((from, self.peer)).or_default().push(bytes.clone());
        }
        pipe.sent += 1;
        pipe.queue.push_back((depth, bytes));
        self.probe.world.changed.notify_all();
        Ok(())
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        let (me, peer, changed) = (self.probe.me, self.peer, &self.probe.world.changed);
        let mut state = self.probe.state();
        let (depth, mut bytes) = loop {
            if let Some(next) = state.pipes[peer][me].queue.pop_front() {
                break next;
            }
            if state.pipes[peer][me].closed || state.log.deadlock {
                return Err(Error::Io(ErrorKind::UnexpectedEof.into()));
            }
            state.pipes[peer][me].awaited = true;
            let stuck = |pipe: &&Pipe| pipe.awaited && pipe.queue.is_empty() && !pipe.closed;
            if state.pipes.iter().flatten().filter(stuck).count() == state.running {
                state.log.deadlock = true;
                changed.notify_all();
            } else {
                state = changed.wait(state).expect("the simulator does not panic");
            }
            state.pipes[peer][me].awaited = false;
        };
        let state = &mut *state;
        if let Fault::Mirror((_, first)) = *self.probe.fault_of(peer)
            && let Some(own) =
                state.pipes[me][peer].history.get_mut(&bytes.len()).and_then(VecDeque::pop_front)
            && state.pipes[peer][me].received >= first
            && own != bytes
        {
            if let Some(messages) = state.log.wire.get_mut(&(peer, me)) {
                messages[state.pipes[peer][me].received].clone_from(&own);
            }
            bytes = own;
            state.log.fault_step = Some(state.steps[me]);
        }
        state.pipes[peer][me].received += 1;
        if bytes.len() != message.len() {
            return Err(Error::Abort("message length"));
        }
        message.copy_from_slice(&bytes);
        Ok(depth)
    }
}

impl Drop for SimulatedLink {
    fn drop(&mut self) {
        self.probe.state().pipes[self.probe.me][self.peer].closed = true;
        self.probe.world.changed.notify_all();
    }
}

/// Counts a party as running until it returns or panics.
struct Running(Probe);

impl Drop for Running {
    fn drop(&mut self) {
        self.0.state().running -= 1;
        self.0.world.changed.notify_all();
    }
}

/// Runs `party` once per party under `attack`. Panics if an honest party panics.
pub fn simulate<T: Send>(parties: usize, attack: &Attack, party: impl Fn(Net, &Probe) -> T + Sync) -> Run<T> {
    let pipes = (0..parties).map(|_| (0..parties).map(|_| Pipe::default()).collect()).collect();
    let (steps, log) = (vec![0; parties], Log::default());
    let state = Mutex::new(State { pipes, steps, running: parties, recording: false, log });
    let world = Arc::new(World { attack: attack.clone(), state, changed: Condvar::new() });
    let play = |me| {
        let Running(probe) = &Running(Probe { world: world.clone(), me });
        cheat::follow(probe.clone());
        let link = |peer| {
            (peer != me).then(|| Box::new(SimulatedLink { probe: probe.clone(), peer }) as Box<dyn Link>)
        };
        party(crate::memory::named((0..parties).map(link).collect()), probe)
    };
    let results: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..parties).map(|me| scope.spawn(move || play(me))).collect();
        threads.into_iter().map(|thread| thread.join()).collect()
    });
    let honest = results.into_iter().enumerate().filter(|(me, _)| !attack.corrupt.contains(me));
    let honest = honest
        .map(|(me, result)| (me, result.unwrap_or_else(|_| panic!("party {me} panicked under {attack:?}"))));
    let log = std::mem::take(&mut world.state.lock().expect("the simulator does not panic").log);
    Run { honest: honest.collect(), log }
}

/// What a series of attacks achieved.
#[derive(Debug, Default)]
pub struct Sweep {
    /// The attacks tried.
    pub tried: usize,
    /// How many of them made some honest check fail.
    pub caught: usize,
    /// Every check that honest parties made, with the number of attacks under which it failed.
    pub checks: BTreeMap<&'static str, usize>,
}

impl Sweep {
    /// Tries the first attack of every group in random order, then the second, and so on until
    /// none is left or time is up. `attempt` panics if an attack succeeds. Prints the coverage.
    pub fn run<A>(name: &str, mut groups: Vec<Vec<A>>, mut attempt: impl FnMut(&A) -> Log) -> Self {
        let seconds =
            std::env::var("TF_FAULT_SECONDS").map_or(10, |text| text.parse().expect("whole seconds"));
        let deadline = Instant::now() + Duration::from_secs(seconds);
        let mut coins = Prg::from_os();
        groups.sort_by_cached_key(|_| draw(&mut coins));
        let passes = 0..groups.iter().map(Vec::len).max().unwrap_or(0);
        let attacks: Vec<_> =
            passes.flat_map(|pass| groups.iter().filter_map(move |group| group.get(pass))).collect();
        let mut sweep = Self::default();
        for attack in attacks.iter().take_while(|_| Instant::now() < deadline) {
            let log = attempt(attack);
            sweep.tried += 1;
            sweep.caught += usize::from(log.checks.values().any(|&failures| failures > 0));
            for (check, failures) in log.checks {
                *sweep.checks.entry(check).or_default() += usize::from(failures > 0);
            }
        }
        println!("{name}: {} attacks on {} targets; {sweep:?}", attacks.len(), groups.len());
        sweep
    }
}
