//! A run of all validators, on the simulated clock or on the real one.
use crate::{
    charged::{Charged, Costs, Elect},
    context::{Context, Host, Runtime},
    cpu::{Charge, Cores},
    fabric::Fabric,
    forms::Form,
    lattice::Library,
    node::{self, CHANNEL_NAMES, Member, Setup, Timers},
    outsider::{mute, one_holder, outsider, stops},
    probe::{CHANNELS, Probe, one_chain},
    store::Store,
    wire::Links,
};
use chain_relay::Settings;
use commonware_consensus::simplex::elector::Config as _;
use commonware_cryptography::certificate::Scheme as _;
use commonware_macros::select;
use commonware_runtime::{Clock, Runner, Spawner, Supervisor, deterministic, tokio};
#[cfg(target_os = "linux")]
use rustix::thread::{CpuSet, sched_getaffinity, sched_setaffinity};
use std::{
    collections::BTreeMap,
    marker::PhantomData,
    ops::Range,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst},
    },
    thread,
    time::{Duration, Instant, UNIX_EPOCH},
};

/// The channel on which past blocks are fetched.
const BACKFILL: usize = 3;
const _: () = assert!(matches!(CHANNEL_NAMES[BACKFILL].as_bytes(), b"backfill"));

/// What goes wrong in a run.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Fault {
    /// Nothing.
    Calm,
    /// f validators never start. They are spread evenly over the order of the committee.
    SilentSpread,
    /// f validators never start. They are neighbours in the order of the committee.
    SilentRow,
    /// f + 1 validators never start, so no block can become final.
    TooManySilent,
    /// The last f validators stop when the window opens.
    Stop,
    /// The last f validators vote and never propose.
    Mute,
    /// The last f validators withhold messages, so that their blocks are notarized at one honest validator.
    OneHolder,
    /// An outsider floods the leaders that it knows. Its flood lands one link delay after it learns them.
    Flood,
    /// The last validator starts when the span opens, on an empty store.
    Late,
}

impl Fault {
    /// All faults.
    pub const ALL: [Self; 9] = [
        Self::Calm,
        Self::SilentSpread,
        Self::SilentRow,
        Self::TooManySilent,
        Self::Stop,
        Self::Mute,
        Self::OneHolder,
        Self::Flood,
        Self::Late,
    ];

    /// The name in rows.
    pub fn name(self) -> &'static str {
        let names = "calm silent-spread silent-row too-many-silent stop mute one-holder flood late";
        names.split(' ').nth(self as usize).expect("a name")
    }
}

/// The setting of a run.
#[derive(Clone, Debug)]
pub struct Scenario {
    /// The number of validators.
    pub n: usize,
    /// The size of a block's payload.
    pub payload: usize,
    /// The links.
    pub links: Links,
    /// The cores of each validator.
    pub cores: usize,
    /// What goes wrong.
    pub fault: Fault,
    /// The implementation of ML-DSA.
    pub library: Library,
    /// The settings of the relay, if certificates go through it.
    pub relay: Option<Settings>,
    /// Time added to the signing of each vote of Simplex.
    pub slow: Duration,
    /// The time that a sync of the store takes.
    pub sync: Duration,
    /// The timers of consensus.
    pub timers: Timers,
    /// The time from the start of consensus to the start of the window.
    pub warm: Duration,
    /// The time over which the run is measured. The span stays open while a card waits for a root, up to three
    /// times as long. Beside mute leaders it waits up to twice as long for its first block, and for its last turn.
    pub window: Duration,
    /// The seed of keys, jitter and, on the simulated clock, the order of tasks.
    pub seed: u64,
}

impl Scenario {
    /// A calm run with two cores for each validator, on links of 50 ms and 1 Gbit/s.
    pub fn new(n: usize, payload: usize) -> Self {
        Self {
            n,
            payload,
            links: Links::new(Duration::from_millis(50), 1000),
            cores: 2,
            fault: Fault::Calm,
            library: Library::Plain,
            relay: None,
            slow: Duration::ZERO,
            sync: Duration::ZERO,
            timers: Timers::default(),
            warm: Duration::from_secs(3),
            window: Duration::from_secs(10),
            seed: 1,
        }
    }

    /// The validators that run.
    pub fn live(&self) -> Vec<usize> {
        let (n, f) = (self.n, (self.n - 1) / 3);
        let silent = |i: usize| match self.fault {
            Fault::SilentSpread => i % 3 == 2 && i / 3 < f,
            Fault::SilentRow => i >= n - f,
            Fault::TooManySilent => i >= n - f - 1,
            _ => false,
        };
        (0..n).filter(|&i| !silent(i)).collect()
    }
}

/// What a run measured in its window, over the validators that no fault makes corrupt. A form's liars count.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Outcome {
    /// Final blocks at the median validator.
    pub blocks: u64,
    /// Final blocks in a second at the median validator.
    pub rate: f64,
    /// The median and the 99th percentile of the time from a proposal to the application, in ms.
    pub latency: [f64; 2],
    /// For each final block, the time in ms from its finality at the median validator until the first
    /// validator, and the median validator, holds the result of the service.
    pub lag: [Vec<f64>; 2],
    /// The share of final blocks that have a result of their own.
    pub served: f64,
    /// The longest time with no final block at the median validator, in ms.
    pub gap: f64,
    /// Bytes of messages that the mean validator sends in a second, by channel.
    pub sent: [f64; CHANNELS],
    /// Bytes that it writes to its connections in a second.
    pub wire: f64,
    /// The processor time that it uses in a second, in ms.
    pub cpu: f64,
    /// Polls of its tasks in a second, on the simulated clock.
    pub polls: f64,
    /// Views that ended with no block, at validator 0.
    pub empty: u64,
    /// The newest view with a certificate at validator 0.
    pub view: u64,
    /// Sends that the rate limit dropped unseen by their callers, in the whole run.
    pub dropped: u64,
    /// Final blocks whose result had not reached any validator, and the median validator, when the run ended.
    pub unserved: [u64; 2],
    /// Cards under the root's signature that the validators took in the span.
    pub rooted: u64,
    /// Cards that waited for it when the span ended.
    pub unrooted: u64,
    /// The length of the span, in ms.
    pub span: f64,
    /// For a validator that starts late: the ms until it holds the newest block that all others hold, the
    /// height of the chain at its start, and the bytes that it has read in all and of past blocks.
    pub joined: Option<[f64; 4]>,
    /// Whether, beside mute leaders, the wait for the first block or for the last turn met its limit.
    pub cut: bool,
    /// How often a validator blocked a peer in the whole run.
    pub blocked: u64,
    /// Whether all validators hold one chain with no gap.
    pub one_chain: bool,
    /// Whether each validator was pinned to processors on cores that no other used, on the real clock.
    pub pinned: bool,
    /// The mean lateness of deliveries on the real clock, in ms.
    pub late: f64,
}

/// Blocks in a second. In a calm run the span from the first block to the last gives the rate with no
/// rounding, unless the chain stood still at either end of the window.
fn rate(times: &[u64], window: Range<u64>, calm: bool) -> f64 {
    if let [first, _, .., last] = *times {
        let (gaps, span) = (times.len() as u64 - 1, last - first);
        if calm && (first - window.start).max(window.end - last) * gaps <= 2 * span {
            return gaps as f64 * 1e9 / span as f64;
        }
    }
    times.len() as f64 * 1e9 / (window.end - window.start) as f64
}

/// The counts of all validators at one time.
#[derive(Default)]
struct Counts {
    at: u64,
    sent: [u64; CHANNELS],
    wire: u64,
    cpu: u64,
    polls: u64,
    rooted: u64,
    unrooted: u64,
}

/// The hosts and records of a run.
struct World {
    scenario: Scenario,
    fabric: Arc<Fabric>,
    hosts: Vec<(Host, Arc<Probe>)>,
    ready: AtomicUsize,
    start: AtomicU64,
    open: Arc<AtomicBool>,
    /// Whether a service runs, and whether its results cover lower heights.
    service: OnceLock<bool>,
}

impl World {
    fn new(scenario: &Scenario, charge: Charge, fabric: Arc<Fabric>) -> Arc<Self> {
        let host = |index| Host {
            index,
            fabric: fabric.clone(),
            cores: Cores::new(scenario.cores, charge, fabric.clone()),
            store: Store::new(fabric.clone(), scenario.sync.as_nanos() as u64),
        };
        let hosts = scenario.live().into_iter().map(|index| (host(index), Arc::default())).collect();
        let (ready, start) = (AtomicUsize::new(0), AtomicU64::new(0));
        let (open, service) = (Arc::default(), OnceLock::new());
        Arc::new(Self { scenario: scenario.clone(), fabric, hosts, ready, start, open, service })
    }

    /// The number of validators that start together.
    fn early(&self) -> usize {
        self.hosts.len() - usize::from(self.scenario.fault == Fault::Late)
    }

    /// Resolves at one time for all validators, soon after the last is connected.
    async fn gate(&self) {
        if self.ready.fetch_add(1, SeqCst) + 1 == self.early() {
            self.start.store(self.fabric.now() + 500_000_000, SeqCst);
        }
        self.started().await;
    }

    /// Resolves when the validator at this place may start, with the number of peers that it waits for.
    async fn enter(&self, place: usize) -> usize {
        while place >= self.early() && !self.open.load(SeqCst) {
            self.fabric.sleep_until(self.fabric.now() + 1_000_000).await;
        }
        if place < self.early() { self.early() - 1 } else { 0 }
    }

    async fn started(&self) -> u64 {
        while self.start.load(SeqCst) == 0 {
            self.fabric.sleep_until(self.fabric.now() + 20_000_000).await;
        }
        self.fabric.sleep_until(self.start.load(SeqCst)).await;
        self.start.load(SeqCst)
    }

    /// The validators that no fault makes corrupt, over which figures are taken. A form's liars count.
    fn honest(&self) -> &[(Host, Arc<Probe>)] {
        let acting = matches!(self.scenario.fault, Fault::Stop | Fault::Mute | Fault::OneHolder);
        let corrupt = if acting { (self.scenario.n - 1) / 3 } else { 0 };
        &self.hosts[..self.early() - corrupt]
    }

    fn counts(&self) -> Counts {
        let mut counts = Counts { at: self.fabric.now(), unrooted: self.unrooted(), ..Counts::default() };
        for (host, probe) in self.honest() {
            for (sum, sent) in counts.sent.iter_mut().zip(&probe.sent) {
                *sum += sent.load(SeqCst);
            }
            let (cpu, polls) = host.cores.used();
            counts.wire += self.fabric.sent(host.index);
            counts.cpu += cpu;
            counts.polls += polls;
            counts.rooted += probe.rooted.load(SeqCst);
        }
        counts
    }

    /// The cards that wait for the signature of a root.
    fn unrooted(&self) -> u64 {
        let waiting = |probe: &Probe| probe.vouched.load(SeqCst).saturating_sub(probe.rooted.load(SeqCst));
        self.honest().iter().map(|(_, probe)| waiting(probe)).sum()
    }

    /// Lets the service go on for 5 s, and gives its lags. A validator with no result counts to that end.
    async fn service(&self, window: Range<u64>) -> ([Vec<f64>; 2], f64, [u64; 2]) {
        let Some(&covers) = self.service.get() else { return Default::default() };
        let end = window.end + 5_000_000_000;
        self.fabric.sleep_until(end).await;
        let mut finals: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        let mut results = Vec::new();
        for (_, probe) in self.honest() {
            probe.blocks.lock().iter().for_each(|b| finals.entry(b.height).or_default().push(b.received));
            results.push(probe.served.lock().clone());
        }
        let median = |mut times: Vec<u64>| {
            times.sort();
            times[times.len() / 2]
        };
        let (mut lags, mut own, mut unserved) = ([Vec::new(), Vec::new()], 0, [0; 2]);
        for (height, at) in finals.into_iter().map(|(height, times)| (height, median(times))) {
            if window.contains(&at) {
                let serves = |result: &&(u64, u64)| result.0 == height || covers && result.0 > height;
                let held = |of: &Vec<(u64, u64)>| of.iter().filter(serves).map(|result| result.1).min();
                let times: Vec<u64> = results.iter().map(|of| held(of).unwrap_or(end)).collect();
                let times = [*times.iter().min().expect("a validator"), median(times)];
                for (place, time) in times.into_iter().enumerate() {
                    lags[place].push(time.saturating_sub(at) as f64 / 1e6);
                    unserved[place] += u64::from(time >= end);
                }
                own += usize::from(results.iter().flatten().any(|result| result.0 == height));
            }
        }
        let share = own as f64 / lags[0].len().max(1) as f64;
        (lags, share, unserved)
    }

    /// Waits for the window to pass, and sums it up.
    async fn measure(&self) -> Outcome {
        let from = self.started().await + self.scenario.warm.as_nanos() as u64;
        let window = self.scenario.window.as_nanos() as u64;
        self.fabric.sleep_until(from).await;
        // Beside leaders that never propose, blocks come in bursts, so the span runs over whole turns, from a
        // block that all hold.
        let (mute, honest) = (self.scenario.fault == Fault::Mute, self.honest());
        let blocks = || honest.iter().map(|(_, probe)| probe.blocks.lock().len()).min().unwrap_or(0);
        let until = async |limit: u64, done: &dyn Fn() -> bool| {
            while !done() && self.fabric.now() < limit {
                self.fabric.sleep_until(self.fabric.now() + 1_000_000).await;
            }
            done()
        };
        let before = blocks();
        let begun = until(from + 2 * window, &|| !mute || blocks() > before).await;
        let (from, before) = (self.fabric.now().max(from), blocks());
        self.fabric.lateness();
        self.open.store(true, SeqCst);
        let first = self.counts();
        let mut joined = None;
        if let Some((_, probe)) = self.hosts.get(self.early())
            && until(from + window, &|| probe.blocks.lock().len() >= blocks()).await
        {
            let time = (self.fabric.now() - from) as f64 / 1e6;
            let read = probe.read.each_ref().map(|bytes| bytes.load(SeqCst) as f64);
            joined = Some([time, (before - 1) as f64, read.iter().sum(), read[BACKFILL]]);
        }
        self.fabric.sleep_until(from + window).await;
        // The span stays open while a card waits for the root, up to three times its length.
        until(from + 3 * window, &|| self.unrooted() == 0).await;
        // The wait for the last turn starts here and has a limit of its own, so a late root does not cut it.
        let (turns, limit) = ((blocks() - before) / honest.len() + 1, self.fabric.now() + 2 * window);
        let ended = until(limit, &|| !mute || blocks() >= before + turns * honest.len()).await;
        let (last, late) = (self.counts(), self.fabric.lateness());
        let inside = |at: u64| first.at <= at && at < last.at;
        let (mut latency, mut rates, mut gaps) = (Vec::new(), Vec::new(), Vec::new());
        for (_, probe) in self.honest() {
            let blocks = probe.blocks.lock();
            let blocks: Vec<_> = blocks.iter().filter(|block| inside(block.received)).collect();
            latency.extend(blocks.iter().map(|block| (block.received - block.proposed) as f64 / 1e6));
            let times: Vec<u64> = blocks.iter().map(|block| block.received).collect();
            let edges = [&[first.at], &times[..], &[last.at]].concat();
            gaps.push(edges.windows(2).map(|pair| pair[1] - pair[0]).max().unwrap_or(0) as f64 / 1e6);
            let calm = self.scenario.fault == Fault::Calm;
            rates.push((rate(&times, first.at..last.at, calm), times.len() as u64));
        }
        rates.sort_by(|a, b| a.0.total_cmp(&b.0));
        latency.sort_by(f64::total_cmp);
        gaps.sort_by(f64::total_cmp);
        let quantile = |of: &[f64], p: f64| of.get((p * of.len() as f64) as usize).copied().unwrap_or(0.0);
        let each = |from: u64, to: u64| {
            (to - from) as f64 * 1e9 / (last.at - first.at) as f64 / self.honest().len() as f64
        };
        let (rate, blocks) = rates[rates.len() / 2];
        let (lag, served, unserved) = self.service(first.at..last.at).await;
        let checked = || self.honest().iter().chain(&self.hosts[self.early()..]);
        let logs: Vec<_> = checked().map(|(_, probe)| probe.blocks.lock().clone()).collect();
        Outcome {
            blocks,
            rate,
            latency: [0.5, 0.99].map(|p| quantile(&latency, p)),
            lag,
            served,
            gap: gaps[gaps.len() / 2],
            sent: std::array::from_fn(|channel| each(first.sent[channel], last.sent[channel])),
            wire: each(first.wire, last.wire),
            cpu: each(first.cpu, last.cpu) / 1e6,
            polls: each(first.polls, last.polls),
            empty: self.hosts[0].1.empty.lock().iter().filter(|&&at| inside(at)).count() as u64,
            view: self.hosts[0].1.view.load(SeqCst),
            dropped: self.honest().iter().map(|(_, probe)| probe.dropped.load(SeqCst)).sum(),
            unserved,
            rooted: last.rooted - first.rooted,
            unrooted: last.unrooted,
            span: (last.at - first.at) as f64 / 1e6,
            joined,
            cut: !(begun && ended),
            blocked: checked().map(|(_, probe)| probe.blocked.load(SeqCst)).sum(),
            one_chain: one_chain(logs.iter().map(|log| &log[..])),
            pinned: false,
            late: late[1] as f64 / late[0].max(1) as f64 / 1e6,
        }
    }
}

type SetupOf<F> = Setup<
    Charged<<F as Form>::Scheme>,
    <F as Form>::Hasher,
    Elect<<F as Form>::Elector, <F as Form>::Scheme>,
    <F as Form>::Handshake,
>;

/// The validators that run, and the outsider's task if there is one.
fn cast<F: Form>(
    world: &World,
    costs: Costs,
) -> (Vec<SetupOf<F>>, Option<impl Future<Output = ()> + Send + use<F>>) {
    let (scenario, costs) = (&world.scenario, Arc::new(costs));
    scenario.library.choose();
    let members = F::committee(scenario.n as u32, scenario.seed);
    let elector = Elect(F::elector(), PhantomData);
    let (observer, task) = (scenario.fault == Fault::Flood)
        .then(|| {
            let elector = elector.clone().build(members[0].scheme.participants());
            outsider(elector, world.fabric.clone(), scenario.links.mean().as_nanos() as u64)
        })
        .unzip();
    if let Some(service) = &members[0].service {
        world.service.get_or_init(|| service.covers);
    }
    let keys: Vec<_> = members[0].scheme.participants().iter().cloned().collect();
    let schemes = members.iter().map(|member| member.scheme.clone()).collect();
    let schemes = match F::SHARED {
        Some(unique) => Charged::sharing(schemes, unique),
        None => Charged::apart(schemes),
    };
    let mut members: Vec<_> = members.into_iter().zip(schemes).map(Some).collect();
    let setup = |(host, probe): &(Host, Arc<Probe>)| {
        let (Member { handshake, service, inbox, .. }, scheme) =
            members[host.index].take().expect("a member per host");
        let scheme = scheme.at(costs.clone(), scenario.slow.as_nanos() as u64);
        Setup {
            member: Member { scheme, handshake, service, inbox },
            elector: elector.clone(),
            relay: scenario.relay.map(|settings| (F::LAYOUT.expect("a form with lists"), settings)),
            open: world.open.clone(),
            payload: scenario.payload,
            timers: scenario.timers,
            keep: if scenario.fault == Fault::Late { u64::MAX } else { 30 },
            probe: probe.clone(),
            only: match scenario.fault {
                _ if host.index < scenario.n - (world.early() - world.honest().len()) => None,
                Fault::Stop => Some(stops(keys.clone(), world.open.clone())),
                Fault::Mute => Some(mute(keys.clone(), probe.clone())),
                _ => Some(one_holder(keys.clone(), probe.clone())),
            },
            observer: observer.clone(),
        }
    };
    (world.hosts.iter().map(setup).collect(), task)
}

/// Runs on the deterministic runtime, in one thread. The costs of the scheme serve where work is charged
/// by a table.
pub fn simulated<F: Form>(scenario: &Scenario, charge: Charge, costs: Costs) -> Outcome {
    let config = deterministic::Config::new().with_seed(scenario.seed).with_cycle(Duration::from_nanos(1));
    deterministic::Runner::new(config).start(|context| async move {
        let clock = context.child("clock");
        let clock =
            move || clock.current().duration_since(UNIX_EPOCH).expect("a later time").as_nanos() as u64;
        let fabric = Fabric::new(scenario.links.clone(), scenario.n, scenario.seed, clock);
        drive(context.child("links"), fabric.clone());
        let world = World::new(scenario, charge, fabric);
        let (setups, outsider) = cast::<F>(&world, costs);
        if let Some(task) = outsider {
            context.child("outsider").spawn(|_| task);
        }
        for (place, (setup, (host, _))) in setups.into_iter().zip(&world.hosts).enumerate() {
            let world = world.clone();
            let context = context.child("validator").with_attribute("index", host.index);
            Context::new(Runtime::Simulated(context), host.clone()).spawn(move |context| async move {
                node::run(context, setup, world.enter(place).await, world.gate()).await
            });
        }
        let outcome = world.measure().await;
        world.fabric.clear();
        outcome
    })
}

/// Starts the task that moves the links and alarms on with the clock of the deterministic runtime.
pub fn drive(context: deterministic::Context, fabric: Arc<Fabric>) {
    context.spawn(|context| async move {
        loop {
            let next = fabric.step();
            let alarm = context.sleep_until(UNIX_EPOCH + Duration::from_nanos(next.min(1 << 62)));
            select! {
                _ = alarm => {},
                _ = fabric.sooner(next) => {},
            }
        }
    });
}

/// Keeps the calling thread, and the threads that it starts, on these processors.
#[cfg(target_os = "linux")]
fn pin(processors: &[usize]) {
    let mut set = CpuSet::new();
    processors.iter().for_each(|&processor| set.set(processor));
    sched_setaffinity(None, &set).expect("processors that the process may use");
}

/// The processors for the links and for each validator, and whether no core serves two validators.
type Places = (Vec<Vec<usize>>, bool);

/// Whether validators have places, and no two of them on one core.
fn pinned(places: &Option<Places>) -> bool {
    places.as_ref().is_some_and(|(_, apart)| *apart)
}

/// Deals out the hardware threads of these cores, if they are enough. The links have a core of their own. Where
/// whole cores are too few, validators take hardware threads in a row and may share a core.
#[cfg(any(target_os = "linux", test))]
fn deal(cores: &[Vec<usize>], validators: usize, each: usize) -> Option<Places> {
    let (links, cores) = cores.split_first()?;
    let whole = cores.len() >= validators * each;
    let used = |core: &[usize]| core[..if whole { 1 } else { core.len() }].to_vec();
    let on = |(at, core): (usize, &Vec<usize>)| used(core).into_iter().map(move |thread| (at, thread));
    let threads: Vec<(usize, usize)> = cores.iter().enumerate().flat_map(on).collect();
    let shares: Vec<_> = threads.chunks_exact(each).take(validators).collect();
    let apart = shares.windows(2).all(|pair| pair[0][each - 1].0 != pair[1][0].0);
    let shares = shares.iter().map(|share| share.iter().map(|(_, thread)| *thread).collect());
    let places: Vec<_> = [links[..1].to_vec()].into_iter().chain(shares).collect();
    (places.len() > validators).then_some((places, apart))
}

/// The places on the processors that the process may use.
#[cfg(target_os = "linux")]
fn places(validators: usize, each: usize) -> Option<Places> {
    let allowed = sched_getaffinity(None).ok()?;
    let mut cores: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for processor in (0..CpuSet::MAX_CPU).filter(|&processor| allowed.is_set(processor)) {
        let twins = format!("/sys/devices/system/cpu/cpu{processor}/topology/thread_siblings_list");
        cores.entry(std::fs::read_to_string(twins).ok()?).or_default().push(processor);
    }
    deal(&cores.into_values().collect::<Vec<_>>(), validators, each)
}

/// Threads are pinned on Linux alone.
#[cfg(not(target_os = "linux"))]
fn pin(_: &[usize]) {}

#[cfg(not(target_os = "linux"))]
fn places(_: usize, _: usize) -> Option<Places> {
    None
}

/// Sets a flag when it is dropped, so that a panic ends all threads.
struct Raise<'a>(&'a AtomicBool);

impl Drop for Raise<'_> {
    fn drop(&mut self) {
        self.0.store(true, SeqCst);
    }
}

/// Runs in real time. Each validator has a tokio runtime of its own, with one worker for each core. If
/// the machine has processors enough, each validator and the links are pinned to their own.
pub fn real<F: Form>(scenario: &Scenario) -> Outcome {
    let begin = Instant::now();
    let clock = move || begin.elapsed().as_nanos() as u64;
    let fabric = Fabric::new(scenario.links.clone(), scenario.n, scenario.seed, clock);
    let world = World::new(scenario, Charge::Real, fabric.clone());
    let (setups, outsider) = cast::<F>(&world, Default::default());
    let places = places(world.hosts.len(), scenario.cores);
    let pin = |place: usize| places.iter().for_each(|(places, _)| pin(&places[place]));
    let (stop, end) = (AtomicBool::new(false), AtomicBool::new(false));
    thread::scope(|scope| {
        let _ends = [Raise(&stop), Raise(&end)];
        let (stopped, failed) = futures::channel::oneshot::channel();
        scope.spawn(|| {
            while !stop.load(SeqCst) {
                thread::sleep(Duration::from_millis(50));
            }
            let _ = stopped.send(());
        });
        scope.spawn(|| {
            let _ends = Raise(&stop);
            pin(0);
            while !end.load(SeqCst) {
                fabric.step();
                while fabric.now() < fabric.next() && !end.load(SeqCst) {
                    std::hint::spin_loop();
                }
            }
        });
        let mut validators = Vec::new();
        for (place, (setup, (host, _))) in setups.into_iter().zip(&world.hosts).enumerate() {
            let (world, stop) = (&world, &stop);
            validators.push(scope.spawn(move || {
                let _ends = Raise(stop);
                pin(1 + place);
                let config = tokio::Config::new().with_worker_threads(scenario.cores);
                let folder = config.storage_directory().clone();
                tokio::Runner::new(config).start(|context| async move {
                    let shared = world.clone();
                    Context::new(Runtime::Real(context.child("validator")), host.clone()).spawn(
                        move |context| async move {
                            node::run(context, setup, shared.enter(place).await, shared.gate()).await
                        },
                    );
                    while !stop.load(SeqCst) {
                        context.sleep(Duration::from_millis(50)).await;
                    }
                });
                let _ = std::fs::remove_dir_all(folder);
            }));
        }
        let outcome = futures::executor::block_on(async {
            let outsider = async {
                if let Some(task) = outsider {
                    task.await;
                }
                std::future::pending::<()>().await
            };
            select! {
                outcome = world.measure() => outcome,
                _ = failed => panic!("a validator or the links have ended"),
                _ = outsider => unreachable!("the outsider never ends"),
            }
        });
        stop.store(true, SeqCst);
        validators
            .into_iter()
            .for_each(|validator| validator.join().expect("a validator ends with no panic"));
        end.store(true, SeqCst);
        fabric.clear();
        Outcome { pinned: pinned(&places), ..outcome }
    })
}

#[cfg(test)]
mod tests {
    use super::{deal, pinned, rate};

    #[test]
    fn validators_on_threads_of_one_core_do_not_count_as_apart() {
        let cores = |count: usize| (0..count).map(|core| vec![core, core + 100]).collect::<Vec<_>>();
        // Whole cores, both threads of one core each, and one thread each.
        assert_eq!(deal(&cores(5), 2, 2), Some((vec![vec![0], vec![1, 2], vec![3, 4]], true)));
        assert_eq!(deal(&cores(4), 2, 2), Some((vec![vec![0], vec![1, 101], vec![2, 102]], true)));
        assert_eq!(deal(&cores(2), 2, 1), Some((vec![vec![0], vec![1], vec![101]], false)));
        // With three threads each, the second core serves both.
        assert_eq!(deal(&cores(4), 2, 3), Some((vec![vec![0], vec![1, 101, 2], vec![102, 3, 103]], false)));
        // The thread that is left over belongs to no validator.
        assert_eq!(deal(&cores(3), 1, 3), Some((vec![vec![0], vec![1, 101, 2]], true)));
        // One shared core among three validators is enough.
        assert_eq!(deal(&cores(3), 3, 1), Some((vec![vec![0], vec![1], vec![101], vec![2]], false)));
        assert_eq!(deal(&cores(2), 3, 1), None);
        assert_eq!([4, 3, 2].map(|count| pinned(&deal(&cores(count), 3, 1))), [true, false, false]);
    }

    #[test]
    fn a_stall_at_either_end_counts_in_the_rate() {
        let second = 1_000_000_000;
        let even: Vec<u64> = (0..10).map(|i| i * second + second / 2).collect();
        assert_eq!(rate(&even, 0..10 * second, true), 1.0);
        assert_eq!(rate(&even[..9], 0..10 * second, true), 1.0);
        assert_eq!(rate(&even[..9], 0..10 * second, false), 0.9);
        assert_eq!(rate(&even[..5], 0..10 * second, true), 0.5);
        assert_eq!(rate(&even[5..], 0..10 * second, true), 0.5);
        assert_eq!(rate(&[second, second + 1, second + 2], 0..10 * second, true), 0.3);
        assert_eq!(rate(&[], 0..10 * second, true), 0.0);
    }
}
