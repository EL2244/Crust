//! Protocols in which the fuzzer chooses what the corrupt parties send and compute.
//!
//! The parties draw fresh randomness in every run, so the fuzzer cannot learn a key or a challenge.

use crate::Input;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Mutex, Once};
use tf_core::{BitMatrix, Gf128, Prg};
use tf_mpc::{Abb, Product, Shared};
use tf_net::adversary::{Attack, Fault, Probe, Run, simulate};
use tf_net::{Error, Link, Net, Result, cheat};

/// libFuzzer keeps an input that sets a new one of these, here a deviation at a new place.
#[used]
#[unsafe(link_section = "__libfuzzer_extra_counters")]
static PLACES: [AtomicU8; 1 << 16] = [const { AtomicU8::new(0) }; 1 << 16];

/// The messages and values that a party has seen, by length.
type Memory = HashMap<usize, Vec<Vec<u8>>>;
/// A step, whether values at points are meant instead of messages, and their length.
type Place = (usize, bool, usize);
/// The messages that a party has sent and the points that it has passed.
type Counts = BTreeMap<Place, usize>;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Add,
    Edit,
    /// Takes a string of the same length from this run.
    Recall,
    /// Adds such a string.
    AddRecalled,
    /// Takes one from an earlier, honest run.
    RecallEarlier,
    Omit,
    Repeat,
    Leave,
}

/// A change to `span` messages in a row, or to one value at a `cheat::point`, counted within a place.
struct Deviation {
    party: usize,
    place: Place,
    first: usize,
    span: usize,
    kind: Kind,
    edit: [u8; 25],
}

/// Who is corrupt, and up to four deviations.
pub struct Plot {
    pub corrupt: Vec<usize>,
    setting: usize,
    deviations: Vec<Deviation>,
    earlier: Option<Arc<Plot>>,
    /// The steps in which a deviation changed something.
    changed: Mutex<Vec<usize>>,
    /// What each party saw and did, if this is a [rehearsal](Self::rehearsal).
    seen: Option<Mutex<HashMap<usize, (Memory, Counts)>>>,
}

impl Plot {
    /// Reads 32 bytes for each deviation, which names a place in the rehearsal `earlier`. `setting` numbers
    /// the parameters of the protocol.
    pub fn read(input: &mut Input, setting: usize, corrupt: Vec<usize>, earlier: &Arc<Self>) -> Arc<Self> {
        use Kind::*;
        let (count, seen) =
            ([0, 1, 1, 1, 1, 2, 2, 3, 4][input.below(9)], earlier.seen.as_ref().unwrap().lock().unwrap());
        let deviation = |_| {
            let input = &mut Input(&input.array::<32>());
            let [party, kind, span] = input.array().map(usize::from);
            let [place, first] = [(); 2].map(|()| input.below(1 << 16));
            let (party, span) = (corrupt[party % corrupt.len()], [1, 1, 2, 3, 4, 6][span % 6]);
            let counts = &seen[&party].1;
            // A step and a kind of place first, so that steps with few messages are not neglected.
            let groups = BTreeSet::from_iter(counts.keys().map(|&(step, at_point, _)| (step, at_point)));
            let &(step, at_point) = groups.iter().nth(place % 256 % groups.len()).unwrap();
            let group = counts.range((step, at_point, 0)..=(step, at_point, usize::MAX));
            let (&place, count) = group.clone().nth(place / 256 % group.count()).unwrap();
            let kinds = [Add, Add, Edit, Recall, AddRecalled, RecallEarlier, Edit, Add, Omit, Repeat, Leave];
            let kind = kinds[kind % if place.1 { 6 } else { kinds.len() }];
            Deviation { party, place, first: first % count, span, kind, edit: input.array() }
        };
        let (deviations, earlier) = ((0..count).map(deviation).collect(), Some(earlier.clone()));
        Arc::new(Self { corrupt, setting, deviations, earlier, changed: Mutex::default(), seen: None })
    }

    /// An honest run that records what each party sees.
    pub fn rehearsal() -> Arc<Self> {
        let (corrupt, deviations, changed) = Default::default();
        Arc::new(Self {
            corrupt,
            setting: 0,
            deviations,
            earlier: None,
            changed,
            seen: Some(Mutex::default()),
        })
    }

    /// The steps in which a deviation has changed something so far.
    pub fn changed(&self) -> Vec<usize> {
        self.changed.lock().unwrap().clone()
    }

    /// Runs `party` once per party, from step `first` on. Corrupt parties ignore their failed checks.
    pub fn run<T: Send>(
        self: &Arc<Self>,
        parties: usize,
        first: usize,
        party: impl Fn(Net, &Steps) -> T + Sync,
    ) -> Run<T> {
        static HOOK: Once = Once::new();
        HOOK.call_once(|| {
            let abort = std::panic::take_hook();
            // Two aborts at once can end the process before libFuzzer has saved the input.
            let first = Mutex::new(());
            let abort = move |panic: &std::panic::PanicHookInfo| drop((first.lock(), abort(panic)));
            std::panic::set_hook(Box::new(move |panic| {
                if CORRUPT.get() {
                } else {
                    abort(panic)
                }
            }));
        });
        simulate(parties, &Attack { corrupt: self.corrupt.clone(), fault: Fault::None }, |net, probe| {
            let (me, corrupt) = (net.me(), self.corrupt.contains(&net.me()));
            if !corrupt && self.seen.is_none() {
                probe.step(first);
                return party(net, &Steps { probe: probe.clone(), cheater: None });
            }
            CORRUPT.set(corrupt);
            let cheater =
                Cheater { plot: self.clone(), me, step: 0, counts: Counts::new(), seen: Memory::new() };
            let (cheater, net) = (Arc::new(Mutex::new(cheater)), Arc::new(Mutex::new(Some(net))));
            cheat::follow(Insider(cheater.clone()));
            let link = |peer| Box::new(Wire { cheater: cheater.clone(), net: net.clone(), peer }) as _;
            let links = (0..parties).map(|peer| (peer != me).then(|| link(peer))).collect();
            drop(net);
            let steps = Steps { probe: probe.clone(), cheater: Some(cheater.clone()) };
            steps.enter(first);
            let output = party(tf_net::memory::named(links), &steps);
            if let Some(seen) = &self.seen {
                let (own, mut seen) = (&mut *cheater.lock().unwrap(), seen.lock().unwrap());
                let (memory, counts) = seen.entry(me).or_default();
                own.seen
                    .drain()
                    .for_each(|(length, strings)| memory.entry(length).or_default().extend(strings));
                counts.append(&mut own.counts);
            }
            output
        })
    }
}

thread_local! {
    /// A party that ignores its checks may panic.
    static CORRUPT: Cell<bool> = const { Cell::new(false) };
}

struct Cheater {
    plot: Arc<Plot>,
    me: usize,
    step: usize,
    counts: Counts,
    seen: Memory,
}

impl Cheater {
    /// What takes the place of `valid`, or `None` if the party leaves.
    fn deviate(&mut self, at_point: bool, valid: &[u8]) -> Option<Vec<Vec<u8>>> {
        let place = (self.step, at_point, valid.len());
        let count = self.counts.entry(place).or_default();
        let (index, plot) = (*count, self.plot.clone());
        *count += 1;
        let (mut bytes, mut copies, mut leaves) = (valid.to_vec(), 1, false);
        let here = |deviation: &&Deviation| {
            let end = deviation.first + if at_point { 1 } else { deviation.span };
            (deviation.party, deviation.place) == (self.me, place) && (deviation.first..end).contains(&index)
        };
        for deviation in plot.deviations.iter().filter(here) {
            let (input, length) = (&mut Input(&deviation.edit), bytes.len());
            let recall = |input: &mut Input, memory: &Memory| {
                memory.get(&length).map_or(bytes.clone(), |known| known[input.below(known.len())].clone())
            };
            let add = |bytes: &mut [u8], term: &[u8]| bytes.iter_mut().zip(term).for_each(|(x, y)| *x ^= y);
            match deviation.kind {
                Kind::Add => {
                    let (from_end, at) = (input.flag(), input.length(length.clamp(1, 1 << 24)));
                    let (form, bit) = (input.below(3), 1 << input.below(8));
                    let terms = [vec![bit], vec![input.byte() | bit], input.0.to_vec()];
                    add(
                        &mut bytes[if from_end { length.saturating_sub(1 + at) } else { at }..],
                        &terms[form],
                    );
                }
                Kind::Edit => bytes = input.edit(&bytes),
                Kind::Recall => bytes = recall(input, &self.seen),
                Kind::RecallEarlier => {
                    let earlier = plot.earlier.as_ref().and_then(|earlier| earlier.seen.as_ref()).unwrap();
                    bytes = recall(input, &earlier.lock().unwrap()[&self.me].0);
                }
                Kind::AddRecalled => {
                    let term = recall(input, &self.seen);
                    add(&mut bytes, &term);
                }
                Kind::Omit => copies = 0,
                Kind::Repeat => copies += 1,
                Kind::Leave => leaves = true,
            }
            if at_point {
                bytes.resize(valid.len(), 0);
            }
            if (&bytes[..], copies, leaves) != (valid, 1, false) {
                let place = (plot.setting, self.me, place, index, deviation.kind);
                let place = BuildHasherDefault::<DefaultHasher>::default().hash_one(place);
                PLACES[place as usize % PLACES.len()].store(1, Ordering::Relaxed);
            }
        }
        if (&bytes[..], copies, leaves) != (valid, 1, false) {
            plot.changed.lock().unwrap().push(self.step);
        }
        self.remember(valid);
        (!leaves).then(|| vec![bytes; copies])
    }

    /// Keeps the last eight strings of each length up to 64 KiB, if they can be needed.
    fn remember(&mut self, string: &[u8]) {
        let recalls = |deviation: &Deviation| matches!(deviation.kind, Kind::Recall | Kind::AddRecalled);
        if string.len() <= 1 << 16 && (self.plot.seen.is_some() || self.plot.deviations.iter().any(recalls)) {
            let strings = self.seen.entry(string.len()).or_default();
            strings.push(string.to_vec());
            strings.drain(..strings.len().saturating_sub(8));
        }
    }
}

struct Insider(Arc<Mutex<Cheater>>);

impl cheat::Script for Insider {
    fn point(&mut self, _: &'static str, value: &mut [u8]) {
        let changed = self.0.lock().unwrap().deviate(true, value).unwrap();
        value.copy_from_slice(&changed[0]);
    }

    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed || CORRUPT.get()
    }
}

struct Wire {
    cheater: Arc<Mutex<Cheater>>,
    /// Empty once the party has left.
    net: Arc<Mutex<Option<Net>>>,
    peer: usize,
}

const LEFT: Error = Error::Refused("this party has left");

impl Link for Wire {
    fn send(&mut self, _: u32, message: &[u8]) -> Result<()> {
        let (messages, net) =
            (self.cheater.lock().unwrap().deviate(false, message), &mut *self.net.lock().unwrap());
        match (messages, net.as_mut()) {
            (Some(messages), Some(net)) => {
                messages.iter().try_for_each(|message| net.send(self.peer, message))
            }
            _ => Err((net.take(), LEFT).1),
        }
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.net.lock().unwrap().as_mut().ok_or(LEFT)?.recv_into(self.peer, message)?;
        self.cheater.lock().unwrap().remember(message);
        Ok(0)
    }
}

/// Tells the simulator and the plot how far a party has come.
#[derive(Clone)]
pub struct Steps {
    probe: Probe,
    cheater: Option<Arc<Mutex<Cheater>>>,
}

impl Steps {
    pub fn enter(&self, step: usize) {
        self.probe.step(step);
        self.cheater.iter().for_each(|cheater| cheater.lock().unwrap().step = step);
    }
}

/// One entry per opening, which is empty for a private one.
pub type Openings = Vec<Vec<BitMatrix>>;

/// A box that records what it opens. The step is `first` plus twice the number of openings so far, plus
/// one while it multiplies. Openings that [reject](rejects) do not count, so that the later steps have the
/// same numbers in every run.
struct Watched {
    inner: Box<dyn Abb>,
    steps: Steps,
    first: usize,
    opened: Openings,
}

/// Whether this is the opening of a single set bit, which rejects a candidate for the key.
fn rejects(values: &[BitMatrix]) -> bool {
    *values == [BitMatrix::from_fn(1, 1, |_, _| true)]
}

impl Watched {
    fn enter(&self, multiplying: usize) {
        let counted = self.opened.iter().filter(|values| !rejects(values)).count();
        self.steps.enter(self.first + 2 * counted + multiplying);
    }

    fn multiplying<T>(&mut self, call: impl FnOnce(&mut dyn Abb) -> T) -> T {
        self.enter(1);
        let output = call(&mut *self.inner);
        self.enter(0);
        output
    }

    fn record(&mut self, values: Vec<BitMatrix>) {
        self.opened.push(values);
        self.enter(0);
    }
}

impl Abb for Watched {
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }
    fn corruptions(&self) -> usize {
        self.inner.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.inner.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.inner.random(rows, lanes)
    }
    fn input(&mut self, inputs: &[tf_mpc::Input]) -> Result<Vec<Shared>> {
        self.inner.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.multiplying(|abb| abb.mul(products))
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.multiplying(|abb| abb.mul_masked(product, mask))
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.gf256_inverse(bytes))
    }
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.chi(rows))
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.multiplying(|abb| abb.gf128_mul(x, y))
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.inner.open(values).inspect(|values| self.record(values.clone()))
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.inner.open_to(receiver, value).inspect(|_| self.record(Vec::new()))
    }
}

impl Plot {
    /// Runs `protocol` in a box, from the even step `first` on. Returns the outputs of the honest parties
    /// and the longest list of openings. Honest parties must not open different values and must all finish if
    /// nothing was changed. If only products were changed and one aborts, nothing is opened after the last change.
    pub fn run_in_box<T: Send>(
        self: &Arc<Self>,
        parties: usize,
        first: usize,
        start: impl Fn(Net) -> Result<Box<dyn Abb>> + Sync,
        protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync,
    ) -> (Vec<(usize, Option<T>)>, Openings) {
        let run = self.run(parties, first, |net, steps| {
            let Ok(inner) = start(net) else { return (None, Vec::new()) };
            let mut abb = Watched { inner, steps: steps.clone(), first, opened: Vec::new() };
            (protocol(&mut abb).ok(), abb.opened)
        });
        let furthest = run.honest.iter().map(|(_, (_, opened))| opened).max_by_key(|opened| opened.len());
        let (mut furthest, changed) = (furthest.unwrap().clone(), self.changed());
        assert!(run.honest.iter().all(|(_, (_, opened))| furthest.starts_with(opened)), "openings differ");
        furthest.retain(|values| !rejects(values));
        if run.honest.iter().any(|(_, (output, _))| output.is_none()) {
            let last = *changed.iter().max().expect("a run failed in which nothing was changed");
            let products = changed.iter().all(|step| step % 2 == 1);
            assert!(!products || furthest.len() <= (last - first) / 2, "opened after a wrong product");
        }
        (run.honest.into_iter().map(|(party, (output, _))| (party, output)).collect(), furthest)
    }
}

/// Half of the time, replaces an input by random bytes and returns their number. Runs are slow, and edits of
/// earlier inputs alone would reach the places of a protocol unevenly.
pub fn redraw(data: &mut [u8], seed: u32) -> Option<usize> {
    let length = data.len().min(200);
    seed.is_multiple_of(2).then(|| (Prg::from_os().fill(&mut data[..length]), length).1)
}

/// At least one party and at most `most`.
pub fn coalition(input: &mut Input, parties: usize, most: usize) -> Vec<usize> {
    let (first, chosen) = (input.below(parties), input.byte() | 1);
    (0..parties).filter(|i| chosen >> i & 1 == 1).map(|i| (first + i) % parties).take(most).collect()
}

/// In presigning the second opening tests the shares of the key, and nothing may follow unless it is zero.
pub fn assert_key_was_checked(opened: &Openings) {
    assert!(opened.len() < 3 || opened[1][0].to_elements() == [Gf128::ZERO], "opened with a wrong key");
}

/// The `N` secrets that the encoded key shares of these parties hold, if they are enough. The files end in
/// the secrets, a key for each party and a checksum. The first `holders` parties hold Shamir shares, which
/// must lie on polynomials of degree below `threshold`. Any two parties must have the same key for each other.
pub fn recover<const N: usize>(
    files: &[(usize, &[u8])],
    parties: usize,
    holders: usize,
    threshold: usize,
) -> Option<[Gf128; N]> {
    let pair_key = |file: &[u8], other: usize| file[file.len() - 32 * (1 + parties - other)..][..32].to_vec();
    for (&(i, ours), &(j, theirs)) in files.iter().flat_map(|a| files.iter().map(move |b| (a, b))) {
        assert!(pair_key(ours, j) == pair_key(theirs, i), "pair keys differ");
    }
    let share = |&(party, file): &(usize, &[u8])| {
        let secrets = file[file.len() - 32 * (1 + parties) - 16 * N..].as_chunks().0;
        (Gf128::new(party as u128 + 1), std::array::from_fn::<_, N, _>(|i| Gf128::from_bytes(secrets[i])))
    };
    let shares: Vec<_> = files.iter().filter(|(party, _)| *party < holders).map(share).collect();
    let (basis, others) = shares.split_at_checked(threshold)?;
    let value = |at: Gf128| {
        basis.iter().fold([Gf128::ZERO; N], |sum, &(point, values)| {
            let factors = basis.iter().filter(|other| other.0 != point);
            let weight = factors
                .fold(Gf128::new(1), |weight, other| weight * (at ^ other.0) * (point ^ other.0).inverse());
            std::array::from_fn(|i| sum[i] ^ (weight * values[i]))
        })
    };
    assert!(others.iter().all(|&(point, values)| value(point) == values), "shares of too high a degree");
    Some(value(Gf128::ZERO))
}
