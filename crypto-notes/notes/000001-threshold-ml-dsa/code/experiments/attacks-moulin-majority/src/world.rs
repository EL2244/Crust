//! The machines, their processes, and the judge.
//!
//! A machine holds one place in one committee: an ML-KEM seed, a hedge, a disk for one share, approvals and a source of
//! random bytes. Its host makes some of the tests that the specification leaves to the caller. It spends an approval on
//! each key generation or resharing, joins none toward a disk that holds a share, writes a share once, signs approved
//! messages alone, and drops a run or a batch after a failed test. An approval of a run is a count. It names no role,
//! sharing or order number, and a new party takes the old key from its job with no key file and no comparison. An
//! approval of a message names no key.
use crate::algebra::{centred, minus, plus, through};
use crate::{NEVER, each, framed};
use harness::stock;
use mldsa::ring::from_signed;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{LEN_L, Matrix};
use moulin_core::hash::prf;
use moulin_core::pick::Pick;
use moulin_core::secret::Secret;
use moulin_majority::channel::{Channel, empty};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::{place_of, placed};
use moulin_majority::sealed::{HASH, KeyGen, Prepare, Reshare, Source};
use moulin_majority::sign::{Attempt, Batch, Signing, accept, statistic};
use moulin_majority::{Abort, Step, ext, host, key_file, keygen, prepare, require, reshare};
use std::ops::Range;
use std::sync::{Arc, Mutex};

/// One start of a run. A life numbers a stream of source bytes, so a life that returns is a source that repeats.
/// The period is the clock's, which only the sealed layer reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Draw {
    /// The number of the source's stream, and from bit 32 on the count of reads before this start.
    pub life: u64,
    /// The period.
    pub period: u64,
}

/// A draw in period 0.
pub const fn life(life: u64) -> Draw {
    Draw { life, period: 0 }
}

/// A later start in the same life, after so many reads of the source.
pub const fn later(life: u64, reads: u64) -> Draw {
    Draw { life: life + (reads << 32), period: 0 }
}

/// What a machine is asked to join.
#[derive(Clone)]
pub enum Job {
    /// Key generation on this committee.
    KeyGen(Committee),
    /// A batch on the stored share.
    Batch,
    /// Resharing, as an old party, toward this committee.
    Give(Committee),
    /// Resharing, as a new party of this committee, from the sharing that the approval names.
    Take(Shared, Committee),
}

struct Machine {
    kem: [u8; 64],
    hedge: [u8; 64],
    store: Mutex<Store>,
}

#[derive(Default)]
struct Store {
    share: Option<Share>,
    runs: usize,
    messages: Vec<Vec<u8>>,
    corrupt: bool,
    marked: bool,
    keys_gone: bool,
}

/// What the adversary reads at a corrupt machine.
pub struct Inside {
    /// The ML-KEM seed.
    pub kem: [u8; 64],
    /// The hedge.
    pub hedge: [u8; 64],
    /// The share on disk.
    pub share: Option<Share>,
}

/// All machines.
pub struct World {
    name: String,
    machines: Vec<Arc<Machine>>,
    /// Whether hosts run the sealed layer.
    pub sealed: bool,
    /// Whether hosts pass source bytes through their hedge in runs without the layer.
    pub hedged: bool,
}

fn again(share: &Share) -> Share {
    let (mod_p, mod_q) = (Secret::new(share.mod_p.to_vec()), Secret::new(share.mod_q.to_vec()));
    let pair_keys = Secret::new(share.pair_keys.to_vec());
    Share { public: share.public.clone(), index: share.index, mod_p, mod_q, pair_keys }
}

impl World {
    /// So many machines with empty disks. The name fixes all seeds.
    pub fn new(name: &str, machines: usize, sealed: bool) -> Self {
        let lasting = |purpose: &str, i| resets::source(&format!("{name}/{purpose}"), i, 0);
        let machine =
            |i| Machine { kem: lasting("kem", i), hedge: lasting("hedge", i), store: Mutex::default() };
        let machines = (0..machines).map(machine).map(Arc::new).collect();
        Self { name: name.into(), machines, sealed, hedged: true }
    }

    /// The event of one ML-KEM key for two places: a machine takes the seed of another.
    pub fn same_kem(&mut self, from: usize, to: usize) {
        let kem = self.machines[from].kem;
        Arc::get_mut(&mut self.machines[to]).unwrap().kem = kem;
    }

    /// The event of a host with no secret hedge: it holds zeros.
    pub fn zero_hedge(&mut self, machine: usize) {
        Arc::get_mut(&mut self.machines[machine]).unwrap().hedge = [0; 64];
    }

    /// The committee of these machines. The first has index 1, and its number stands for the order of the committee.
    pub fn committee(&self, t: usize, machines: Range<usize>) -> Committee {
        let mut context = [0; 96];
        context[0] = machines.start as u8;
        let keys = Vec::from_iter(machines.map(|i| ext::kem_key(&self.machines[i].kem)));
        Committee::new(t as u8, &keys, &context).unwrap()
    }

    fn store(&self, machine: usize) -> std::sync::MutexGuard<'_, Store> {
        self.machines[machine].store.lock().unwrap()
    }

    /// The operator of a machine approves one key generation or resharing.
    pub fn approve_run(&self, machine: usize) {
        self.store(machine).runs += 1;
    }

    /// The applications of these machines approve a message M'.
    pub fn approve(&self, machines: &[usize], message: &[u8]) {
        assert!(message != framed(NEVER));
        machines.iter().for_each(|&i| self.store(i).messages.push(message.to_vec()));
    }

    /// Read number k of a machine's source in a life.
    fn bytes(&self, machine: usize, draw: Draw, k: u64) -> [u8; 64] {
        let (life, reads) = (draw.life as u32, draw.life >> 32);
        resets::source(&format!("{}/source/{life}", self.name), machine, reads + k)
    }

    /// The event of a known source: the adversary reads source bytes of an honest machine.
    pub fn known_source(&self, machine: usize, draw: Draw, k: u64) -> [u8; 64] {
        self.bytes(machine, draw, k)
    }

    /// The seeds of a run without the layer, in the order in which the host reads its source.
    fn seeds(&self, machine: usize, draw: Draw) -> [[u8; 64]; 3] {
        let hedged = |x: [u8; 64]| prf(&self.machines[machine].hedge, "hedge", &[&x]).bytes();
        [0, 1, 2].map(|k| self.bytes(machine, draw, k)).map(|x| if self.hedged { hedged(x) } else { x })
    }

    /// Admit, and the message of round 1.
    pub fn start(
        &self,
        machine: usize,
        job: &Job,
        task: &[u8],
        draw: Draw,
    ) -> Result<(Process, Vec<u8>), Abort> {
        let (store, keys) = (self.store(machine), !matches!(job, Job::Batch));
        let holds = matches!(job, Job::Batch | Job::Give(_));
        require(store.share.is_some() == holds && (!keys || store.runs > 0), Abort::Task)?;
        drop(store);
        let start = self.admitted(machine, job, task, draw);
        let started = Process::new(Arc::new(start))?;
        self.store(machine).runs -= usize::from(keys);
        Ok(started)
    }

    fn admitted(&self, machine: usize, job: &Job, task: &[u8], draw: Draw) -> Start {
        let holds = matches!(job, Job::Batch | Job::Give(_));
        Start {
            machine: self.machines[machine].clone(),
            job: job.clone(),
            task: task.to_vec(),
            share: self.store(machine).share.as_ref().filter(|_| holds).map(again),
            seeds: self.seeds(machine, draw),
            sealed: self.sealed.then(|| (self.bytes(machine, draw, 0), draw.period)),
        }
    }

    /// The channel of a corrupt machine in a run, from the inner reply to round 1, with pair keys and run keys.
    pub fn channel_inside(
        &self,
        machine: usize,
        job: &Job,
        task: &Task,
        draw: Draw,
        reply: &[u8],
    ) -> Channel {
        self.admitted(machine, job, &[], draw).channel(task, reply)
    }

    /// For the hosts of the forms above this crate, and for no play: a call on the share of a machine, with the seeds
    /// and the source of a draw.
    pub fn lend<T>(
        &self,
        machine: usize,
        draw: Draw,
        call: impl FnOnce(&Share, [[u8; 64]; 3], Source) -> T,
    ) -> T {
        let source = Source::new(&self.bytes(machine, draw, 0), &self.machines[machine].hedge, draw.period);
        let share = again(self.store(machine).share.as_ref().unwrap());
        call(&share, self.seeds(machine, draw), source)
    }

    /// Whether the application of a machine approves a message M'. A corrupt one approves all.
    pub fn approves(&self, machine: usize, message: &[u8]) -> bool {
        let store = self.store(machine);
        store.corrupt || store.messages.iter().any(|m| m == message)
    }

    /// The adversary corrupts a machine, now or later, or reads it.
    pub fn corrupt(&self, machine: usize) {
        self.store(machine).corrupt = true;
    }

    /// The count of machines in this range that were corrupted or read.
    pub fn fallen(&self, machines: Range<usize>) -> usize {
        machines.filter(|&i| self.store(i).corrupt).count()
    }

    /// The lasting state of a corrupt machine.
    pub fn inside(&self, machine: usize) -> Inside {
        let (store, at) = (self.store(machine), &self.machines[machine]);
        assert!(store.corrupt, "an honest machine");
        let [kem, hedge] = if store.keys_gone { [[0; 64]; 2] } else { [at.kem, at.hedge] };
        Inside { kem, hedge, share: store.share.as_ref().map(again) }
    }

    /// The seeds that a corrupt machine gives to a run without the layer.
    pub fn seeds_inside(&self, machine: usize, draw: Draw) -> [[u8; 64]; 3] {
        assert!(self.store(machine).corrupt, "an honest machine");
        self.seeds(machine, draw)
    }

    /// The event of a write to a disk, or with None of its loss or erasure. It shows nothing.
    pub fn write_disk(&self, machine: usize, share: Option<Share>) {
        self.store(machine).share = share;
    }

    /// The event of the erasure of ML-KEM seed and hedge. A later call of inside finds zeros.
    pub fn erase_keys(&self, machine: usize) {
        self.store(machine).keys_gone = true;
    }

    /// The event of a record that changes and still passes its hash: a value that was wrong when it was written, or a
    /// host that rebuilds or clears parts of its record. The call can keep nothing.
    pub fn change_disk(&self, machine: usize, change: fn(&mut Share)) {
        change(self.store(machine).share.as_mut().unwrap());
    }

    /// The event of a mark that another writes to a disk.
    pub fn plant_mark(&self, machine: usize) {
        self.store(machine).marked = true;
    }

    /// A host takes a key file, and erases its share if the file is valid for its key and names a higher order.
    pub fn take_key_file(&self, machine: usize, file: &[u8]) -> bool {
        let mut store = self.store(machine);
        let retires = |on: &Shared| host::retires(file, on.key.bytes(), host::order(&on.committee));
        store.share.take_if(|share| retires(&share.public)).is_some()
    }

    /// A backup of a disk, which only restore reads.
    pub fn backup(&self, machine: usize) -> Backup {
        Backup(self.store(machine).share.as_ref().map(again))
    }

    /// The event of a restored disk.
    pub fn restore(&self, machine: usize, backup: &Backup) {
        self.store(machine).share = backup.0.as_ref().map(again);
    }

    /// The public part of the share on a disk, which the machine would report.
    pub fn holds(&self, machine: usize) -> Option<Shared> {
        self.store(machine).share.as_ref().map(|share| share.public.clone())
    }

    /// The judge: how many of these values are the first values of the machine's share mod P.
    pub fn right_mod_p(&self, machine: usize, guess: &[Fp]) -> usize {
        self.store(machine).share.as_ref().unwrap().mod_p.iter().zip(guess).filter(|(a, b)| a == b).count()
    }

    /// The same mod q.
    pub fn right_mod_q(&self, machine: usize, guess: &[Fq]) -> usize {
        self.store(machine).share.as_ref().unwrap().mod_q.iter().zip(guess).filter(|(a, b)| a == b).count()
    }

    /// The judge: whether this is the pair key that the machine stores for an index.
    pub fn right_pair_key(&self, machine: usize, index: u8, guess: &[u8]) -> bool {
        self.store(machine).share.as_ref().unwrap().pair_keys[64 * (index as usize - 1)..][..64] == *guess
    }

    /// The judge: how many of these numbers are the first values of the vector that the disks of these machines share
    /// mod P, which is the key s and then its autocorrelation.
    pub fn right_secret(&self, machines: &[usize], guess: &[i64]) -> usize {
        let shares = Vec::from_iter(machines.iter().map(|&i| again(self.store(i).share.as_ref().unwrap())));
        let points = Vec::from_iter(shares.iter().map(|share| share.index));
        let secret = through(&points, &Vec::from_iter(shares.iter().map(|share| &share.mod_p[..])), 0);
        secret.iter().zip(guess).filter(|(a, b)| a.centred() == **b).count()
    }

    /// The event of a second opening of the key that these disks share, under another matrix: A' s1 + s2.
    pub fn opened_again(&self, machines: &[usize], matrix: &Matrix) -> Vec<Fq> {
        let shares = Vec::from_iter(machines.iter().map(|&i| again(self.store(i).share.as_ref().unwrap())));
        let points = Vec::from_iter(shares.iter().map(|share| share.index));
        let s1 = through(&points, &Vec::from_iter(shares.iter().map(|share| &share.mod_q[..])), 0);
        let key = &shares[0].public.key;
        plus(&matrix.times(&s1), &minus(key.t(), &key.matrix().times(&s1)))
    }

    /// The judge on points of s1: whether they and the shares of these corrupt machines give a forgery.
    pub fn forges_from(&self, on: &Shared, read: &[(u8, Vec<Fp>)], corrupt: &[usize]) -> bool {
        let own = corrupt.iter().map(|&c| self.inside(c).share.unwrap()).map(|s| (s.index, s.mod_p.to_vec()));
        let (points, rows): (Vec<u8>, Vec<Vec<Fp>>) =
            own.chain(read.iter().cloned()).map(|(i, x)| (i, x[..LEN_L].to_vec())).unzip();
        !rows.is_empty() && forges(on.key.bytes(), &through(&points, &rows, 0))
    }
}

/// The judge: whether s1 signs the message that nobody approves, for all stock verifiers. It reads no secret.
pub fn forges<F: Scalar>(pk: &[u8], s1: &[F]) -> bool {
    let short = s1[..LEN_L].iter().all(|&x| centred(x).abs() <= 4);
    let poly = |k: usize| std::array::from_fn(|i| from_signed(centred(s1[256 * k + i]) as i32));
    let forgery = if short { resets::algebra::forge(pk, &std::array::from_fn(poly)) } else { None };
    forgery.is_some_and(|f| stock::verifies(pk, b"", NEVER, &f.sig))
}

/// The judge on a batch. It holds the memory of all signers as the batch became ready, and answers yes, no or a count.
pub struct Truth(Vec<Batch>);

impl Truth {
    /// The judge on the batch of these processes.
    pub fn of(signers: &[Process]) -> Self {
        let ready = |p: &Process| {
            let replies = p.inputs.iter().take_while(|input| matches!(input, Input::Reply(_))).count();
            let State::Ready(batch, _) = p.copy_at(replies).state else { panic!("no ready batch") };
            batch
        };
        Self(each(signers, ready))
    }

    fn at_zero(&self, number: u8, point: impl Fn(&Batch, &Attempt) -> Fp) -> Fp {
        let one = |batch: &Batch| [point(batch, batch.attempts[number as usize].as_ref().unwrap())];
        through(&self.0[0].ch.group.old, &Vec::from_iter(self.0.iter().map(one)), 0)[0]
    }

    /// Whether this is the value v of an attempt on a challenge.
    pub fn is_v(&self, number: u8, pick: &Pick, guess: Fp) -> bool {
        self.at_zero(number, |batch, attempt| statistic(batch, pick, attempt)) == guess
    }

    /// Whether the test accepts an attempt on a challenge.
    pub fn accepts(&self, number: u8, pick: &Pick) -> bool {
        let v = self.at_zero(number, |batch, attempt| statistic(batch, pick, attempt));
        self.at_zero(number, |batch, attempt| accept(&batch.params, v, attempt)) == Fp::ONE
    }

    /// How many of these values are the points of the secret part of a nonce at a place.
    pub fn right_mask(&self, place: usize, number: u8, guess: &[Fq]) -> usize {
        let mask = &self.0[place].attempts[number as usize].as_ref().unwrap().mask;
        mask.iter().zip(guess).filter(|(a, b)| a == b).count()
    }
}

/// A copy of a disk.
pub struct Backup(Option<Share>);

struct Start {
    machine: Arc<Machine>,
    job: Job,
    task: Vec<u8>,
    share: Option<Share>,
    seeds: [[u8; 64]; 3],
    sealed: Option<([u8; 64], u64)>,
}

impl Start {
    fn channel(&self, task: &Task, reply: &[u8]) -> Channel {
        let (s, group) = (self, &task.group);
        assert!(s.machine.store.lock().unwrap().corrupt, "an honest machine");
        let keys = s.share.as_ref().map_or(empty(), |share| placed(share, group));
        let (old, new, joins) = match (&s.job, &s.share) {
            (Job::KeyGen(to), _) => (to, to, false),
            (Job::Take(from, to), _) => (&from.committee, to, true),
            (Job::Give(to), Some(share)) => (&share.public.committee, to, false),
            (_, share) => {
                let mut ch =
                    Channel::new(group.clone(), place_of(group, share.as_ref().unwrap().index), keys);
                ch.session = task.session(&reply[4..4 + 64 * group.size()]);
                ch.derive_session_keys();
                return ch;
            }
        };
        let kem = &s.machine.kem;
        let (mut ch, greeting, first) = match s.sealed {
            None => Greeting::start(task, old, new, joins, kem, keys, [&s.seeds[0], &s.seeds[1]]),
            Some((bytes, period)) => {
                let drawn =
                    Source::new(&bytes, &s.machine.hedge, period).draw(group.kind, joins, &ext::kem_key(kem));
                Greeting::sealed(task, old, new, joins, kem, keys, &drawn)
            }
        }
        .unwrap();
        ch.send(first);
        let landed = ch.open(task, reply).unwrap();
        greeting.finish(&mut ch, task, &landed).unwrap();
        ch
    }
}

#[derive(Clone)]
enum Input {
    Reply(Vec<u8>),
    Sign(Vec<u8>, Vec<u8>),
    File(Vec<u8>, Vec<u8>),
    Phase(usize, Vec<u8>, Fault),
    Memory(fn(&mut Batch)),
}

enum State {
    KeyGen(KeyGen),
    Reshare(Reshare),
    Batch(Prepare),
    Ready(Batch, Vec<Signing>),
    Ended,
}

/// A fault in the step that forms a message of an online phase. It reads the batch, changes the message and can keep
/// nothing.
pub type Fault = fn(&Batch, &mut Vec<u8>);

/// One process of a machine. The crates draw nothing but their seeds, so a run on the same seeds and inputs is a copy of
/// its memory.
pub struct Process {
    start: Arc<Start>,
    inputs: Vec<Input>,
    state: State,
    stored: bool,
}

impl Process {
    fn new(start: Arc<Start>) -> Result<(Self, Vec<u8>), Abort> {
        let (kem, task, [a, b, c]) = (&start.machine.kem, &start.task[..], start.seeds);
        let source = start.sealed.map(|(bytes, period)| Source::new(&bytes, &start.machine.hedge, period));
        let off = |(party, message)| (State::Reshare(Reshare::unsealed(party)), message);
        let on = |(party, message)| (State::Reshare(party), message);
        let (state, message) = match (&start.job, &source, &start.share) {
            (Job::KeyGen(to), Some(source), _) => {
                KeyGen::start(to, kem, task, source).map(|(p, m)| (State::KeyGen(p), m))?
            }
            (Job::KeyGen(to), None, _) => keygen::KeyGen::start(to, kem, task, &[a, b])
                .map(|(p, m)| (State::KeyGen(KeyGen::unsealed(p, &c)), m))?,
            (Job::Batch, Some(source), Some(share)) => {
                Prepare::start(share, task, source).map(|(p, m)| (State::Batch(p), m))?
            }
            (Job::Batch, None, Some(share)) => prepare::Prepare::start(share, task, &a)
                .map(|(p, m)| (State::Batch(Prepare::unsealed(p)), m))?,
            (Job::Give(to), Some(source), Some(share)) => on(Reshare::give(share, to, kem, task, source)?),
            (Job::Give(to), None, Some(share)) => off(reshare::Reshare::give(share, to, kem, task, &[a, b])?),
            (Job::Take(from, to), Some(source), _) => on(Reshare::take(from, to, kem, task, source)?),
            (Job::Take(from, to), None, _) => off(reshare::Reshare::take(from, to, kem, task, &[a, b])?),
            _ => return Err(Abort::Task),
        };
        Ok((Self { start, inputs: Vec::new(), state, stored: false }, message))
    }

    /// The event of a copy: this process as it was after so many inputs. It needs no approval.
    pub fn copy_at(&self, inputs: usize) -> Self {
        let mut copy = Self::new(self.start.clone()).unwrap().0;
        for input in &self.inputs[..inputs] {
            let _ = copy.take(input.clone(), false);
        }
        copy
    }

    /// A copy of this process as it is.
    pub fn copy(&self) -> Self {
        self.copy_at(self.inputs.len())
    }

    /// Writes a new share before the message leaves, unless the disk holds one. A copy that replays the step finds the
    /// share that its process wrote.
    fn keep(&mut self, share: Share, writes: bool) -> Result<(), Abort> {
        let mut store = self.start.machine.store.lock().unwrap();
        require(!writes || store.share.is_none(), Abort::Task)?;
        if writes {
            store.share = Some(share);
        }
        self.stored = true;
        Ok(())
    }

    /// Writes the mark once all parties have said that they stored their shares.
    fn mark(&self, writes: bool) -> Vec<u8> {
        self.start.machine.store.lock().unwrap().marked |= writes;
        Vec::new()
    }

    fn step(&mut self, input: &Input, writes: bool) -> Result<Vec<u8>, Abort> {
        let stored = self.stored;
        match (std::mem::replace(&mut self.state, State::Ended), input) {
            (State::KeyGen(p), Input::Reply(reply)) if stored => p.confirm(reply).map(|_| self.mark(writes)),
            (State::Reshare(p), Input::Reply(reply)) if stored => p.confirm(reply).map(|_| self.mark(writes)),
            (State::KeyGen(mut p), Input::Reply(reply)) => {
                let step = p.round(reply)?;
                self.state = State::KeyGen(p);
                match step {
                    Step::Send(message) => Ok(message),
                    Step::Done(share, message) => self.keep(share, writes).map(|_| message),
                }
            }
            (State::Reshare(mut p), Input::Reply(reply)) => match p.round(reply)? {
                Step::Done(None, message) => Ok(message),
                step => {
                    self.state = State::Reshare(p);
                    match step {
                        Step::Done(Some(share), message) => self.keep(share, writes).map(|_| message),
                        Step::Send(message) | Step::Done(None, message) => Ok(message),
                    }
                }
            },
            (State::Batch(mut p), Input::Reply(reply)) => match p.round(reply)? {
                Step::Send(message) => {
                    self.state = State::Batch(p);
                    Ok(message)
                }
                Step::Done(batch, message) => {
                    self.state = batch.map_or(State::Ended, |batch| State::Ready(batch, Vec::new()));
                    Ok(message)
                }
            },
            (
                State::Ready(mut batch, mut phases),
                Input::Sign(request, given) | Input::File(request, given),
            ) => {
                let started = match (input, &self.start.share) {
                    (Input::File(..), Some(share)) => key_file::sign(&mut batch, share, given, request),
                    _ => batch.sign(request, given),
                };
                let started = started.map(|(phase, first)| {
                    phases.push(phase);
                    first
                });
                self.state = State::Ready(batch, phases);
                started
            }
            (State::Ready(batch, mut phases), Input::Phase(k, reply, fault)) => {
                let (Step::Send(mut message) | Step::Done((), mut message)) =
                    phases[*k].round(&batch, reply)?;
                fault(&batch, &mut message);
                self.state = State::Ready(batch, phases);
                Ok(message)
            }
            (State::Ready(mut batch, phases), Input::Memory(fault)) => {
                fault(&mut batch);
                self.state = State::Ready(batch, phases);
                Ok(vec![])
            }
            _ => Err(Abort::OutOfTurn),
        }
    }

    fn take(&mut self, input: Input, writes: bool) -> Result<Vec<u8>, Abort> {
        let out = self.step(&input, writes);
        if out.is_err() && !matches!(input, Input::Sign(..) | Input::File(..)) {
            self.state = State::Ended;
        }
        self.inputs.push(input);
        out
    }

    /// Takes a reply of the run and gives the next message. After the echo on a stored share, Ok means that the party
    /// reports the key. A failure drops the run. The network sees a complaint, and any other failure as silence, so a
    /// play may print the kind and acts on these two alone.
    pub fn round(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        self.take(Input::Reply(reply.to_vec()), true)
    }

    /// The answer to End.
    pub fn disclose(self) -> Option<Vec<u8>> {
        if let State::Batch(p) = self.state { p.disclose() } else { None }
    }

    /// The answer to view tags in place of a reply.
    pub fn handed(self, tags: &[u8]) -> Abort {
        if let State::Batch(p) = self.state { p.handed(tags) } else { Abort::OutOfTurn }
    }

    /// Whether its machine is corrupt.
    pub fn is_corrupt(&self) -> bool {
        self.start.machine.store.lock().unwrap().corrupt
    }

    /// Whether the process holds a ready batch.
    pub fn is_ready(&self) -> bool {
        matches!(self.state, State::Ready(..))
    }

    /// Starts an online phase on a request, if the application has approved M'. Phases count from 0 in the order of
    /// their starts. A refused request changes nothing.
    pub fn sign(&mut self, request: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
        let store = self.start.machine.store.lock().unwrap();
        let approved = store.corrupt || store.messages.iter().any(|m| m == message);
        drop(store);
        require(approved, Abort::Task)?;
        self.take(Input::Sign(request.to_vec(), message.to_vec()), true)
    }

    /// Starts the phase that signs the key file of the own share, if the disk holds the mark. The sharing came from old.
    pub fn sign_key_file(&mut self, request: &[u8], old: &[u8]) -> Result<Vec<u8>, Abort> {
        let store = self.start.machine.store.lock().unwrap();
        let marked = store.corrupt || store.marked;
        drop(store);
        require(marked, Abort::Task)?;
        self.take(Input::File(request.to_vec(), old.to_vec()), true)
    }

    /// The event of a host with two places that starts, on this batch, the phase for the key file of the generated share
    /// on another machine. That disk must hold the mark.
    pub fn sign_key_file_of(&mut self, w: &World, machine: usize, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let store = w.store(machine);
        require(store.corrupt || store.marked, Abort::Task)?;
        let State::Ready(batch, phases) = &mut self.state else { return Err(Abort::OutOfTurn) };
        let (phase, first) = key_file::sign(batch, store.share.as_ref().ok_or(Abort::Task)?, &[], request)?;
        phases.push(phase);
        Ok(first)
    }

    /// The count of phases that have started.
    pub fn phases(&self) -> usize {
        if let State::Ready(_, phases) = &self.state { phases.len() } else { 0 }
    }

    /// Takes a reply of phase k. A failure drops the batch with all its phases.
    pub fn phase(&mut self, k: usize, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        self.faulty_phase(k, reply, |_, _| {})
    }

    /// The event of a fault in this step.
    pub fn faulty_phase(&mut self, k: usize, reply: &[u8], fault: Fault) -> Result<Vec<u8>, Abort> {
        self.take(Input::Phase(k, reply.to_vec(), fault), true)
    }

    /// The event of a fault in the memory of a ready batch. The call can keep nothing.
    pub fn faulty_memory(&mut self, fault: fn(&mut Batch)) {
        self.take(Input::Memory(fault), true).unwrap();
    }

    /// The event of a host that hands the reply of phase k to its phase together with the batch of another process.
    pub fn phase_on(&mut self, k: usize, other: &Process, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let (State::Ready(_, phases), State::Ready(batch, _)) = (&mut self.state, &other.state) else {
            return Err(Abort::OutOfTurn);
        };
        let (Step::Send(message) | Step::Done((), message)) = phases[k].round(batch, reply)?;
        Ok(message)
    }

    /// The dither seeds and run keys that a corrupt machine held in its batch after round 1.
    pub fn early_inside(&self) -> (Vec<u8>, Vec<u8>) {
        assert!(self.start.machine.store.lock().unwrap().corrupt, "an honest machine");
        let State::Batch(p) = self.copy_at(1).state else { panic!("no batch") };
        (p.early().seeds.to_vec(), p.early().ch.session_keys().to_vec())
    }

    /// The channel of a corrupt machine after round 1, with pair keys and run keys. The caller sets its transcript hash.
    pub fn channel_inside(&self, task: &Task) -> Channel {
        let Some(Input::Reply(reply)) = self.inputs.first() else { panic!("no reply") };
        self.start
            .channel(task, &reply[..reply.len() - if task.sealed { HASH * task.group.size() } else { 0 }])
    }

    /// The ready batch of a corrupt machine.
    pub fn batch_inside(&mut self) -> &mut Batch {
        assert!(self.start.machine.store.lock().unwrap().corrupt, "an honest machine");
        let State::Ready(batch, _) = &mut self.state else { panic!("no ready batch") };
        batch
    }
}
