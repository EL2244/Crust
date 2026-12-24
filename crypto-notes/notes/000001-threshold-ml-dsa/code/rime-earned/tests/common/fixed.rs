//! Key generation of a fixed set on the simulated network.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use rime_earned::fixed_set::{self, KeyGen, Next, Pending, Relay, Search};
use rime_earned::{Abort, Group, Row, Signer};

/// A party in key generation.
pub struct Holder {
    pub seed: [u8; 32],
    pub description: Vec<u8>,
    pub run: Option<KeyGen>,
    /// The marks on disk.
    pub marks: Vec<[u8; 64]>,
}
impl Holder {
    /// Starts a run on fresh bytes.
    pub fn start(&mut self, fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        self.send(KeyGen::start(&self.seed, &self.description, fresh)?)
    }
    /// Writes a mark, unless it stands.
    fn mark(&mut self, mark: &[u8; 64]) -> Result<(), Abort> {
        if self.marks.contains(mark) {
            return Err(Abort::Refused);
        }
        self.marks.push(*mark);
        Ok(())
    }
    /// Writes the mark of a message, and then lets the message leave.
    fn send(&mut self, next: Pending) -> Result<Vec<u8>, Abort> {
        self.mark(next.mark())?;
        let (run, message) = next.release();
        self.run = Some(run);
        Ok(message)
    }
}
/// Runs the sample of one draw in parts on the given number of threads, and gives what follows.
pub fn sample(search: Search, threads: u64) -> Result<Next, Abort> {
    let n = search.samples();
    let tallies = std::thread::scope(|scope| {
        let s = &search;
        if threads <= 1 {
            return vec![s.part(0, n)];
        }
        let part = |k| scope.spawn(move || s.part(n * k / threads, n * (k + 1) / threads));
        let jobs: Vec<_> = (0..threads).map(part).collect();
        jobs.into_iter().map(|job| job.join().expect("a part ends")).collect()
    });
    search.finish(tallies)
}
/// The holders of a group on a row, before key generation.
pub fn holders(row: &Row, seeds: Seeds) -> Result<Vec<Holder>, String> {
    let of: Vec<[u8; 32]> = (0..row.parties()).map(|i| seeds.get("seed", i, 0)).collect();
    let keys = of.iter().map(fixed_set::identity_key).collect::<Result<Vec<_>, _>>();
    let description = fixed_set::describe(row, b"demo", &keys.map_err(|e| format!("{e:?}"))?);
    let holder = |&seed| Holder { seed, description: description.clone(), run: None, marks: Vec::new() };
    Ok(of.iter().map(holder).collect())
}
/// One party's step of key generation.
pub fn step(p: &mut Holder, reply: &[u8], threads: u64) -> Result<Vec<u8>, Abort> {
    let mut next = p.run.take().ok_or(Abort::Refused)?.reply(reply)?;
    loop {
        match next {
            Next::Round(next) => return p.send(*next),
            Next::Check(search) => next = sample(*search, threads)?,
            Next::Certified(done) => {
                p.mark(done.mark())?;
                return Ok(done.release());
            }
        }
    }
}

/// What key generation leaves.
#[derive(Clone)]
pub struct Keys {
    pub seeds: Vec<[u8; 32]>,
    pub description: Vec<u8>,
    pub data: Vec<u8>,
    /// The marks of all parties, joined.
    pub marks: Vec<u8>,
}
impl Keys {
    /// Key generation through the coordinator, with the check of each party on the given number of threads.
    pub fn make(meter: &mut Meter, row: &Row, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let err = |e| format!("{e:?}");
        let mut parties = holders(row, seeds)?;
        let everyone: Vec<usize> = (0..parties.len()).collect();
        meter.begin(Phase::Keygen);
        let mut relay = meter.coordinator(|| Relay::new(&parties[0].description)).map_err(err)?;
        let first =
            meter.round(&everyone, &mut parties, To::All(&[]), |i, p, _| p.start(&seeds.get("run", i, 0)));
        let mut messages = all(first).map_err(super::silent)?;
        for _ in 0..4 {
            let replies = meter.coordinator(|| relay.round(&messages)).map_err(err)?;
            let next =
                meter.round(&everyone, &mut parties, To::Each(&replies), |_, p, m| step(p, m, threads));
            messages = all(next).map_err(super::silent)?;
        }
        let data = meter.coordinator(|| relay.finish(&messages)).map_err(err)?;
        let done = meter.deliver(&everyone, &mut parties, To::All(&data), |_, p, m| {
            fixed_set::recover(&p.seed, &p.description, m).map(drop)
        });
        all(done).map_err(super::silent)?;
        let description = parties[0].description.clone();
        let marks = parties.iter().flat_map(|p| p.marks.concat()).collect();
        Ok(Keys { seeds: parties.iter().map(|p| p.seed).collect(), description, data, marks })
    }
    pub fn group(&self) -> Box<Group> {
        fixed_set::group(&self.description, &self.data).expect("a group")
    }
    pub fn signer(&self, i: usize) -> Signer {
        fixed_set::recover(&self.seeds[i], &self.description, &self.data).expect("a key part")
    }
    /// The bytes that a party stores: seed, recovery data, its marks and the gid in use.
    pub fn stored(&self) -> usize {
        32 + self.data.len() + self.marks.len() / self.seeds.len() + 64
    }
}

/// The seconds that one core takes for the whole sample of one draw at a row, projected from its first n samples.
pub fn check_seconds(row: &Row, n: u64) -> f64 {
    let mut parties = holders(row, Seeds::Run(0)).expect("holders");
    let mut relay = Relay::new(&parties[0].description).expect("a relay");
    let mut messages = Vec::new();
    for (i, p) in parties.iter_mut().enumerate() {
        messages.push(p.start(&Seeds::Run(0).get("run", i, 0)).unwrap());
    }
    let replies = relay.round(&messages).unwrap();
    let messages: Vec<_> = parties.iter_mut().zip(&replies).map(|(p, m)| step(p, m, 1).unwrap()).collect();
    let replies = relay.round(&messages).unwrap();
    let Ok(Next::Check(search)) = parties[0].run.take().unwrap().reply(&replies[0]) else {
        panic!("a check")
    };
    let mut meter = Meter::new(1);
    meter.begin(Phase::Keygen);
    meter.local(&[0], &mut [search], |_, s| drop(s.part(0, n)));
    meter.of(Phase::Keygen).cpu[0] * row.samples() as f64 / n as f64
}
