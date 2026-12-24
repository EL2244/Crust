//! Key generation on replicated pieces, on the simulated network.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use rime_earned::pieces::{Certified, KeyGen, Next, Pending, Relay, Search};
use rime_earned::{Abort, Digest, Group, Row, Signer, pieces};
use std::sync::{Arc, Mutex};

/// What a party has written.
#[derive(Clone, Default)]
pub struct Disk {
    /// The marks of all entries that it has sent.
    pub marks: Vec<Digest>,
    pub store: Vec<u8>,
    /// The N signatures of round 8, kept after the first Load.
    pub signatures: Vec<u8>,
}
impl Disk {
    /// Writes a mark, unless it stands.
    pub fn mark(&mut self, mark: Digest) -> Result<(), Abort> {
        if self.marks.contains(&mark) {
            return Err(Abort::Refused);
        }
        self.marks.push(mark);
        Ok(())
    }
}
/// A party in key generation.
pub struct Holder {
    pub seed: [u8; 64],
    /// Its own copy of the group description, from a channel that it trusts.
    pub description: Vec<u8>,
    pub disk: Disk,
    pub run: Option<KeyGen>,
}
/// What key generation leaves.
#[derive(Clone)]
pub struct Keys {
    pub description: Vec<u8>,
    pub record: Vec<u8>,
    pub first: Digest,
    pub signatures: Vec<u8>,
    pub seeds: Vec<[u8; 64]>,
    pub disks: Vec<Disk>,
    /// The keys of the first Load, each of which serves one call of signer.
    loaded: Arc<Mutex<Vec<Option<Signer>>>>,
}

fn silent(e: (usize, Silence<Abort>)) -> String {
    match e.1 {
        Silence::Aborted(a) => format!("{a:?}"),
        Silence::Dropped => "Dropped".to_string(),
    }
}

/// Runs the sample in parts on the given number of threads.
pub fn sample(search: Search, threads: u64) -> Result<Certified, Abort> {
    let n = search.samples();
    let tallies = if threads <= 1 {
        vec![search.part(0, n)]
    } else {
        std::thread::scope(|scope| {
            let s = &search;
            let jobs: Vec<_> = (0..threads)
                .map(|k| scope.spawn(move || s.part(n * k / threads, n * (k + 1) / threads)))
                .collect();
            jobs.into_iter().map(|job| job.join().expect("a part ends")).collect()
        })
    };
    search.finish(tallies)
}

/// The parties of a group on a row, before key generation. Party i, from 0, has the seed seeds.get("seed", i, 0).
pub fn holders(row: &Row, seeds: Seeds) -> Result<Vec<Holder>, String> {
    let of: Vec<[u8; 64]> = (0..row.parties()).map(|i| seeds.get("seed", i, 0)).collect();
    let enrolments = of.iter().map(pieces::enrol).collect::<Result<Vec<_>, _>>();
    let description = pieces::describe(row, &enrolments.map_err(|e| format!("{e:?}"))?);
    let holder = |&seed| Holder { seed, description: description.clone(), disk: Disk::default(), run: None };
    Ok(of.iter().map(holder).collect())
}
/// Writes the mark of an entry, and then lets the entry leave.
pub fn send(p: &mut Holder, next: Pending) -> Result<Vec<u8>, Abort> {
    p.disk.mark(next.mark())?;
    let (run, message) = next.release();
    p.run = Some(run);
    Ok(message)
}
/// One party's start of a run.
pub fn start(p: &mut Holder, fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
    let next = KeyGen::start(&p.seed, &p.description, fresh)?;
    send(p, next)
}
/// One party's step of key generation. It writes mark and store before the certification leaves, and keeps a run that
/// comes back.
pub fn step(p: &mut Holder, reply: &[u8], threads: u64) -> Result<Vec<u8>, Abort> {
    let done = match p.run.take().ok_or(Abort::Refused)?.reply(reply)? {
        Next::Round(next) => return send(p, *next),
        Next::Check(search) => sample(*search, threads)?,
        Next::Certified(done) => *done,
        Next::Back(run, why) => {
            p.run = Some(*run);
            return Err(why);
        }
    };
    p.disk.mark(*done.mark())?;
    p.disk.store = done.store().to_vec();
    Ok(done.release())
}

/// One run of key generation through the coordinator, in which each party ends with Load. The disks keep their marks.
pub fn run_on(
    meter: &mut Meter,
    parties: &mut [Holder],
    seeds: Seeds,
    count: u64,
    threads: u64,
) -> Result<Keys, String> {
    let err = |e| format!("{e:?}");
    let everyone: Vec<usize> = (0..parties.len()).collect();
    meter.begin(Phase::Keygen);
    let mut relay = meter.coordinator(|| Relay::new(&parties[0].description)).map_err(err)?;
    let first =
        meter.round(&everyone, parties, To::All(&[]), |i, p, _| start(p, &seeds.get("run", i, count)));
    let mut messages = all(first).map_err(silent)?;
    for _ in 0..7 {
        let reply = meter.coordinator(|| relay.round(&messages)).map_err(err)?;
        let next = meter.round(&everyone, parties, To::All(&reply), |_, p, m| step(p, m, threads));
        messages = all(next).map_err(silent)?;
    }
    let public = meter.coordinator(|| relay.finish(&messages)).map_err(err)?;
    let done = meter.deliver(&everyone, parties, To::All(&public.signatures), |_, p, m| {
        let s = pieces::load(&p.seed, &p.description, &p.disk.store, m)?;
        p.disk.signatures = m.to_vec();
        Ok::<_, Abort>(Some(s))
    });
    Ok(Keys {
        loaded: Arc::new(Mutex::new(all(done).map_err(silent)?)),
        description: parties[0].description.clone(),
        record: public.record,
        first: public.first,
        signatures: public.signatures,
        seeds: parties.iter().map(|p| p.seed).collect(),
        disks: parties.iter().map(|p| p.disk.clone()).collect(),
    })
}

/// Runs until one passes its check, each on a meter of its own. It gives the last meter and the number of runs.
pub fn passing<T>(
    new: impl Fn() -> Meter,
    mut run: impl FnMut(&mut Meter, u64) -> Result<T, String>,
) -> Result<(T, Meter, u64), String> {
    let mut count = 0;
    loop {
        let mut meter = new();
        match run(&mut meter, count) {
            Err(e) if e == "Check" && count < 8 => count += 1,
            other => return other.map(|x| (x, meter, count + 1)),
        }
    }
}

impl Keys {
    /// Key generation on a row, which starts again on the same disks after a failed check.
    pub fn make(meter: &mut Meter, row: &Row, seeds: Seeds, threads: u64) -> Result<Keys, String> {
        let mut parties = holders(row, seeds)?;
        let mut count = 0;
        loop {
            match run_on(meter, &mut parties, seeds, count, threads) {
                Err(e) if e == "Check" && count < 8 => count += 1,
                other => return other,
            }
        }
    }
    /// The group, as a coordinator or a relying party reads it.
    pub fn group(&self) -> Box<Group> {
        pieces::group(&self.description, &self.record, &self.first, &self.signatures).expect("a group")
    }
    /// Load of party i, from 0, on its disk.
    pub fn load(&self, i: usize) -> Result<Signer, Abort> {
        pieces::load(&self.seeds[i], &self.description, &self.disks[i].store, &self.disks[i].signatures)
    }
    /// The key of party i, from 0.
    pub fn signer(&self, i: usize) -> Signer {
        let first = self.loaded.lock().expect("a lock")[i].take();
        first.unwrap_or_else(|| self.load(i).expect("a key"))
    }
    /// Bytes that a party stores: seed, description, store, signatures, marks and the gid in use.
    pub fn stored(&self) -> usize {
        let disk = &self.disks[0];
        64 + self.description.len() + disk.store.len() + disk.signatures.len() + 64 * (disk.marks.len() + 1)
    }
}

/// The check of party 1 at a row with a check, before its sample.
pub fn search(row: &Row, seeds: Seeds) -> Search {
    let mut parties = holders(row, seeds).expect("holders");
    let mut relay = Relay::new(&parties[0].description).expect("a relay");
    let mut messages = Vec::new();
    for (i, p) in parties.iter_mut().enumerate() {
        messages.push(start(p, &seeds.get("run", i, 0)).unwrap());
    }
    for _ in 0..6 {
        let reply = relay.round(&messages).unwrap();
        messages = parties.iter_mut().map(|p| step(p, &reply, 1).unwrap()).collect();
    }
    let reply = relay.round(&messages).unwrap();
    let Ok(Next::Check(search)) = parties[0].run.take().unwrap().reply(&reply) else { panic!("a check") };
    *search
}
/// The seconds that one core takes for the whole sample at a row, projected from its first n samples.
pub fn check_seconds(row: &Row, n: u64) -> f64 {
    let (mut search, mut meter) = ([search(row, Seeds::Run(0))], Meter::new(1));
    meter.begin(Phase::Keygen);
    meter.local(&[0], &mut search, |_, s| drop(s.part(0, n)));
    meter.of(Phase::Keygen).cpu[0] * search[0].samples() as f64 / n.min(search[0].samples()) as f64
}
