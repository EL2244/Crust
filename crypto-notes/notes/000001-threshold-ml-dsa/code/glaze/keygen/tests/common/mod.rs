//! Key generation through the meter, threads for a party, and signing on the engine's coins, shared by the tests, the
//! demo and the benchmark.
use glaze::list::List;
use glaze::session::{Group, Signer};
use glaze_engine::{Pool, Request};
use glaze_keygen::run::{KeyGen, Next, Relay};
use glaze_keygen::store::{Keys, Record, Store};
use glaze_keygen::{Abort, Alone, Workers, lab, store};
use harness::meter::{all, charge, thread_time};
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::{Coordinator, Party, Step};
use std::sync::Arc;

#[allow(dead_code)]
#[path = "../../../core/tests/common/mod.rs"]
pub mod glaze_run;

/// Runs each job on a thread of its own.
pub struct Threads(pub usize);

impl Workers for Threads {
    fn count(&self) -> usize {
        self.0
    }

    #[cfg(not(lean))]
    fn run(&self, jobs: Vec<glaze_keygen::Job<'_>>) {
        glaze_centred::Workers::run(self, jobs)
    }
}

impl glaze_centred::Workers for Threads {
    fn count(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: Vec<glaze_centred::Job<'_>>) {
        std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
    }
}

/// A list of these rows and sets.
pub fn list(rows: &[u8], sets: &[u32]) -> List {
    List::new(&glaze::list::row(rows[0]).expect("a row"), rows, sets).expect("a list")
}

/// The list of a record of version 1.
pub fn list_of(record: &Record) -> &List {
    #[cfg(feature = "joined")]
    return record.list().centred().expect("version 1");
    #[cfg(not(feature = "joined"))]
    record.list()
}

/// The members of a set.
pub fn members(set: u32) -> Vec<usize> {
    (0..32).filter(|i| set >> i & 1 == 1).collect()
}

/// What a run of key generation leaves: the key as a verifier reads it, the stores, the public strings, and the string
/// that party 1 wrote.
pub struct Made {
    pub record: Record,
    pub stores: Vec<Store>,
    pub description: Vec<u8>,
    pub strings: [Vec<u8>; 2],
    pub disk: zeroize::Zeroizing<Vec<u8>>,
}

/// The lasting seeds and the description.
pub fn enrolled(list: &List, seeds: Seeds) -> (Vec<[u8; 64]>, Vec<u8>) {
    let n = glaze::list::row(list.rows()[0]).expect("a row").n;
    let own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(store::enrol).collect();
    (own, store::describe(list, 192, &keys).expect("a description"))
}

/// One run of key generation. It notes what a party keeps on disk: description, certificate and its string.
pub fn generate(
    meter: &mut Meter,
    list: &List,
    seeds: Seeds,
    run: u64,
    workers: &dyn Workers,
) -> Result<Made, String> {
    let (own, description) = enrolled(list, seeds);
    generate_on(meter, own, description, seeds, run, workers)
}

/// The lasting seeds and the description for rows of the joined form.
#[cfg(feature = "joined")]
pub fn enrolled_joined(rows: &[u8], sets: &[u32], seeds: Seeds) -> (Vec<[u8; 64]>, Vec<u8>) {
    enrolled_in(glaze_joined::form::Form::PLAIN, rows, sets, seeds)
}

/// The first of some runs of version 2 in the tossed form that passes its key check.
#[cfg(feature = "joined")]
pub fn passing_tossed(
    meter: &mut Meter,
    rows: &[u8],
    sets: &[u32],
    seeds: Seeds,
    workers: &dyn Workers,
) -> Made {
    let (own, description) = enrolled_in(glaze_joined::form::Form::TOSSED, rows, sets, seeds);
    let one = |run| generate_on(meter, own.clone(), description.clone(), seeds, run, workers).ok();
    (0..4).find_map(one).expect("a key passes its check")
}

/// The same as enrolled_joined, in the plain or the tossed form.
#[cfg(feature = "joined")]
pub fn enrolled_in(
    form: glaze_joined::form::Form,
    rows: &[u8],
    sets: &[u32],
    seeds: Seeds,
) -> (Vec<[u8; 64]>, Vec<u8>) {
    let n = glaze_joined::rows::row(rows[0]).expect("a row").core.n;
    let own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    let (list, keys) = (
        glaze_joined::keys::List::formed(form, rows, sets),
        own.iter().map(store::enrol).collect::<Vec<_>>(),
    );
    (own, store::describe_joined(&list.expect("a list"), &keys).expect("a description"))
}

/// One run on such a description.
#[cfg(feature = "joined")]
pub fn generate_joined(
    meter: &mut Meter,
    rows: &[u8],
    sets: &[u32],
    seeds: Seeds,
    run: u64,
    workers: &dyn Workers,
) -> Result<Made, String> {
    let (own, description) = enrolled_joined(rows, sets, seeds);
    generate_on(meter, own, description, seeds, run, workers)
}

/// The first of some runs on such a description that passes its key check.
#[cfg(feature = "joined")]
pub fn passing_joined(
    meter: &mut Meter,
    rows: &[u8],
    sets: &[u32],
    seeds: Seeds,
    workers: &dyn Workers,
) -> Made {
    let one = |run| generate_joined(meter, rows, sets, seeds, run, workers).ok();
    (0..4).find_map(one).expect("a key passes its check")
}

/// The digest of the build of the tests.
#[cfg(feature = "joined")]
pub const BUILD: [u8; 32] = [4; 32];

/// The lasting seeds and the description for rows in a form, in version 4.
#[cfg(feature = "joined")]
pub fn enrolled_formed(form: (u8, u8), rows: &[u8], sets: &[u32], seeds: Seeds) -> (Vec<[u8; 64]>, Vec<u8>) {
    let form = glaze_joined::form::Form { kind: form.0, level: form.1 };
    let list = glaze_joined::keys::List::formed(form, rows, sets).expect("a list");
    let n = list.row(rows[0]).expect("a row").core.n;
    let own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(store::enrol).collect();
    (own, store::formed::describe(&list, &keys).expect("a description"))
}

/// One run of version 4.
#[cfg(feature = "joined")]
pub fn generate_formed(
    meter: &mut Meter,
    enrolled: &(Vec<[u8; 64]>, Vec<u8>),
    seeds: Seeds,
    run: u64,
    workers: &dyn Workers,
) -> Result<Made, String> {
    use glaze_keygen::run::formed::{KeyGen, Next, Relay};
    let (own, description) = enrolled;
    let (text, everyone) = (|e| format!("{e:?}"), (0..own.len()).collect::<Vec<_>>());
    if meter.of(Phase::Keygen).begun == 0 {
        meter.begin(Phase::Keygen);
    }
    let mut relay = meter.coordinator(|| Relay::new(description)).map_err(text)?;
    let moves = meter.round_by_value(&everyone, vec![(); own.len()], To::All(&[]), |i, (), _| {
        KeyGen::start(&own[i], i, description, &BUILD, run as u32 + 1, &seeds.get("run", i, run))
    });
    let silent = |e: (usize, harness::Silence<Abort>)| format!("party {}: {:?}", e.0, e.1);
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    for _ in 0..3 {
        let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
        let step = |_, k: KeyGen, m: &[u8]| match k.reply(m, workers)? {
            Next::Send(k, out) => Ok((*k, out)),
            Next::Certify { .. } => Err(Abort::Refused),
        };
        let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), step);
        (runs, sent) = all(moves).map_err(silent)?.into_iter().unzip();
    }
    let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    let step = |_, k: KeyGen, m: &[u8]| match k.reply(m, workers)? {
        Next::Certify { record, stored, message } => {
            Ok(((store::formed::name(description, &record)?, store::kid(&record), stored), message))
        }
        Next::Send(..) => Err(Abort::Refused),
    };
    let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), step);
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let mut replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    let bytes = meter.coordinator(|| relay.record()).map_err(text)?;
    let (kept, disk) = (disks.iter().map(|d| d.2.len()).max().unwrap_or(0), disks[1].2.clone());
    let name = disks[0].0;
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, kid, stored), m| {
        store::formed::load(description, (&kid, i), &stored, m)
    });
    let (stores, certificate) = (all(done).map_err(silent)?, replies.swap_remove(0));
    let record =
        store::formed::verify(description, stores[0].record().kid(), &bytes, &certificate).map_err(text)?;
    assert!(stores.iter().all(|d| d.record().kid() == record.kid()), "all certified one key");
    assert!(name == glaze::session::key_name(&record.public()));
    meter.store(description.len() + certificate.len() + kept);
    Ok(Made { record, stores, description: description.clone(), strings: [bytes, certificate], disk })
}

/// The first of some runs of version 4 that passes its key check.
#[cfg(feature = "joined")]
pub fn passing_formed(
    meter: &mut Meter,
    form: (u8, u8),
    rows: &[u8],
    sets: &[u32],
    seeds: Seeds,
    workers: &dyn Workers,
) -> Made {
    let enrolled = enrolled_formed(form, rows, sets, seeds);
    let one = |run| generate_formed(meter, &enrolled, seeds, run, workers).ok();
    (0..4).find_map(one).expect("a key passes its check")
}

fn generate_on(
    meter: &mut Meter,
    own: Vec<[u8; 64]>,
    description: Vec<u8>,
    seeds: Seeds,
    run: u64,
    workers: &dyn Workers,
) -> Result<Made, String> {
    let (text, everyone) = (|e| format!("{e:?}"), (0..own.len()).collect::<Vec<_>>());
    // Runs that fail on one meter count toward the key that passes.
    if meter.of(Phase::Keygen).begun == 0 {
        meter.begin(Phase::Keygen);
    }
    let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(text)?;
    let moves = meter.round_by_value(&everyone, vec![(); own.len()], To::All(&[]), |i, (), _| {
        KeyGen::start(&own[i], i, &description, run as u32 + 1, &seeds.get("run", i, run))
    });
    let silent = |e: (usize, harness::Silence<Abort>)| format!("party {}: {:?}", e.0, e.1);
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    for _ in 0..3 {
        let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
        let step = |_, k: KeyGen, m: &[u8]| match k.reply(m, workers)? {
            Next::Send(k, out) => Ok((*k, out)),
            Next::Certify { .. } => Err(Abort::Refused),
        };
        let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), step);
        (runs, sent) = all(moves).map_err(silent)?.into_iter().unzip();
    }
    let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    // A host tests and records the name of the key, and writes the string, before the signature leaves.
    let step = |_, k: KeyGen, m: &[u8]| match k.reply(m, workers)? {
        Next::Certify { record, stored, message } => {
            Ok(((store::name(&description, &record)?, store::kid(&record), stored), message))
        }
        Next::Send(..) => Err(Abort::Refused),
    };
    let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), step);
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let mut replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    let bytes = meter.coordinator(|| relay.record()).map_err(text)?;
    let (kept, disk) = (disks.iter().map(|d| d.2.len()).max().unwrap_or(0), disks[1].2.clone());
    let name = disks[0].0;
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, kid, stored), m| {
        store::load(&description, (&kid, i), &stored, m)
    });
    let (stores, certificate) = (all(done).map_err(silent)?, replies.swap_remove(0));
    let record = store::verify(&description, stores[0].record().kid(), &bytes, &certificate).map_err(text)?;
    assert!(stores.iter().all(|d| d.record().kid() == record.kid()), "all certified one key");
    assert!(name == glaze::session::key_name(&record.public()));
    meter.store(description.len() + certificate.len() + kept);
    Ok(Made { record, stores, description, strings: [bytes, certificate], disk })
}

/// The first of some runs that passes its key check.
pub fn passing(meter: &mut Meter, list: &List, seeds: Seeds, workers: &dyn Workers) -> Made {
    (0..4).find_map(|run| generate(meter, list, seeds, run, workers).ok()).expect("a key passes its check")
}

/// A run at 5 of 7 on the paths of large keys (module lab). It gives the record and the store of party 0.
pub fn on_large_paths(seeds: Seeds) -> (Vec<u8>, Store) {
    let (own, description) = enrolled(&list(&[1], &[]), seeds);
    let start = |i: usize| lab::start(&own[i], i, &description, 1, &seeds.get("run", i, 0)).expect("a run");
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
    let (mut relay, mut disks) = (lab::relay(&description).expect("a relay"), Vec::new());
    for _ in 0..4 {
        sent.iter().for_each(|m| ct::open_slice(m));
        let replies = relay.round(&core::mem::take(&mut sent)).expect("messages");
        for (k, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match k.reply(&reply, &Alone).expect("a step") {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify { record, stored, message } => {
                    (disks.push((record, stored)), sent.push(message)).0
                }
            }
        }
    }
    sent.iter().for_each(|m| ct::open_slice(m));
    let certificate = &relay.round(&sent).expect("signatures")[0];
    let store =
        lab::load(&description, (&store::kid(&disks[0].0), 0), &disks[0].1, certificate).expect("a store");
    (disks.swap_remove(0).0, store)
}

/// A run in the late form at 7 of 10 on the paths of large keys, and all rests of one party on draws in 32 bits. It
/// gives the record.
#[cfg(feature = "joined")]
pub fn formed_on_large_paths(seeds: Seeds) -> Vec<u8> {
    use glaze_keygen::run::formed::Next;
    let (own, description) = enrolled_formed((3, 192), &[211], &[], seeds);
    let start = |i: usize| lab::formed::start(&own[i], i, &description, &BUILD, &seeds.get("run", i, 0));
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..10).map(|i| start(i).expect("a run")).unzip();
    let mut relay = lab::formed::relay(&description).expect("a relay");
    for _ in 0..4 {
        sent.iter().for_each(|m| ct::open_slice(m));
        let replies = relay.round(&core::mem::take(&mut sent)).expect("messages");
        for (k, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match k.reply(&reply, &Alone).expect("a step") {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify { message, .. } => sent.push(message),
            }
        }
    }
    let form = glaze_joined::form::Form { kind: 3, level: 192 };
    let list = glaze_joined::keys::List::formed(form, &[211], &[]).expect("a list");
    lab::formed::rests(&list, &seeds.get("rests", 0, 0)).expect("rests");
    relay.record().expect("a record")
}

/// One signer for each party of the group, on the first key of each list. Those with no list hold nothing.
pub fn signers(group: &Arc<Group>, mut keys: Vec<Keys>) -> Vec<Signer> {
    let mut out = Vec::with_capacity(group.row().n);
    for id in 0..group.row().n {
        let key = keys.iter_mut().find(|k| k[0].id == id).and_then(|k| k.take(0));
        out.push(Signer::new(group.clone(), key.unwrap_or_else(|| store::empty(id))));
    }
    out
}

impl Made {
    /// The keys of a set's members at a row.
    pub fn keys(&self, row: u8, set: &[usize], workers: &dyn Workers) -> Result<Vec<Keys>, Abort> {
        set.iter().map(|&i| self.stores[i].keys(&[(row, set)], workers)).collect()
    }

    /// The group of a centred row under a new file, which passes its test.
    pub fn centred(&self, row: u8, threads: usize) -> Arc<Group> {
        let public = self.record.public();
        let mut basis = glaze_centred::Basis::make(&public, &Threads(threads)).expect("a basis");
        let mut installed = None;
        let made = basis.file(&[row; 32], &Threads(threads), |bytes| {
            installed = glaze::centred::install(&public, list_of(&self.record), row, bytes, None).ok();
            installed.is_some()
        });
        made.expect("a file passes");
        self.record.group(row, installed).expect("a group")
    }
}

/// The reference string. The members of the set expand it side by side, so its time counts for each of them and once
/// on the path. The coordinator reads none. The constant elements (Crs::new) lie off the meter.
pub fn expanded(meter: &mut Meter, set: &[usize], expand: impl FnOnce(&mut Crs) -> bool) -> Option<Crs> {
    let mut crs = Crs::new();
    let (good, spent) = thread_time(|| expand(&mut crs));
    meter.local(set, &mut vec![(); set[set.len() - 1] + 1], |_, ()| charge((spent, spent)));
    good.then_some(crs)
}

/// A ready pool on the lattice engine's coins.
pub fn pool(
    meter: &mut Meter,
    group: &Group,
    signers: &mut [Signer],
    set: &[usize],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
) -> Result<glaze_run::Prepared, String> {
    meter.begin(Phase::Offline);
    let request = Request::new(group, set, blocks);
    let crs = expanded(meter, set, |crs| request.expand(crs).is_ok()).ok_or("over the caps")?;
    let id = coins(meter, (&request, &crs), signers, set, seeds, pool)?;
    glaze_run::pool_rounds(meter, signers, set, id, blocks, seeds, pool).map_err(|e| format!("{e:?}"))
}

/// One session of the engine, on a reference string that is expanded. The signers take their coins, under the id that
/// it gives.
pub fn coins(
    meter: &mut Meter,
    (request, crs): (&Request, &Crs),
    signers: &mut [Signer],
    set: &[usize],
    seeds: Seeds,
    pool: u64,
) -> Result<[u8; 32], String> {
    fn text(e: impl core::fmt::Debug) -> String {
        format!("{e:?}")
    }
    let (mut coordinator, task): (Coordinator<Pool<Lattice>>, _) =
        meter.coordinator(|| Pool::coordinator(request)).map_err(text)?;
    let start = |i, s: &Signer, task: &[u8]| {
        Pool::<Lattice>::party(crs, s.key(), request, task, &seeds.get::<64>("engine", i, pool))
    };
    let lent = set.iter().map(|&i| &signers[i]).collect();
    let started = all(meter.round_by_value(set, lent, To::All(&task), start)).map_err(text)?;
    let (mut parties, mut messages): (Vec<Party<Pool<Lattice>>>, Vec<Vec<u8>>) = started.into_iter().unzip();
    let (id, coins) = loop {
        for (place, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(place, message)).map_err(text)?;
        }
        let turn = meter.coordinator(|| coordinator.close(crs)).map_err(text)?;
        let replies: Vec<Vec<u8>> =
            meter.coordinator(|| (0..set.len()).map(|place| turn.replies.to(place)).collect());
        if let Some(id) = turn.done {
            let end = |_, mut party: Party<Pool<Lattice>>, reply: &[u8]| match party.round(crs, reply) {
                Ok(Step::Done(made)) => Ok(made),
                other => Err(text(other.err())),
            };
            break (id, all(meter.deliver_by_value(set, parties, To::Each(&replies), end)).map_err(text)?);
        }
        let step = |_, mut party: Party<Pool<Lattice>>, reply: &[u8]| match party.round(crs, reply) {
            Ok(Step::Send(message)) => Ok((party, message)),
            other => Err(text(other.err())),
        };
        let moved = all(meter.round_by_value(set, parties, To::Each(&replies), step)).map_err(text)?;
        (parties, messages) = moved.into_iter().unzip();
    };
    for (place, c) in coins.into_iter().enumerate() {
        signers[set[place]].take_coins(c);
    }
    Ok(id)
}

/// A signature on dealt coins that pass the window at once, or None if no block of the pool signs.
pub fn sign_quickly(group: &Arc<Group>, keys: Vec<Keys>, blocks: usize, seeds: Seeds) -> Option<Vec<u8>> {
    let (set, mut meter) = (keys[0][0].set.clone(), Meter::new(group.row().n));
    let mut signers = signers(group, keys);
    let change = &glaze_run::into_window;
    let pre = glaze_run::prepare_changed(&mut meter, group, &mut signers, &set, blocks, seeds, 0, change);
    let pre = pre.expect("a pool");
    let sig = glaze_run::sign(&mut meter, group, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0).ok()?;
    harness::stock::assert_verifies(&group.public().pk, &[], b"m", &sig);
    Some(sig)
}
