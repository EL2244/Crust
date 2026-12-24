//! What the tests, the demo and the benchmark share: one key generation, with every message carried by the meter.
#![allow(dead_code)]
use graupel::dealer::Dealt;
use graupel::key::held;
use graupel_keygen::engine::Engine;
use graupel_keygen::upload::TRIAL_BOUND;
use graupel_keygen::{Abort, Admitted, Committee, Coordinator, Identity, Party, Step, reference_string};
use graupel_reshare::kem_public_key;
use harness::meter::Silence;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use std::ops::Range;

/// The identity of party i, counted from 0.
pub fn identity(seeds: Seeds, i: usize) -> Identity {
    let secret = |purpose| held(&seeds.get::<64>(purpose, i, 0));
    Identity { kem_seed: secret("keygen kem"), lasting: secret("keygen lasting") }
}

fn committee_of(t: u8, identities: &[Identity]) -> Committee {
    let keys = Vec::from_iter(identities.iter().map(|identity| kem_public_key(&identity.kem_seed)));
    Committee { threshold: t, order: 0, keys }
}

/// The first committee of t of n on fixed seeds.
pub fn committee(seeds: Seeds, t: u8, n: usize) -> Committee {
    committee_of(t, &Vec::from_iter((0..n).map(|i| identity(seeds, i))))
}

/// How a run ended early: the coordinator refused a message of a round, or parties refused the reply to it.
#[derive(Debug, PartialEq)]
pub enum Ended {
    Coordinator(usize, Abort),
    Parties(usize, Vec<Option<Abort>>),
}

/// All results, or the cause at each party.
fn all<T>(round: usize, results: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Ended> {
    let cause =
        |result: &Result<T, _>| if let Err(Silence::Aborted(cause)) = result { Some(*cause) } else { None };
    let causes = Vec::from_iter(results.iter().map(cause));
    results.into_iter().collect::<Result<_, _>>().map_err(|_| Ended::Parties(round, causes))
}

/// One key generation. It gives the group key, the marked shares and the table, which all parties hold alike.
pub fn run<E: Engine + Send>(meter: &mut Meter, t: u8, n: usize, seeds: Seeds) -> Result<Dealt, Ended> {
    run_part::<E>(meter, 0..usize::MAX, (t, n), seeds, Some(TRIAL_BOUND), &mut |_, _, _| ())
        .map(|key| key.expect("a whole run"))
}

/// What a test does with the coordinator before it takes the messages of a round.
pub type Probe<'a, E> = &'a mut dyn FnMut(usize, &mut Coordinator<E>, &[Vec<u8>]);

/// The same, where the meter carries the replies to these rounds and the answers to them, a meter of its own carries
/// what comes before, and the run stops with no key at their end. The trial block takes this bound, or is left out.
pub fn run_part<E: Engine + Send>(
    watched: &mut Meter,
    rounds: Range<usize>,
    (t, n): (u8, usize),
    seeds: Seeds,
    trial: Option<u64>,
    probe: Probe<E>,
) -> Result<Option<Dealt>, Ended> {
    run_with_t0(watched, rounds, (t, n), seeds, trial, probe).map(|key| key.map(|key| key.0))
}

/// The same, with the low part of t, which all parties hold alike.
pub fn run_with_t0<E: Engine + Send>(
    watched: &mut Meter,
    rounds: Range<usize>,
    (t, n): (u8, usize),
    seeds: Seeds,
    trial: Option<u64>,
    probe: Probe<E>,
) -> Result<Option<(Dealt, Vec<u8>)>, Ended> {
    let mut calm = Meter::new(n).with_threaded_parties();
    watched.begin(Phase::Keygen);
    let mut meter = if rounds.start == 0 { &mut *watched } else { &mut calm };
    let identities = Vec::from_iter((0..n).map(|i| identity(seeds, i)));
    let (committee, ids) = (committee_of(t, &identities), Vec::from_iter(0..n));
    let crs = meter.coordinator(|| reference_string(&committee));
    let (mut coordinator, task) =
        meter.coordinator(|| Coordinator::<E>::start(&committee)).expect("a valid committee");
    // Each party expands the string too. All expand the same, so later rounds read one copy.
    let start = |i: usize, (), task: &[u8]| {
        let crs = reference_string(&committee);
        Party::<E>::start(&crs, &identities[i], &committee, &[], task, &seeds.get("keygen fresh", i, 0))
    };
    let started = all(0, meter.round_by_value(&ids, vec![(); n], To::All(&task), start))?;
    let (parties, mut messages): (Vec<_>, Vec<_>) = started.into_iter().unzip();
    let mut parties =
        Vec::from_iter(parties.into_iter().map(|party| (party.with_trial(trial), None::<Admitted>)));
    for round in 0..rounds.end {
        let refused = |cause| Ended::Coordinator(round, cause);
        if round == rounds.start {
            meter = &mut *watched;
        }
        probe(round, &mut coordinator, &messages);
        for place in coordinator.owing() {
            let message = std::mem::take(&mut messages[place]);
            meter.coordinator(|| coordinator.take(place, &message)).map_err(refused)?;
        }
        let replies = meter.coordinator(|| coordinator.close(&crs)).map_err(refused)?;
        let last = replies.last;
        let each = meter.coordinator(|| {
            let replies = replies;
            Vec::from_iter(ids.iter().map(|&place| replies.to(place)))
        });
        if last {
            // False tags and the party's own give no mark and change nothing, so each run holds these twins.
            for ((_, stored), tags) in parties.iter_mut().zip(&each) {
                let stored = stored.as_mut().expect("a stored share");
                for other in [Vec::from_iter(tags.iter().map(|&b| !b)), stored.tags.sent().to_vec()] {
                    assert!(stored.tags.finish(&mut stored.share, &other).is_err() && !stored.share.marked());
                }
            }
            let mark = |_, (_, stored): (_, Option<Admitted>), tags: &[u8]| {
                let mut stored = stored.expect("a stored share");
                stored.tags.finish(&mut stored.share, tags).map_err(Abort::Table)?;
                Ok(stored)
            };
            let stored = all(round, meter.deliver_by_value(&ids, parties, To::Each(&each), mark))?;
            let (group, table) = (stored[0].share.group().clone(), stored[0].table.clone());
            assert!(stored.iter().all(|s| *s.share.group() == group && s.table == table && s.share.marked()));
            let t0 = stored[0].t0.clone();
            assert!(stored.iter().all(|s| s.t0 == t0));
            let shares = Vec::from_iter(stored.into_iter().map(|s| s.share));
            return Ok(Some((Dealt { group, table, shares }, t0)));
        }
        let step = |_, (party, kept): &mut (Party<E>, Option<Admitted>), reply: &[u8]| {
            Ok(match party.round(&crs, reply)? {
                Step::Send(message) => message,
                Step::Listen => Vec::new(),
                Step::Store(stored) => kept.insert(stored.admit(&[])?).tags.sent().to_vec(),
            })
        };
        messages = all(round, meter.round(&ids, &mut parties, To::Each(&each), step))?;
    }
    Ok(None)
}
