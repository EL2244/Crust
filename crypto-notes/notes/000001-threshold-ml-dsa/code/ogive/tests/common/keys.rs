//! Key generation on a meter, which the demo, the tests and the benchmark share.
use harness::meter::{Silence, all};
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use ogive::{Abort, Form, Group, Key, KeyGen, Keying, Parties, Relay, Row, Signer};
use ogive::{describe, group, identity_key};

/// A key, with its parties loaded. Party i + 1 stands at place i of each list.
pub struct World {
    pub description: Vec<u8>,
    pub data: Vec<u8>,
    pub group: Group,
    pub signers: Vec<Signer>,
    pub seeds: Vec<Key>,
}

/// The seeds of n parties, and their description.
pub fn described(form: Form, row: u8, t: u8, n: usize, team: Parties, seeds: Seeds) -> (Vec<Key>, Vec<u8>) {
    let own: Vec<Key> = (0..n).map(|i| seeds.get("seed", i, 0)).collect();
    let keys: Vec<Vec<u8>> = own.iter().map(|seed| identity_key(seed).expect("a key")).collect();
    keys.iter().for_each(|key| ct::open_slice(key));
    (own, describe(form, &Row::find(row).expect("a row"), t, team, b"demo", &keys))
}

/// Run number count on a description. It gives the recovery data, or None if a share fails the key check.
pub fn run(
    meter: &mut Meter,
    own: &[Key],
    description: &[u8],
    seeds: Seeds,
    count: u64,
) -> Result<Option<Vec<u8>>, String> {
    let (err, silent) = (|e: Abort| format!("coordinator: {e:?}"), |e| format!("{e:?}"));
    let everyone: Vec<usize> = (0..own.len()).collect();
    if meter.of(Phase::Keygen).begun == 0 {
        meter.begin(Phase::Keygen);
    }
    let mut relay = meter.coordinator(|| Relay::new(description)).map_err(err)?;
    let first = meter.round_by_value(&everyone, own.to_vec(), To::All(&[]), |i, seed, _| {
        KeyGen::start(&seed, description, &seeds.get("run", i, count))
            .map(|(run, m)| (Some(Box::new(run)), m))
    });
    let (mut runs, mut messages): (Vec<_>, Vec<_>) = all(first).map_err(silent)?.into_iter().unzip();
    for _ in 0..4 {
        let replies = meter.coordinator(|| relay.round(&messages)).map_err(err)?;
        let next = meter.round_by_value(&everyone, runs, To::Each(&replies), |_, run, m| {
            match run.ok_or(Abort::Refused)?.reply(m)? {
                Keying::Round(run, message) => Ok((Some(run), message)),
                Keying::Certified(message) => Ok((None, message)),
            }
        });
        match all(next) {
            Err((_, Silence::Aborted(Abort::KeyCheck))) => return Ok(None),
            other => (runs, messages) = other.map_err(silent)?.into_iter().unzip(),
        }
    }
    meter.coordinator(|| relay.finish(&messages)).map(Some).map_err(err)
}

/// Key generation on the row of a number, which runs again while a share fails the key check.
pub fn keygen(
    meter: &mut Meter,
    form: Form,
    row: u8,
    t: u8,
    n: usize,
    team: Parties,
    seeds: Seeds,
) -> Result<World, String> {
    let (own, description) = described(form, row, t, n, team, seeds);
    for count in 0..64 {
        if let Some(data) = run(meter, &own, &description, seeds, count)? {
            let everyone: Vec<usize> = (0..n).collect();
            let loaded = meter.deliver_by_value(&everyone, own.clone(), To::All(&data), |_, seed, m| {
                Signer::recover(&seed, &description, m)
            });
            let signers = all(loaded).map_err(|e| format!("{e:?}"))?;
            let group = meter.coordinator(|| group(&description, &data)).map_err(|e| format!("{e:?}"))?;
            meter.store(32 + data.len());
            return Ok(World { description, data, group, signers, seeds: own });
        }
    }
    Err("no run passed the key check".into())
}
