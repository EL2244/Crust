//! Key generation of version 3 through the meter, and signing on its stores.
use glaze::centred::FILE_BYTES;
use glaze_groups::class::Class;
use glaze_groups::store::{Record, Store};
use glaze_keygen::run::groups::{self, KeyGen, Next, Relay};
use glaze_keygen::{Abort, Workers, store};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};

#[allow(dead_code)]
#[path = "../../../groups/tests/common/mod.rs"]
pub mod steps;

/// What a run leaves: the key as a verifier reads it, the stores, the public strings and the string of party 1.
pub struct Made {
    pub record: Record,
    pub stores: Vec<Store>,
    pub description: Vec<u8>,
    pub strings: [Vec<u8>; 2],
    pub disk: zeroize::Zeroizing<Vec<u8>>,
}

/// The lasting seeds and the description.
pub fn enrolled(class: &Class, seeds: Seeds) -> (Vec<[u8; 64]>, Vec<u8>) {
    let own: Vec<[u8; 64]> = (0..class.n()).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(store::enrol).collect();
    (own, groups::describe(class.list(), &keys).expect("a description"))
}

/// One run. It notes what a party keeps on disk.
pub fn generate(
    meter: &mut Meter,
    class: &Class,
    seeds: Seeds,
    run: u64,
    workers: &dyn Workers,
) -> Result<Made, String> {
    let (own, description) = enrolled(class, seeds);
    let (text, everyone) = (|e| format!("{e:?}"), (0..own.len()).collect::<Vec<_>>());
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
    let step = |_, k: KeyGen, m: &[u8]| match k.reply(m, workers)? {
        Next::Certify { record, stored, message } => {
            Ok(((groups::name(&description, &record)?, store::kid(&record), stored), message))
        }
        Next::Send(..) => Err(Abort::Refused),
    };
    let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), step);
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let mut replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    let bytes = meter.coordinator(|| relay.record()).map_err(text)?;
    let (name, kid, disk) = (disks[0].0, disks[0].1, disks[1].2.clone());
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, kid, stored), m| {
        groups::load(&description, (&kid, i), &stored, m)
    });
    let (stores, certificate) = (all(done).map_err(silent)?, replies.swap_remove(0));
    let record = groups::verify(&description, &kid, &bytes, &certificate).map_err(text)?;
    assert!(
        stores.iter().all(|s| s.record().bytes() == record.bytes() && s.group() == name),
        "all certified one key"
    );
    meter.store(description.len() + certificate.len() + disk.len());
    Ok(Made { record, stores, description, strings: [bytes, certificate], disk })
}

/// The first of some runs that passes its key check.
pub fn passing(meter: &mut Meter, class: &Class, seeds: Seeds, workers: &dyn Workers) -> Made {
    (0..4).find_map(|run| generate(meter, class, seeds, run, workers).ok()).expect("a key passes its check")
}

/// A signature on dealt coins that pass the window at once, under a file that centres nothing, in blocks of two.
pub fn sign(stores: &[Store], row: u8, set: &[usize], blocks: usize, seeds: Seeds) -> Option<Vec<u8>> {
    let (record, mut file) = (stores[0].record(), vec![0; FILE_BYTES]);
    file[618_304] = 1;
    let kept = steps::assumed(record, row, &file);
    let mut group = record.group(row, &file, Some(kept)).ok()?.0;
    group.row.core.per_block = 2;
    let (group, keys) = (std::sync::Arc::new(group), steps::keys(stores, row, set));
    let (change, coins) = (steps::run::into_window(&group), seeds.get("coins", 0, 0));
    let (ready, pool) = glaze_joined::pool::dealt(&group, &keys, blocks, &coins, &change).ok()?;
    let (mut signers, mut counts) = (steps::seated(&group, keys, ready), Default::default());
    let mut meter = Meter::new(record.class().n());
    let sig =
        steps::run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", seeds, &mut counts).ok()?;
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
    Some(sig)
}
