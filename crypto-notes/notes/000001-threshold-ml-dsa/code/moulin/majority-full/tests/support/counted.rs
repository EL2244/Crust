//! The run that the benchmark counts, and its rows.
use harness::Phase::{Offline, Online};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use moulin_majority_full::signer::*;

use crate::support::{Group, Honest, assert_verifies, batch_bytes, seeded};

pub struct Counted {
    pub meter: Meter,
    /// The signature by which the new key certifies its report, with the round of reports before it.
    pub certificate: Meter,
    /// The bytes of the busiest party and the path, from the new key over its certificate to the first signature.
    first: [(f64, u64); 2],
    /// The count of attempts of a batch.
    pub made: u8,
}

/// One run from a new key: its certificate, whole batches, each used up, and one resharing to a committee of the
/// same shape. Each signature has a message of its own, which the signers approve online. Bytes and rounds follow
/// from the seeds.
pub fn run(
    (t, n): (u8, u8),
    packed: bool,
    (attempts, parallel, batches): (u8, usize, usize),
    seeds: Seeds,
) -> Counted {
    let (mut group, mut meter) = (Group::seeded(t, n, seeds, "old"), Meter::new(2 * n as usize));
    let mut plan = Plan::new(n as usize, t as usize, attempts as usize).expect("3 <= t <= n <= 128");
    let pick = plan.pick(&Vec::from_iter(1..=n)).unwrap();
    let (parties, packing) = match plan.widen(&pick) {
        (parties, k, w) if packed => (parties, Some([k as u8, w as u8])),
        _ => (pick.parties, None),
    };
    let (reports, mut certificate) = (group.reported(&mut meter), Meter::new(n as usize));
    certificate.restart(Offline);
    let random = |i| seeded(seeds, "old/certify".into(), i);
    let key = group.certify_on(&mut certificate, random, &reports, None, (&parties, packing));
    certificate.signed();
    let (mut done, mut signed, mut approved, mut first) = (0, 0, None, None);
    while done < batches || signed == 0 {
        let mut batch = group.preprocess(&mut meter, &key, &parties, attempts, packing, &mut Honest).unwrap();
        while batch.attempts_left() > 0 {
            let text = format!("text {signed:04}");
            let message = Message::new(b"", text.as_bytes()).unwrap();
            if approved.as_ref() != Some(&text) {
                group.approve_on(&mut meter, &key, batch.parties(), &message);
            }
            let made = parallel.min(batch.attempts_left());
            let signatures = group.sign(&mut meter, &mut batch, made, &message, &mut Honest).unwrap();
            meter.attempts(made as u64, signatures.len() as u64);
            if let Some(signature) = signatures.first() {
                assert_verifies(&key, b"", text.as_bytes(), signature);
                meter.signed();
                signed += 1;
                let both = [&certificate, &meter].map(|meter| [meter.of(Offline), meter.of(Online)]);
                let sent = |i: usize| both.as_flattened().iter().map(|tally| tally.sent[i]).sum::<u64>();
                let path = both.as_flattened().iter().map(|tally| tally.wall).sum::<f64>();
                first.get_or_insert([((0..n as usize).map(sent).max().unwrap() as f64, 1), (path, 1)]);
            }
            approved = Some(text);
        }
        group.drop_batch();
        done += 1;
    }
    // An approval reads the key file, which holds the committee a second time, and the three values that it kept.
    let kept = key.to_stored().len() + size_of::<Kept>();
    meter.store(group.lasting_bytes() + kept + batch_bytes(group.made as usize));
    let mut new = group.seeded_later(t, n, seeds, "new");
    group.reshare(&mut meter, &key, &Vec::from_iter(1..=t), &mut new, &mut Honest).unwrap();
    Counted { meter, certificate, first: first.expect("a signature"), made: group.made }
}

/// The rows of the harness, where a first signature also holds the certificate, which has rows of its own too.
pub fn rows(design: &str, setting: &Setting, runs: Vec<Counted>) -> Vec<Row> {
    let first = |k: usize| Vec::from_iter(runs.iter().map(|run| run.first[k]));
    let rounds = |run: &Counted| run.certificate.of(Offline).rounds + run.certificate.of(Online).rounds;
    let rounds = Vec::from_iter(runs.iter().map(|run| (rounds(run) as f64, 1)));
    let mut rows = vec![
        Row::mean(design, setting, "bytes-first", "B", &first(0)),
        Row::median(design, setting, "wall-first", &first(1)),
        Row::mean(design, setting, "rounds-certificate", "count", &rounds),
    ];
    let (meters, certificates): (Vec<_>, Vec<_>) =
        runs.into_iter().map(|run| (run.meter, run.certificate)).unzip();
    rows.extend(
        bench::rows(design, setting, &meters).into_iter().filter(|row| !row.what.ends_with("-first")),
    );
    let times = ["cpu-party", "cpu-coordinator", "wall"];
    for row in bench::rows(design, setting, &certificates) {
        if let Some(what) =
            row.what.strip_suffix("-later").or(times.into_iter().find(|&what| what == row.what))
        {
            rows.push(Row { what: format!("{what}-certificate"), ..row.clone() });
        }
    }
    rows
}
