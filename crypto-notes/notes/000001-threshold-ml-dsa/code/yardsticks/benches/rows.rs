//! Benchmark rows of the yardsticks.

#[path = "../tests/common/mod.rs"]
mod common;

use common::Output;
use fips204::traits::{KeyGen, SerDes, Signer as _};
use harness::seed::{self, Seeds};
use harness::stock::{self, Set};
use harness::{Meter, Phase, Row, Setting, bench};
use yardsticks::bls::{self, MinPk, MinSig, Registry, Sums};
use yardsticks::list;

/// Cells for certificates over many keys, as in the bench of the aggregate.
const LARGE: [(usize, usize); 4] = [(171, 256), (683, 1024), (4032, 4032), (10923, 16128)];

/// Repeats a run on fresh meters, and returns them with the last output. Each cell makes 50 signatures or
/// more.
fn repeat<T>(n: usize, run: impl Fn(&mut Meter, u64, Seeds) -> T) -> (Vec<Meter>, T) {
    let (repeats, signatures) = match (bench::quick(), n) {
        (true, _) => (1, 2),
        (false, ..=100) => (7, 50),
        (false, _) => (2, 25),
    };
    runs(n, repeats, signatures, run)
}

/// The same with the counts given.
fn runs<T>(
    n: usize,
    repeats: u64,
    signatures: u64,
    run: impl Fn(&mut Meter, u64, Seeds) -> T,
) -> (Vec<Meter>, T) {
    let mut meters = Vec::new();
    let mut last = None;
    for i in 0..repeats {
        let mut meter = Meter::new(n);
        last = Some(run(&mut meter, signatures, Seeds::Run(i)));
        meters.push(meter);
    }
    (meters, last.expect("one repeat or more"))
}

/// Prints the rows of one setting. Above 100 parties the busiest party is the slowest of hundreds that do
/// equal work, which shows the noise of the machine, so there the mean over parties is printed instead.
fn report(design: &str, setting: &Setting, meters: &[Meter], signers: usize) {
    let many = meters[0].of(Phase::Keygen).cpu.len() > 100;
    for row in bench::rows(design, setting, meters) {
        if !many || !row.what.starts_with("cpu-party") {
            row.print();
        }
    }
    if many {
        let mean = |phase: Phase, parties: usize, divisor: fn(&Meter) -> u64| -> Vec<(f64, u64)> {
            let total = |m: &Meter| m.of(phase).cpu[..parties].iter().sum::<f64>() / parties as f64;
            meters.iter().map(|m| (total(m), divisor(m))).collect()
        };
        let keygen =
            mean(Phase::Keygen, meters[0].of(Phase::Keygen).cpu.len(), |m| m.of(Phase::Keygen).begun);
        Row::median(design, setting, "cpu-party-mean-keygen", &keygen).print();
        Row::median(
            design,
            setting,
            "cpu-party-mean",
            &mean(Phase::Online, signers, |m| m.of(Phase::Online).begun),
        )
        .print();
    }
}

/// Prints the rows of a run, those on key generation under a setting of their own.
fn report_apart(design: &str, signing: &Setting, keygen: &Setting, meters: &[Meter]) {
    for row in bench::rows(design, signing, meters) {
        let setting = if row.what.ends_with("-keygen") { keygen } else { signing };
        Row { setting: setting.clone(), ..row }.print();
    }
}

/// What a verifier reads for one message, and with the keys (and what admits them) for a first one.
fn sizes(design: &str, setting: &Setting, output: &Output, admission: usize) {
    let keys: usize = output.keys.iter().map(Vec::len).sum();
    Row::exact(design, setting, "verify-bytes", output.signature.len(), "B").print();
    Row::exact(design, setting, "verify-bytes-first", output.signature.len() + keys + admission, "B").print();
}

/// The median over a few samples of a slow call, each timed once.
fn sampled(design: &str, setting: &Setting, what: &str, count: usize, mut call: impl FnMut()) -> Row {
    let mut samples = Vec::new();
    for _ in 0..count {
        let start = std::time::Instant::now();
        call();
        samples.push((start.elapsed().as_secs_f64(), 1));
    }
    Row::median(design, setting, what, &samples)
}

fn frost(t: usize, n: usize) {
    // The key generation has the shape of ChillDKG, and its rows belong to this design.
    let setting = Setting::new(t, n, t - 1).with_text("suite", "ed25519");
    let (meters, out) = repeat(n, |m, count, seeds| common::frost(m, t, n, count, seeds).unwrap());
    // Each signer holds one commitment ahead of the message, and the rows on signing say so.
    let stocked = setting.clone().with("stock", 1);
    report_apart("frost", &stocked, &setting, &meters);
    sizes("frost", &setting, &out, 0);
    // Each signature passed ed25519-dalek's strict check in the run. The time is that of its ordinary
    // check, which has no cofactor; RFC 9591, 6.1 asks for the cofactored equation, which follows from it.
    let verify = || {
        let key = ed25519_dalek::VerifyingKey::try_from(&out.keys[0][..]).unwrap();
        let signature = ed25519_dalek::Signature::from_slice(&out.signature).unwrap();
        ed25519_dalek::Verifier::verify(&key, &out.message, &signature).unwrap()
    };
    Row::time("frost", &setting.with_text("verifier", "ed25519-dalek"), "verify-time", verify).print();
}

fn bls_threshold<V: Sums>(variant: &str, t: usize, n: usize) {
    let setting = Setting::new(t, n, t - 1).with_text("variant", variant);
    // A scattered quorum, since the first places make the recovery cheap. At 2 of 3 it is the first two.
    let mut signers: Vec<usize> = (0..n).collect();
    signers.sort_by_key(|i| (*i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    signers.truncate(t);
    signers.sort();
    let (meters, out) = repeat(n, |m, count, seeds| {
        common::bls_threshold_by::<V>(m, signers.clone(), n, count, seeds).unwrap()
    });
    // The key generation bears N - T corrupt parties, and its rows say so.
    let ceremony = Setting::new(t, n, n - t).with_text("variant", variant);
    report_apart("bls-threshold", &setting, &ceremony, &meters);
    sizes("bls-threshold", &setting, &out, 0);
    let verify = || bls::verify::<V>(&out.keys[0], &out.message, &out.signature).unwrap();
    Row::time("bls-threshold", &setting, "verify-time", verify).print();
}

fn bls_aggregate<V: Sums>(variant: &str, t: usize, n: usize) {
    let setting = Setting::new(t, n, t - 1).with_text("variant", variant);
    let (meters, (out, registrations)) =
        repeat(n, |m, count, seeds| common::bls_aggregate::<V>(m, t, n, count, seeds).unwrap());
    report("bls-aggregate", &setting, &meters, t);
    // A verifier of a first certificate reads each key with its proof of possession, and checks them.
    let proofs: usize = registrations.iter().map(|(_, proof)| proof.len()).sum();
    sizes("bls-aggregate", &setting, &out, proofs);
    let verify = || bls::verify_certificate::<V>(&out.keys, t, &out.message, &out.signature).unwrap();
    Row::time("bls-aggregate", &setting, "verify-time", verify).print();
    let first = || {
        let registry = Registry::<V>::new(&registrations, &seed::fixed("batch", 0)).unwrap();
        registry.verify(t, &out.message, &out.signature).unwrap();
    };
    let count = if bench::quick() || n > 100 { 3 } else { 31 };
    sampled("bls-aggregate", &setting, "verify-time-first", count, first).print();
    let registry = Registry::<V>::new(&registrations, &seed::fixed("batch", 0)).unwrap();
    let cached = setting.with_text("keys", "cached");
    let verify = || registry.verify(t, &out.message, &out.signature).unwrap();
    Row::time("bls-aggregate", &cached, "verify-time", verify).print();
}

/// One message for each signer. The verifier holds the pairs of a signer and its message, so it reads no
/// bitmap. A check takes seconds above 1,024 parties, and there the rows rest on few aggregates.
fn bls_each<V: Sums>(variant: &str, t: usize, n: usize) {
    let setting = Setting::new(t, n, t - 1).with_text("variant", variant);
    let (decoded, cached) = (setting.clone(), setting.with_text("keys", "cached"));
    let (decoded, cached) = (decoded.with_text("messages", "each"), cached.with_text("messages", "each"));
    let (repeats, aggregates) = match (bench::quick(), n) {
        (true, _) => (1, 2),
        (false, ..=1024) => (5, 10),
        (false, _) => (3, 1),
    };
    let (meters, (out, registry)) =
        runs(n, repeats, aggregates, |m, count, seeds| common::bls_each::<V>(m, t, n, count, seeds).unwrap());
    let rows = bench::rows("bls-aggregate", &decoded, &meters);
    rows.iter().filter(|row| row.what == "cpu-coordinator").for_each(Row::print);
    Row::exact("bls-aggregate", &decoded, "verify-bytes", out.signature.len(), "B").print();
    let messages = common::messages(&out.message, t);
    let (by_key, by_id) = (common::by_key(&out.keys, &messages), common::by_id(&messages));
    let time = |setting, verify: &dyn Fn()| match n {
        ..=1024 => Row::time("bls-aggregate", setting, "verify-time", verify).print(),
        _ => sampled("bls-aggregate", setting, "verify-time", 5, verify).print(),
    };
    time(&decoded, &|| bls::aggregate_verify::<V>(&by_key, &out.signature).unwrap());
    time(&cached, &|| registry.verify_each(&by_id, &out.signature).unwrap());
}

fn list(t: usize, n: usize) {
    let setting = Setting::new(t, n, t - 1).with_text("library", "aws-lc");
    let (meters, out) = repeat(n, |m, count, seeds| common::list(m, t, n, count, seeds).unwrap());
    report("list-certificate", &setting, &meters, t);
    sizes("list-certificate", &setting, &out, 0);
    let verify = || list::verify(&out.keys, t, &out.message, &out.signature).unwrap();
    Row::time("list-certificate", &setting, "verify-time", verify).print();
    // A verifier that keeps the signers' keys expanded, in the portable library under the constructions.
    let keys: Vec<mldsa::PublicKey> =
        out.keys.iter().map(|key| mldsa::PublicKey::expand(mldsa::Set::MlDsa65, key).unwrap()).collect();
    let signatures = &out.signature[n.div_ceil(8)..];
    let verify = || {
        for (key, signature) in keys.iter().zip(signatures.chunks(list::SIGNATURE_BYTES)) {
            assert!(key.verify(b"", &out.message, signature));
        }
    };
    let cached = Setting::new(t, n, t - 1).with_text("library", "mldsa").with_text("keys", "cached");
    Row::time("list-certificate", &cached, "verify-time", verify).print();
}

/// One signer. Signing time depends on the number of attempts, so it is taken over batches of 256
/// messages, as processor time of the signing thread.
fn single(
    library: &str,
    mode: &str,
    key: &[u8],
    sign: impl Fn(&[u8]) -> Vec<u8> + Sync,
    verify: impl Fn(&[u8], &[u8]) -> bool,
) {
    let setting = Setting::new(1, 1, 0).with_text("library", library).with_text("mode", mode);
    let mut meter = Meter::new(1);
    meter.begin(Phase::Online);
    let mut samples = Vec::new();
    for batch in 0..if bench::quick() { 1 } else { 31 } {
        let before = meter.of(Phase::Online).cpu[0];
        meter.local(&[0], &mut [()], |_, _| {
            for i in 0..256u64 {
                std::hint::black_box(sign(&(256 * batch + i).to_le_bytes()));
            }
        });
        samples.push((meter.of(Phase::Online).cpu[0] - before, 256));
    }
    Row::median("mldsa", &setting, "cpu-party", &samples).print();
    let signature = sign(b"message");
    stock::assert_verifies(key, b"", b"message", &signature);
    Row::time("mldsa", &setting, "verify-time", || assert!(verify(b"message", &signature))).print();
    Row::exact("mldsa", &setting, "verify-bytes", signature.len(), "B").print();
    Row::exact("mldsa", &setting, "verify-bytes-first", signature.len() + key.len(), "B").print();
}

fn main() {
    let seed = seed::fixed("mldsa", 0);
    let assembly = list::Signer::new(&seed).unwrap();
    let key = assembly.public();
    single(
        "aws-lc",
        "hedged",
        &key,
        |m| assembly.sign(m).unwrap(),
        |m, s| list::verify_one(&key, m, s).is_ok(),
    );

    let portable = stock::Signer::from_seed(Set::MlDsa65, &seed);
    let sign = |m: &[u8]| portable.sign(b"", m);
    single("ml-dsa", "deterministic", &key, sign, |m, s| stock::ml_dsa(&key, b"", m, s));

    let (_, private) = fips204::ml_dsa_65::KG::keygen_from_seed(&seed);
    let sign = |m: &[u8]| private.try_sign_with_seed(&[0; 32], m, b"").unwrap().to_vec();
    single("fips204", "deterministic", &key, sign, |m, s| stock::fips204(&key, b"", m, s));
    assert_eq!(fips204::ml_dsa_65::KG::keygen_from_seed(&seed).0.into_bytes().to_vec(), key);

    let set = mldsa::Set::MlDsa65;
    let (mut public, mut secret) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &seed, &mut public, &mut secret) && public == key);
    let ours = mldsa::SigningKey::expand(set, &secret).unwrap();
    let sign = |m: &[u8]| {
        let mut signature = vec![0; set.sig_len()];
        assert!(ours.sign(b"", m, &[0; 32], &mut signature));
        signature
    };
    single("mldsa", "deterministic", &key, sign, |m, s| mldsa::verify(set, &key, b"", m, s));

    for (t, n) in bench::cells(&bench::CELLS) {
        frost(t, n);
        bls_threshold::<MinSig>("min-sig", t, n);
        bls_threshold::<MinPk>("min-pk", t, n);
    }
    for (t, n) in bench::cells(&[&bench::CELLS[..], &LARGE[..]].concat()) {
        bls_aggregate::<MinSig>("min-sig", t, n);
        bls_aggregate::<MinPk>("min-pk", t, n);
        bls_each::<MinSig>("min-sig", t, n);
        bls_each::<MinPk>("min-pk", t, n);
        list(t, n);
    }
}
