//! Digests of whole runs from fixed seeds, with their keys and signatures.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Vectors, stock};
use moulin_helped::committee::batch;
use moulin_majority::key_file;

fn runs(file: &str, mut world: run::World) {
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    let mut vectors = Vectors::open(
        path,
        "Runs of support/run.rs on the fixed seeds \"vectors\". Digests cover all messages of a session.",
    );
    let message = run::framed(b"", b"m");
    let meter = || Meter::new(17).with_transcript();
    let (first, second) = (world.committee(2, 1, 0, 3), world.committee(4, 3, 3, 10));
    let mut keygen = meter();
    let shared = world.keygen(&mut keygen, &first, 0).ok().unwrap();
    vectors.bytes("key generation, 2 of 3", &keygen.transcript());
    vectors.bytes("public key", shared.key.bytes());
    vectors.digest("share of party 1", &world.nodes[0].share.as_ref().unwrap().write());
    let mut reshare = meter();
    let moved = world.reshare(&mut reshare, &shared, 0, &[1, 3], &second, 3).ok().unwrap();
    vectors.bytes("resharing to 4 of 10", &reshare.transcript());
    let plain = batch(&shared, &[1, 2, 3], &[1, 3], 8, 0, 0).unwrap();
    let packed = batch(&moved, &Vec::from_iter(1..=10), &[2, 5, 9, 10], 8, 2, 7).unwrap();
    for (name, on, at, task) in [("plain", &shared, 0, plain), ("packed", &moved, 3, packed)] {
        let (mut offline, mut short, mut long) = (meter(), meter(), meter());
        let mut ready = world.prepare(&mut offline, on, at, &task).ok().unwrap();
        let left = ready.batch().left();
        let four = world.sign_short(&mut short, &mut ready, at, &task, &left[..4], &message).ok().unwrap();
        let six = world.sign_long(&mut long, &mut ready, at, &task, &left[4..], &message).ok().unwrap();
        vectors.bytes(&format!("{name} batch"), &offline.transcript());
        vectors.bytes(&format!("{name}, four rounds"), &short.transcript());
        vectors.bytes(&format!("{name}, six rounds"), &long.transcript());
        for (kind, signature) in [("four", &four[0]), ("six", &six[0])] {
            stock::assert_verifies(on.key.bytes(), b"", b"m", signature);
            vectors.bytes(&format!("{name}, signature on m after {kind} rounds"), signature);
        }
    }
    vectors.finish();
}

/// The form of the Lean model.
#[test]
fn vectors_of_whole_runs() {
    runs("runs.txt", run::World::unsealed(17, Seeds::Fixed("vectors")));
}

/// The key file of a moved key in six rounds, where party 2 helps, and in four.
#[test]
fn vectors_of_a_key_file() {
    let path = format!("{}/vectors/key-file.txt", env!("CARGO_MANIFEST_DIR"));
    let mut vectors =
        Vectors::open(path, "Key files in six rounds and in four, on the fixed seeds \"key file\".");
    let seeds = || Seeds::Fixed("key file");
    for (name, mut world) in
        [("unsealed", run::World::unsealed(6, seeds())), ("sealed", run::World::new(6, seeds()))]
    {
        let (meter, mut six) = (&mut Meter::new(6), Meter::new(6).with_transcript());
        let (first, second) = (world.committee(2, 1, 0, 3), world.committee(2, 1, 3, 3));
        let shared = world.keygen(meter, &first, 0).ok().unwrap();
        let moved = world.reshare(meter, &shared, 0, &[1, 3], &second, 3).ok().unwrap();
        let task = batch(&moved, &[1, 2, 3], &[1, 3], 8, 0, 0).unwrap();
        let mut ready = world.prepare(meter, &moved, 3, &task).ok().unwrap();
        let left = ready.batch().left();
        let signed = world.sign_file_long(&mut six, &mut ready, 3, &task, &left, &moved, &shared.name);
        let file = key_file::write(&moved, &shared.name, &signed.ok().unwrap()[0]);
        assert!(key_file::read_on(&file, second).is_some());
        vectors.bytes(&format!("{name}, six rounds"), &six.transcript());
        vectors.digest(&format!("{name}, key file"), &file);
        let mut ready = world.prepare(meter, &moved, 3, &task).ok().unwrap();
        let (left, mut four) = (ready.batch().left(), Meter::new(6).with_transcript());
        let signed = world.sign_file_short(&mut four, &mut ready, 3, &task, &left, &moved, &shared.name);
        let file = key_file::write(&moved, &shared.name, &signed.ok().unwrap()[0]);
        assert!(key_file::read_on(&file, moved.committee.clone()).is_some());
        vectors.bytes(&format!("{name}, four rounds"), &four.transcript());
        vectors.digest(&format!("{name}, key file after four rounds"), &file);
    }
    vectors.finish();
}

/// The default form, with the sealed layer.
#[test]
fn vectors_of_sealed_runs() {
    runs("sealed.txt", run::World::new(17, Seeds::Fixed("vectors")));
}

/// Other sizes: places outside the dealers, f below T - 1, a resharing from more than f + 1 parties, T above 2f + 1 and a
/// batch with no helper.
#[test]
fn vectors_of_other_sizes() {
    let path = format!("{}/vectors/wide.txt", env!("CARGO_MANIFEST_DIR"));
    let mut vectors = Vectors::open(path, "Runs at other sizes, on the fixed seeds \"wide\".");
    let (seeds, meter) = (|| Seeds::Fixed("wide"), || Meter::new(11).with_transcript());
    for (form, mut world) in
        [("unsealed", run::World::unsealed(11, seeds())), ("sealed", run::World::new(11, seeds()))]
    {
        let (first, second) = (world.committee(3, 1, 0, 6), world.committee(4, 1, 6, 5));
        let (mut keygen, mut reshare, message) = (meter(), meter(), run::framed(b"", b"m"));
        let shared = world.keygen(&mut keygen, &first, 0).ok().unwrap();
        vectors.bytes(&format!("{form}, key generation, 3 of 6"), &keygen.transcript());
        let moved = world.reshare(&mut reshare, &shared, 0, &[1, 2, 3, 5], &second, 6).ok().unwrap();
        vectors.bytes(&format!("{form}, resharing to 4 of 5"), &reshare.transcript());
        let plain = batch(&shared, &[1, 2, 4, 5, 6], &[2, 5, 6], 4, 0, 0).unwrap();
        let packed = batch(&shared, &[1, 2, 3, 4, 5, 6], &[3, 5, 6], 4, 2, 4).unwrap();
        let alone = batch(&moved, &[1, 2, 3, 5], &[1, 2, 3, 5], 4, 0, 0).unwrap();
        for (name, on, at, task) in
            [("plain", &shared, 0, plain), ("packed", &shared, 0, packed), ("no helper", &moved, 6, alone)]
        {
            let (mut offline, mut short, mut long) = (meter(), meter(), meter());
            let mut ready = world.prepare(&mut offline, on, at, &task).ok().unwrap();
            let left = ready.batch().left();
            let four =
                world.sign_short(&mut short, &mut ready, at, &task, &left[..2], &message).ok().unwrap();
            let six = world.sign_long(&mut long, &mut ready, at, &task, &left[2..], &message).ok().unwrap();
            vectors.bytes(&format!("{form}, {name} batch"), &offline.transcript());
            for (kind, run, signed) in [("four", short, four), ("six", long, six)] {
                signed.iter().for_each(|s| stock::assert_verifies(on.key.bytes(), b"", b"m", s));
                vectors.bytes(&format!("{form}, {name}, {kind} rounds"), &run.transcript());
                let first = signed.first().cloned().unwrap_or_default();
                vectors.digest(&format!("{form}, {name}, signature after {kind} rounds"), &first);
            }
        }
    }
    vectors.finish();
}
