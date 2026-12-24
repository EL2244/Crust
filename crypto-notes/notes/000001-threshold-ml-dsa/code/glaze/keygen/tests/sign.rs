//! A generated key signs on the centred row with the engine's coins.
#[allow(dead_code)]
mod common;

use common::glaze_run;
use glaze::centred;
use glaze_keygen::Alone;
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;

/// Any file is safe, so the test takes one that centres nothing, with a pass that was not run.
#[test]
fn five_of_seven_signs_on_the_centred_row_with_the_coins_of_the_engine() {
    let (mut meter, seeds, set) = (Meter::new(7), Seeds::Fixed("centred"), [0, 2, 4, 5, 6]);
    let made = common::passing(&mut meter, &common::list(&[1], &[]), seeds, &Alone);
    let (public, mut file) = (made.record.public(), vec![0; centred::FILE_BYTES]);
    // The first coefficient of the short vector v0, after the three tables.
    file[618_304] = 1;
    let kept = centred::Passed { row: 1, bd: centred::digest(&public.rho, &file), pd: [0; 64] };
    let installed = centred::install(&public, common::list_of(&made.record), 1, &file, Some(kept)).unwrap();
    let group = made.record.group(1, Some(installed)).unwrap();
    let mut signers = common::signers(&group, made.keys(1, &set, &Alone).unwrap());
    let pre = common::pool(&mut meter, &group, &mut signers, &set, 30, seeds, 0).unwrap();
    let sig = glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0);
    harness::stock::assert_verifies(&group.public().pk, &[], b"m", &sig.unwrap());
}

/// The expansion of the reference string counts at the members of the set, and not at the coordinator.
#[test]
fn the_expansion_counts_at_the_members_alone() {
    let mut meter = Meter::new(3);
    meter.begin(Phase::Offline);
    common::expanded(&mut meter, &[0, 2], |_| {
        std::hint::black_box((0..1u64 << 24).map(std::hint::black_box).sum::<u64>()) > 0
    });
    let x = meter.of(Phase::Offline);
    assert!(x.cpu[0] > 0.0 && x.cpu[1] == 0.0 && x.cpu[2] > 0.0 && x.coordinator_cpu == 0.0);
}
