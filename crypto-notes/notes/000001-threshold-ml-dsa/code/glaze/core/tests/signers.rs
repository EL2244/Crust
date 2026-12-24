//! Signer sets larger than T (ideas/test-hidden/glaze-more-signers.md): keys with group estimates from rime-wider's big keys, whose
//! rests are fitted to each set's size, signed through the coordinator with real proofs by T' > T parties. The key check
//! runs on every party of every set of each size from T to N, as key generation does.
#[allow(dead_code)]
mod common;
use glaze::params;
use glaze::params::Format;
use glaze::session::Signer;
use harness::meter::Meter;
use harness::seed::Seeds;

fn run(format: Format, signers: usize, cells: u32) {
    let widths = if format == Format::MlDsa87 { params::WIDTHS_RIME_87 } else { params::WIDTHS_65 };
    let rows: Vec<params::Row> =
        (5..8).filter_map(|s| params::find(format, 5, 7, s, widths, cells)).collect();
    assert_eq!(rows.len(), 3, "rows for 5, 6 and 7 signers");
    let row = params::find(format, 5, 7, signers, widths, cells).expect("a row");
    let set: Vec<usize> = (0..signers).collect();
    let mut last = String::new();
    for seed in 0..4u8 {
        match common::check_every_set(&rows, 70 + seed, 4).and_then(|()| common::big_key(row, 70 + seed, 4)) {
            Ok((group, keys)) => {
                assert_eq!(keys.len(), signers);
                let mut all: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
                let mut meter = Meter::new(signers);
                let seeds = Seeds::Fixed("glaze/signers");
                let pre = common::prepare(&mut meter, &group, &mut all, &set, 8, seeds, 0).expect("pool");
                let mut next = 0;
                let msg = b"more signers than the threshold";
                let sig = common::sign(&mut meter, &group, &mut all, &set, &pre, &mut next, msg, seeds, 0)
                    .expect("signed");
                meter.signed_stock(&group.public().pk, &[], msg, &sig);
                return;
            }
            Err(e) => last = e,
        }
    }
    panic!("no key passed its check: {last}");
}

#[test]
fn seven_signers_at_five_of_seven_on_ml_dsa_87() {
    run(Format::MlDsa87, 7, 11);
}

#[test]
fn six_signers_at_five_of_seven_on_ml_dsa_65() {
    run(Format::MlDsa65, 6, 11);
}
