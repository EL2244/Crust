//! A file that this crate makes passes the public test, and eight signers sign with it.
mod common;
use harness::seed::Seeds;

#[test]
fn a_made_file_passes_and_signs() {
    let (key, mut basis, _) = common::make_and_sign(Seeds::Fixed("glaze-centred/made"));
    // The file of another matrix fails the test.
    assert!(key.group(17, Some((common::glaze_run::REDUCED, None))).is_err());
    // A caller that refuses each file is offered twelve different ones.
    let mut offered = std::collections::HashSet::new();
    let made = basis.file(&[1; 32], &common::Threads(8), |bytes| !offered.insert(bytes.to_vec()));
    assert!(made.is_none() && offered.len() == 12);
    // They share the bytes that read the rows alone. One more stage moves these and keeps (T1) to (T3).
    let mut heads: std::collections::HashSet<_> = offered.iter().map(|file| &file[..1 << 16]).collect();
    assert!(basis.serves() && basis.more(&common::Threads(8)) && basis.serves());
    let next = basis.file(&[1; 32], &common::Threads(8), |_| true).expect("a file");
    assert!(heads.len() == 1 && heads.insert(&next[..1 << 16]));
}

/// A start under a seed reaches (T1) to (T3), one more stage keeps them, and a file on it passes the public test.
#[test]
#[ignore = "some minutes"]
fn a_start_under_a_seed_serves() {
    let deal = |s| common::glaze_run::Listed::deal_from(&[17], &[s; 32], &[], 1).ok();
    let (key, threads) = ((0..8).find_map(deal).expect("a key"), common::Threads(8));
    let file = |seed| {
        let mut basis = glaze_centred::Basis::begin(&key.public(), &[seed; 32], &threads);
        assert!(basis.serves() || (0..4).any(|_| basis.more(&threads)));
        assert!(basis.more(&threads));
        basis
            .file(&[0; 32], &threads, |bytes| key.group(17, Some((bytes, None))).is_ok())
            .expect("a file passes")
    };
    assert!(file(1) != file(2));
}
