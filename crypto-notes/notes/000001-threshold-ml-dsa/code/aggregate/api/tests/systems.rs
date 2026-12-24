//! Each pinned outer system accepts a new proof in the three builds of the verifier, on the signed message alone.
mod common;
use common::*;
use harness::vectors::Vectors;
use std::collections::BTreeSet;

/// Whether each build accepts the bytes: with vector kernels, with the carry-less product alone, and the default one.
type Verdicts = [bool; 3];

macro_rules! verdicts {
    ($form:ident, $run:ident $(, $depth:literal)?) => {
        |t: &Text, b: &[u8]| -> Verdicts {
            [
                verdicts!(aggregate_verify, $form, $run, t, b $(, $depth)?),
                verdicts!(clmul, $form, $run, t, b $(, $depth)?),
                verdicts!(portable, $form, $run, t, b $(, $depth)?),
            ]
        }
    };
    ($build:ident, $form:ident, $run:ident, $t:ident, $b:ident $(, $depth:literal)?) => {{
        let h = $build::$form::open(&$run.header, &$build::Id::trusted(&$run.id).unwrap()).unwrap();
        let m = $build::Message::new(&$t.ctx, &$t.body).unwrap();
        let all = $build::Need::AtLeast((SIGNERS as u64).try_into().unwrap());
        $build::$form::verify(&$build::$form::load_for(&h), &h, &m, $b, all $(, $depth)?).is_ok()
    }};
}
macro_rules! unregistered {
    ($build:ident, $keys:ident, $t:ident, $b:ident) => {{
        use $build::any_keys::{Key, Message, load, verify};
        let (keys, m): (Vec<_>, _) = (
            $keys.iter().map(|s| Key::new(&s.public_key()).unwrap()).collect(),
            Message::new(&$t.ctx, &$t.body).unwrap(),
        );
        verify(&load(), &keys.iter().map(|k| (k, &m)).collect::<Vec<_>>(), $b).is_ok()
    }};
}

const SIGNERS: usize = 24;
/// A count of keys in each class.
const LISTS: [usize; 3] = [40, 300, 1100];

#[test]
#[ignore = "takes about an hour of one core with vector instructions, and 7 to 9 GB"]
fn each_system_accepts_a_proof() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/systems.txt");
    let mut v =
        Vectors::open(path, "SHAKE256 digests of an aggregate under each system, by version and first byte.");
    let (mut seen, yes) = (BTreeSet::new(), text(b"yes"));
    let mut check = |version: &str, run: &Run, verdicts: &dyn Fn(&Text, &[u8]) -> Verdicts| {
        for bytes in &run.aggregates {
            let name = format!("{version}-c{}", bytes[0]);
            assert_eq!(
                (verdicts(&yes, bytes), verdicts(&text(b"no"), bytes)),
                ([true; 3], [false; 3]),
                "{name}"
            );
            v.digest(&name, bytes);
            assert!(seen.insert(name))
        }
    };
    for n in LISTS {
        let (keys, body) = (signers(7, n), |_| yes.clone());
        // All signers lie in the first shard of each form.
        let cut = |proofs: usize| groups(&indices(SIGNERS, n.min(1000)), n, SIGNERS / proofs);
        for proofs in [1, 4] {
            let run = run_two_layer(&keys, &cut(proofs), &body);
            check("7d", &run, &verdicts!(two_layer, run));
            let run = run_ring(&keys, &cut(proofs), &body);
            check("77", &run, &verdicts!(ring, run))
        }
        // Four wraps are joined in pairs for the systems on two middle proofs, so that a join runs in each class.
        for (proofs, left) in [(1, 1), (4, 2), (4, 4)] {
            let run = run_tree(&keys, &cut(proofs), &yes, left);
            check("6f", &run, &verdicts!(tree, run, 8))
        }
        if n <= 1024 {
            let run = run_level3(&keys, &cut(1)[0], &yes);
            check("6b", &run, &verdicts!(level3, run))
        }
    }
    let keys = signers(7, SIGNERS);
    for (nu, proofs) in [(6, 1), (8, 1), (8, 4), (10, 1), (10, 4)] {
        check("79", &run_any(&keys, nu, proofs, |_| yes.clone()), &|t, b| {
            [
                unregistered!(aggregate_verify, keys, t, b),
                unregistered!(clmul, keys, t, b),
                unregistered!(portable, keys, t, b),
            ]
        })
    }
    let listed = include_str!("../levels.txt").lines().filter_map(|l| l.split_once(" framed "));
    let listed: BTreeSet<_> = listed.filter(|l| !l.0.starts_with('#')).map(|l| l.0.to_string()).collect();
    assert_eq!((seen.len(), &seen), (56, &listed));
    v.finish()
}
