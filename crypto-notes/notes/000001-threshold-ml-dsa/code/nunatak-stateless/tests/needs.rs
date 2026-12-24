//! What a caller has to provide: the depth of stack that the deepest calls reach, and the longest reply that a request
//! of one byte draws in key generation. Run with --release -- --nocapture to print the figures.
#![cfg(target_os = "linux")]
mod common;
#[allow(dead_code)]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::ext;
use nunatak_stateless::keys::{self, Keys};
use nunatak_stateless::party::Party;

#[test]
fn the_deepest_calls_fit_512_kib() {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::sign::keygen(mldsa::Set::MlDsa65, &[3; 32], &mut pk, &mut sk));
    let stored = keys::generate(&[5; 32]).unwrap().1[1].clone();
    let (key, secret) = ext::identity(&[7; 32]);
    let depths = [
        ("Keys::decode", left::left(|| drop(Keys::decode(&stored).unwrap())).depth),
        ("Party::decode", left::left(|| drop(Party::decode(&stored).unwrap())).depth),
        ("import", left::left(|| drop(keys::import(&sk, &[5; 32]).unwrap())).depth),
        ("generate", left::left(|| drop(keys::generate(&[5; 32]).unwrap())).depth),
        ("ext::sign", left::left(|| drop(ext::sign(&secret, &key, &[3; 64]).unwrap())).depth),
    ];
    for (call, depth) in depths {
        println!("stack of {call}: {} KiB", depth.div_ceil(1024));
        assert!(cfg!(debug_assertions) || depth < 512 << 10, "{call}: {depth}");
    }
}

#[test]
fn one_byte_draws_a_long_reply() {
    let (purpose, mut parties) = common::keygen_parties(Seeds::Fixed("needs"));
    common::run_keygen(&mut Meter::new(4), &purpose, &mut parties);
    let mut longest = 0;
    for (name, kind) in [("Start", 0u8), ("SignProof", 7), ("Marks", 14)] {
        let lengths: Vec<usize> =
            parties.iter_mut().map(|p| p.answer(&[kind]).map_or(0, |r| r.len())).collect();
        println!("reply to {name} after the run, in bytes, at parties 0 to 3: {lengths:?}");
        longest = longest.max(lengths.into_iter().max().unwrap());
    }
    assert_eq!(longest, 116_011);
}
