//! Nunatak on cores: an owner's string on a wrong link, among four holders with f = 1. Holder 3 cheats.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{OWNER, SetUp, strings};
use attacks_nunatak::ring::{plus, scaled};
use attacks_nunatak::{judge, report};
use mldsa::ring;
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::{fq, hash};

/// The vectors of a string.
fn read(string: &[u8]) -> Share {
    let (head, vectors) = (&string[..GROUP_BYTES + 1], &string[GROUP_BYTES + 65..string.len() - 64]);
    Share::decode(&[head, &[0; 32], vectors, &[0; 129]].concat()).unwrap()
}

/// The string of holder 2 goes to the cheater, and a retry sends it its own. With a new split after the fault the two
/// strings lie on no common line.
#[test]
fn a_wrong_link_and_a_retry() {
    let p = Profile::row(Form::Coarse, 1, 4, 3).unwrap();
    let up = SetUp::new(&p, "links");
    let (pk, dealt) = strings(&p, &up, "links");
    let (mut sk, mut same) = (vec![0; 4032], vec![0; 1952]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &harness::seed::fixed("links", 1), &mut same, &mut sk));
    let (terms, name) = (&up.terms, &up.keys[0].name);
    let again = nunatak_cores::import::split(
        &p,
        terms,
        (&up.kems, &OWNER, name),
        &nunatak_cores::import::keep(&sk),
        &hash::digest("again", &[]),
    );
    let from = |second: &[u8]| {
        let point = |j: usize, string: &[u8]| {
            let mut s1 = read(string).opened().0.to_vec();
            s1.iter_mut().for_each(ring::intt);
            scaled(s1.as_flattened(), fq::lagrange(0b1100, j))
        };
        judge::key(&pk, Some(&plus(&point(2, &dealt[2]), &point(3, second))))
    };
    let outcome = format!("a retry: {}; a new split: {}", from(&dealt[3]), from(&again.unwrap()[3]));
    report("a string on a wrong link", &outcome, "a retry: key; a new split: no key");
}
