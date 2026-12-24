//! A line of the purpose that was left blank. An ML-DSA key with t1 = 0 takes signatures from anyone, so the corrupt
//! party 3 also speaks for place 1 (specification, section 14.1).
#[path = "../../../nunatak-stateless/tests/by_hand/mod.rs"]
mod by_hand;
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod identity_world;

use attacks_stateless::{report, roomy};
use by_hand::*;
use common::named;
use identity_world::{World, deal};

/// The run among parties 0, 2 and 3 on a purpose with this key at place 1, and then a hello in the name of place 1.
fn play(key: Vec<u8>) -> String {
    let mut s = Setup::new();
    let stand_in = s.fresh(1);
    s.purpose.identities[1] = key;
    let start = |i: usize| Party::new(i, &s.purpose, &s.secrets[i], &[i as u8 + 61; 32]).map(named);
    let (Ok(a), Ok(b), Ok(c)) = (start(0), start(2), start(3)) else { return "purpose refused".into() };
    let mut parties = vec![a, stand_in, b, c];
    s.sigmas = vec![[0; 64], [0; 64], [0; 64], parties[3].disk().sigma];
    let hellos = [0, 2, 3].map(|i| match ask(&mut parties[i], &Request::Start) {
        Ok(Reply::Hello(h)) => h,
        _ => panic!("a hello"),
    });
    for i in [0, 2, 3] {
        s.dealings[i] = deal(&mut parties[i], &hellos).expect("a dealing");
    }
    let mut w = World { list: s.list(0, 2), pi: s.purpose.digest(), s, parties };
    let pk = w.finish_among([0, 2, 3]).pk;
    format!("group's key {}", w.takes_over(&[[0; 256]; 5], &pk))
}

#[test]
fn a_blank_identity_key() {
    roomy(|| {
        let seeded = [vec![9; 32], vec![0; 1920]].concat();
        for (name, key, built) in [
            ("1952 bytes of zeros", vec![0; 1952], "purpose refused"),
            ("1952 bytes of 255", vec![255; 1952], "purpose refused"),
            ("a seed of the matrix before zeros", seeded, "purpose refused"),
            ("the key of an absent party", ext::identity(&[99; 32]).0, "group's key false"),
        ] {
            report(name, &play(key), built);
        }
    })
}
