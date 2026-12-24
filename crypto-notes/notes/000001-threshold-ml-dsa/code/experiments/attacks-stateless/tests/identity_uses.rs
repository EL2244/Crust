//! An identity key that its host also offers to another program. One signature on 64 bytes that the corrupt party 3
//! picks, after key generation has ended (specification, section 14.1).
#[path = "../../../nunatak-stateless/tests/by_hand/mod.rs"]
mod by_hand;
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod identity_world;

use attacks_stateless::{report, roomy};
use by_hand::*;
use identity_world::{CONTEXT, World, forward, open};
use mldsa::Set;
use mldsa::sign::SigningKey;

#[test]
fn one_signature_of_another_program() {
    roomy(|| {
        for (how, built) in [
            ("a context that the asker picks", "forwarded true, group's key true"),
            ("a value of mu from outside", "forwarded true, group's key true"),
            ("a fixed context of its own", "forwarded false, group's key false"),
        ] {
            let mut w = World::new(0, 2);
            let group = w.finish().pk;
            let mut hello = Hello { from: 1, draw: 1, keys: Default::default(), sig: vec![0; 3309] };
            for i in [0, 2, 3] {
                hello.keys[i] = ext::kem_public(&[i as u8 + 1; 64]);
            }
            let body = [&[1][..], &hello.keys[0], &hello.keys[2], &hello.keys[3]].concat();
            let digest = seeds::statement(&w.pi, 1, b"hello", &body);
            let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
            assert!(mldsa::keygen(Set::MlDsa65, w.s.secrets[1][..].try_into().unwrap(), &mut pk, &mut sk));
            let key = SigningKey::expand(Set::MlDsa65, &sk).unwrap();
            assert!(match how {
                "a context that the asker picks" => key.sign(CONTEXT, &digest, &[5; 32], &mut hello.sig),
                "a value of mu from outside" => {
                    let mu = mldsa::hash::mu(&key.tr(), CONTEXT, &digest).unwrap();
                    key.sign_mu(&mu, &[5; 32], &mut hello.sig)
                }
                _ => key.sign(b"another program", &digest, &[5; 32], &mut hello.sig),
            });
            let f = forward(&mut w.parties[0], &w.list, &hello);
            let won = f.as_ref().is_some_and(|f| {
                w.forges_with(&open(&w.pi, &[1; 64], b"forward", 0, &f.list, &f.item), &group)
            });
            report(how, &format!("forwarded {}, group's key {won}", f.is_some()), built);
        }
    })
}
