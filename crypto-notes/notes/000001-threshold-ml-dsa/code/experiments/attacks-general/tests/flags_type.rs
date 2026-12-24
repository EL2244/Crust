//! A type that lets a state be copied, in Nilas (crate nilas) with two signers of three.
//! Reveal takes a nonce by value, and the type has no Clone, so a nonce meets one request. A loop over places cannot move
//! a value out of a list, which tempts an edit to derive Clone. In the variant the nonce and its parts have it.
//! The hosts of both honest signers keep a copy of a nonce if the compiler lets them, and serve a second request from it.
//! This slip of a host lies outside the model. The coordinator acts alone, and asks twice for one approved message.
//! Two responses on one nonce give each share. With no copy the hosts commit again, and the same steps run on new nonces.
//! The coordinator signs a message that nobody approved, and the judge asks three stock verifiers.
#[path = "../../../nilas/tests/common/mod.rs"]
mod common;
use attacks_general::report;
use common::World;
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use mldsa::ring::{add_assign, lifted, multiply};
use mldsa::{Poly, Set};
use nilas::challenge::{key_hash, message_hash};
use nilas::commit::{SPIN, spins};
use nilas::vector::{get_response, rotate};
use resets::algebra::{forge, inverse, minus};
use std::cell::RefCell;
use std::rc::Rc;

/// The compiler picks Copied if the type has Clone, and else Refused, which lies one reference further.
struct Keep<'a, T>(&'a [T]);

// As built the compiler never picks it.
#[allow(dead_code)]
trait Copied<T> {
    fn copy(&self) -> Option<Vec<T>>;
}

impl<T: Clone> Copied<T> for Keep<'_, T> {
    fn copy(&self) -> Option<Vec<T>> {
        Some(self.0.to_vec())
    }
}

// In the variant the compiler never picks it.
#[allow(dead_code)]
trait Refused<T> {
    fn copy(&self) -> Option<Vec<T>>;
}

impl<T> Refused<T> for &Keep<'_, T> {
    fn copy(&self) -> Option<Vec<T>> {
        None
    }
}

#[test]
#[allow(clippy::needless_borrow)]
fn a_copy_of_a_nonce_meets_a_second_request() {
    let (mut world, mut meter) = (World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("flags")), Meter::new(3));
    let mut live = world.keygen(&mut meter, &[0, 1]).unwrap();
    let (nonces, commitments) = world.commit(&mut meter, &mut live).unwrap();
    let copies = (&Keep(&nonces)).copy().map(|copies| (copies, commitments.clone()));
    let host = if copies.is_some() { "the hosts keep a copy" } else { "the compiler refuses the copy" };
    let again = copies.unwrap_or_else(|| world.commit(&mut meter, &mut live).unwrap());
    let seen = Rc::new(RefCell::new(Vec::new()));
    let log = seen.clone();
    meter.tamper(move |hop, m| {
        if hop.phase == Phase::Online && hop.from_party == (hop.step == 1) {
            log.borrow_mut().push(m.clone());
        }
        Some(m)
    });
    let pk = live.key.public_key().to_vec();
    let mu = message_hash(&key_hash(&pk), b"", b"approved").unwrap();
    // Each session gives, for each signer, y + d s and d, once the spin of its nonce is undone.
    let mut session = |nonces| {
        let signature = world.session(&mut meter, &mut live, nonces, b"", b"approved");
        let c = mldsa::sample::challenge(Set::MlDsa65, &signature.unwrap().expect("a signature")[..48]);
        let seen = seen.take();
        let g = spins(&SPIN, live.key.kid(), &mu, seen[0][..32].try_into().unwrap(), &seen[0][32..160]);
        let z = |j: usize| {
            get_response(&seen[2 + j], world.group.row().z_bits)
                .map(|p| rotate(&lifted(&p), (512 - g[j]) % 512))
        };
        [0, 1].map(|j| (z(j), rotate(&c, (512 - g[j]) % 512)))
    };
    let (first, second) = (session((nonces, commitments)), session(again));
    let mut s1: [Poly; 5] = [[0; 256]; 5];
    for j in 0..2 {
        let by = inverse(&minus(&first[j].1, &second[j].1)).unwrap();
        (0..5).for_each(|r| add_assign(&mut s1[r], &multiply(&minus(&first[j].0[r], &second[j].0[r]), &by)));
    }
    let forged = forge(&pk, &s1).is_some_and(|f| stock::verifies(&pk, b"", resets::NEVER, &f.sig));
    report(
        "Nilas, a copied nonce",
        forged,
        false,
        &format!("{host}, and s1 from two sessions signs: {forged}"),
    );
}
