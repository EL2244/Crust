//! An object of each of the 42 classes, which the provers' test of the same name writes.
mod common;
use aggregate_flat_reference::class::{Category, Class, Digest, Form};
use aggregate_flat_reference::{Refusal, derive::derive, keys::hold};
use common::*;

#[test]
#[ignore = "needs the provers' objects in the folder that FLAT_OBJECTS names"]
fn each_class_has_an_object() {
    let folder = std::env::var("FLAT_OBJECTS").expect("FLAT_OBJECTS names a folder");
    let (all, message, mut count) = (keys("classes", 1 << 14), b"\0\x04flata block", 0);
    for (kind, n) in KINDS.into_iter().flat_map(|kind| [6, 8, 10, 12, 14].map(|n| (kind, n))) {
        let (nk, keys) = (1 << n, slices(&all[..1 << n]));
        // The most signers of the rounded class and, where there is one, of the unrounded class.
        let rounded = nk - Digest::new(n, 1).es;
        let (verifier, counts) = match kind {
            Kind::Held(_) if n > 10 => continue,
            Kind::Held(form @ Form::Whole1 { digest: false, .. }) => {
                (Verifier::Held(form, hold(&keys).unwrap()), vec![nk])
            }
            Kind::Held(form) => (
                Verifier::Held(form, hold(&keys).unwrap()),
                if n == 10 { vec![rounded, nk] } else { vec![rounded] },
            ),
            Kind::Registered(category) => {
                let (id, header) = derive(category, &keys).unwrap();
                (Verifier::Registered(category, id, header), vec![rounded, nk])
            }
        };
        for s in counts {
            let (category, class) = match kind {
                Kind::Held(form) => {
                    (if matches!(form, Form::Whole1 { .. }) { 1 } else { 3 }, Class::held(form, s))
                }
                Kind::Registered(c) => (if c == Category::One { 1 } else { 3 }, Class::registered(c, nk, s)),
            };
            let mut object = std::fs::read(format!("{folder}/{category}-{}.dat", class.system)).unwrap();
            assert_eq!(verifier.verify(message, &object), Ok(signers(s, nk)), "{}", class.system);
            let middle = object.len() / 2;
            object[middle] ^= 1;
            assert!(matches!(verifier.verify(message, &object), Err(Refusal::Proof(_))));
            count += 1
        }
    }
    assert_eq!(count, 42)
}
