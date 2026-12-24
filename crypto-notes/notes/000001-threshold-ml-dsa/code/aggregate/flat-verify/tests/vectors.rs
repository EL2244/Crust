//! The published objects: each is accepted, and each listed change is refused by the check that the file names.
include!("kit/name.rs");
#[path = "parts/classes.rs"]
mod classes;
mod kit;

use flat_verify::Check;
use flat_verify::{Refused, Serial};
use kit::*;

impl Vector {
    fn refused(&self, object: &[u8]) -> Refused {
        self.verifier.check(&self.message, object, &Serial).unwrap_err()
    }
    /// Requires the two verdicts of a row. Only under feature threads can a runner turn the order of checks, which
    /// shows the second one.
    fn meets(&self, object: &[u8], verdicts: &str, row: &dyn core::fmt::Display) {
        let first = format!("{:?}, ", self.refused(object));
        assert!(verdicts.starts_with(&first), "{:?}, {row}: {first}not {verdicts}", self.form);
        #[cfg(feature = "threads")]
        {
            let back = self.verifier.check(&self.message, object, &Backwards).unwrap_err();
            assert_eq!(format!("{first}{back:?}"), verdicts, "{:?}, {row}", self.form)
        }
    }
}
fn vectors() -> &'static [Vector] {
    static ALL: std::sync::OnceLock<Vec<Vector>> = std::sync::OnceLock::new();
    ALL.get_or_init(|| SETS.into_iter().map(published).collect())
}
/// The sets on 64 keys, one for each form.
fn of_each_form() -> impl Iterator<Item = &'static Vector> {
    vectors().iter().filter(|v| v.keys.len() == 64)
}

#[test]
fn objects_pass_on_one_thread_and_on_many() {
    for v in vectors() {
        assert_eq!(v.verifier.check(&v.message, &v.object, &Serial), Ok(v.signers.clone()));
        assert_eq!(v.verifier.check(&v.message, &v.object, &Threads), Ok(v.signers.clone()));
    }
}
/// A runner that leaves checks out and names a refusal of its own turns no verdict and names no check.
#[cfg(feature = "threads")]
#[test]
fn a_runner_that_refuses_changes_nothing() {
    use flat_verify::{Refusal, Res, Runner};
    /// Runs the first check if bit 0 is set and the second if bit 1 is set, and then refuses.
    struct Sour(u8);
    impl Runner for Sour {
        fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
            Threads.map(jobs, f)
        }
        fn both<A: Send, B: Send>(
            &self,
            a: impl FnOnce() -> Res<A> + Send,
            b: impl FnOnce() -> Res<B> + Send,
        ) -> Res<(A, B)> {
            let _ = ((self.0 & 1 != 0).then(a), (self.0 & 2 != 0).then(b));
            Err(Refusal(Check::ClaimShape))
        }
    }
    for v in vectors().iter().filter(|v| v.keys.len() <= 64) {
        for runs in 0..4 {
            let verdict = |object: &[u8]| v.verifier.check(&v.message, object, &Sour(runs));
            assert_eq!(verdict(&v.object), Ok(v.signers.clone()));
            assert!(v.forged.iter().all(|(_, x, _)| verdict(x) == Err(v.refused(x))));
            let last = [&v.object[..v.object.len() - 1], &[!v.object[v.object.len() - 1]]].concat();
            assert_eq!(verdict(&last), Err(v.refused(&last)))
        }
    }
}
/// The objects that the test of the same name in the provers' crate wrote pass, and fail with one bit changed.
#[test]
#[ignore = "needs the provers' objects in the folder that FLAT_OBJECTS names"]
fn each_class_has_an_object() {
    for (form, byte, s, n) in classes::classes() {
        let keys = keys(harness::seed::Seeds::Fixed("classes"), n);
        let verifier = match form {
            #[cfg(not(feature = "gf192"))]
            Form::Held(kind) => Verifier::Held(kind, flat_verify::Held::hold(&keys, &Threads).unwrap()),
            #[cfg(not(feature = "gf128"))]
            Form::Registered => {
                let table = flat_verify::registered::KeyTable::derive(&keys, &Threads).unwrap();
                Verifier::Registered { id: table.id().to_vec(), header: table.header().bytes() }
            }
        };
        let mut object = std::fs::read(classes::file(byte)).unwrap();
        assert_eq!(verifier.check(&message(b"a block"), &object, &Threads), Ok(spread(s, n)), "{byte}");
        let middle = object.len() / 2;
        object[middle] ^= 1;
        let verdict = verifier.check(&message(b"a block"), &object, &Threads);
        assert!(matches!(verdict, Err(Refused::Proof(_))), "{byte}")
    }
}
/// The verdicts are exact: each change meets the check that the vector names.
#[test]
fn each_change_meets_its_check() {
    for v in vectors() {
        assert!(v.changes.len() >= 8 || v.keys.len() != 64);
        for (at, mask, verdict) in &v.changes {
            let mut x = v.object.clone();
            x[*at] ^= mask;
            v.meets(&x, verdict, at)
        }
    }
}
/// Each forged object passes all tests before the one that its row names, and its twin is the set's own object.
#[test]
fn each_forged_object_meets_its_check() {
    let mut count = 0;
    for v in vectors() {
        for (cheat, x, verdict) in &v.forged {
            v.meets(x, verdict, cheat);
            count += 1
        }
    }
    assert_eq!(count, if cfg!(feature = "gf128") { 5 } else { 1 + 3 * cfg!(feature = "gf192") as usize });
}
/// Two set indices with one key are refused by their address, but for the form with no digest.
#[test]
fn a_repeated_key_is_refused_by_its_address() {
    for v in vectors().iter().filter(|v| v.keys.len() == 12) {
        let with = |index: usize| {
            let mut x = v.object.clone();
            x[index / 8] ^= 1 << (index % 8);
            v.refused(&x)
        };
        let digest = !format!("{:?}", v.form).contains("NoDigest");
        assert_eq!((with(11) == Refused::Address, with(7) == Refused::Address), (digest, false))
    }
}
#[test]
fn lengths_and_bitmaps_are_refused_in_order() {
    for v in of_each_form() {
        let o = &v.object;
        assert_eq!(v.refused(&[]), Refused::Length);
        assert_eq!(v.refused(&o[..o.len() - 1]), Refused::Length);
        assert_eq!(v.refused(&[&[0; 8], &o[8..]].concat()), Refused::Unsupported);
        for cut in [8, 16, 800, o.len() / 16 * 8, o.len() - 8] {
            assert!(matches!(v.refused(&o[..cut]), Refused::Proof(_)), "{cut} bytes")
        }
        for more in [8, 1 << 22] {
            let long = [&o[..], &vec![0; more]].concat();
            assert_eq!(v.refused(&long), Refused::Proof(Check::ProofLong))
        }
    }
}
/// The check that a changed statement meets first: the transcript binds the statement, so a nonce or a sum fails.
const FIRST: Check = if cfg!(feature = "gf128") { Check::FirstNonce } else { Check::Grinding };
#[test]
fn another_message_is_refused() {
    for v in of_each_form() {
        for other in [message(b"another"), vec![], [&v.message[..], &[0]].concat()] {
            assert_eq!(v.verifier.check(&other, &v.object, &Serial), Err(Refused::Proof(FIRST)))
        }
    }
}
#[cfg(not(feature = "gf192"))]
#[test]
fn another_list_or_form_is_refused() {
    use flat_verify::{Held, Messages, verify};
    for v in of_each_form() {
        #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
        let Form::Held(kind) = v.form else { continue };
        let under = |change: &dyn Fn(&mut Vec<Key>)| {
            let mut keys = v.keys.clone();
            change(&mut keys);
            verify(kind, &Held::hold(&keys, &Threads).unwrap(), Messages::One(&v.message), &v.object, &Serial)
        };
        let free = (0..).find(|i| !v.signers.contains(i)).unwrap();
        assert!(under(&|_| ()).is_ok());
        assert_eq!(under(&|k| k[0][100] ^= 1), Err(Refused::Proof(FIRST)));
        assert_eq!(under(&|k| k[free][100] ^= 1), Err(Refused::Proof(FIRST)));
        assert_eq!(under(&|k| k.swap(0, 1)), Err(Refused::Proof(FIRST)));
        assert_eq!(under(&|k| k.truncate(v.signers[v.signers.len() - 1])), Err(Refused::Length));
        // A key that signs twice is refused by its address where a digest reads addresses.
        let digest = flat_verify::pins::pin(kind, v.signers.len()).unwrap().digested();
        assert_eq!(under(&|k| k[1] = k[0]) == Err(Refused::Address), digest);
        let held = Held::hold(&v.keys, &Threads).unwrap();
        let each = vec![&v.message[..]; v.keys.len()];
        assert!(verify(kind, &held, Messages::ByIndex(&each), &v.object, &Serial).is_ok());
        let short = verify(kind, &held, Messages::ByIndex(&each[1..]), &v.object, &Serial);
        assert_eq!(short, Err(Refused::Unsupported));
        for other in FORMS {
            #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
            let Form::Held(other) = other.0 else { continue };
            let verdict = verify(other, &held, Messages::One(&v.message), &v.object, &Serial);
            assert_eq!(verdict.is_ok(), other == kind)
        }
    }
}
#[cfg(not(feature = "gf192"))]
#[test]
fn a_list_holds_1_to_1024_keys_of_1952_bytes() {
    use flat_verify::Held;
    let key = keys(harness::seed::Seeds::Fixed("vectors"), 1)[0];
    let hold = |n: usize| Held::hold(&vec![key; n], &Threads).err();
    let unsupported = Some(Refused::Unsupported);
    assert_eq!([hold(0), hold(1), hold(1024), hold(1025)], [unsupported, None, None, unsupported]);
    assert!(Held::hold_bytes(&[&key, &key], &Serial).is_ok());
    assert_eq!(Held::hold_bytes(&[&key, &key[1..]], &Serial).err(), Some(Refused::KeyLength(1)));
}
#[cfg(feature = "gf192")]
#[test]
fn the_header_and_the_message_are_checked_first() {
    use flat_verify::registered::{KeyTable, verify};
    // The list has a repeated key and fewer keys than indices.
    let v = &vectors()[1];
    let Verifier::Registered { id, header } = &v.verifier;
    let table = KeyTable::derive(&v.keys, &Threads).unwrap();
    assert_eq!((&table.id()[..], &table.header().bytes()), (&id[..], header));
    let long = [1; 208];
    for at in [0, 4, 8, header.len() - 1] {
        let mut other = header.clone();
        other[at] ^= 1;
        assert_eq!(verify(id, &other, &long, &[], &Serial), Err(Refused::Header))
    }
    assert_eq!(verify(id, &[&header[..], &[0]].concat(), &long, &[], &Serial), Err(Refused::Header));
    assert_eq!(verify(&id[1..], header, &long, &[], &Serial), Err(Refused::Header));
    assert_eq!(verify(id, header, &long, &[], &Serial), Err(Refused::Unsupported));
    assert_eq!(verify(id, header, &long[1..], &[], &Serial), Err(Refused::Length));
}
