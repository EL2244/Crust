//! New objects from the provers, on messages and cheats that no file holds. Both verifiers give one verdict.
mod common;
use aggregate_flat_reference::class::{Category, Form};
use aggregate_flat_reference::flat::{self, Messages};
use aggregate_flat_reference::{Check, derive::derive, keys::hold, registered};
use common::names::{firsts, name};
use common::*;

/// Keys, strings M' and signatures.
type Signed = (Vec<[u8; 1952]>, Vec<Vec<u8>>, Vec<[u8; 3309]>);
/// Twelve keys, of which nine sign texts of the given lengths.
fn signed(length: impl Fn(usize) -> usize) -> Signed {
    let text = |i: usize| vec![i as u8 * u8::from(length(0) != length(1)); length(i)];
    let keys = keys("provers", 12).into_iter().map(|k| k.try_into().unwrap()).collect();
    let sign = |i: usize| signer("provers", i).sign(b"", &text(i)).try_into().unwrap();
    let messages = (0..12).map(|i| [&[0, 0], &text(i)[..]].concat()).collect();
    (keys, messages, signers(9, 12).into_iter().map(sign).collect())
}
/// The failed checks, after a test that the first of them in the other verifier's order is the one that it names.
fn agreed(kind: Kind, failed: Vec<Check>, other: String) -> Vec<Check> {
    let ours = failed.first().map(|_| format!("Some(Proof({:?}))", name(firsts(&failed)[0], kind)));
    assert_eq!(ours.unwrap_or("None".into()), other, "{kind:?} {failed:?}");
    failed
}

macro_rules! held {
    ($test:ident, $prove:ident, $verify:ident, $theirs:ident, $form:expr, $late:expr) => {
        #[test]
        #[cfg_attr(not(target_feature = "avx512f"), ignore = "takes minutes without vector instructions")]
        fn $test() {
            use $prove::held::Stage;
            let (form, theirs, half) = ($form, $verify::Kind::$theirs, $form == Form::Half3);
            let (keys, messages, signatures) = signed(|i| [0, 1, 69, 70, 205, 206, 1000][i % 7]);
            let (indices, signatures) = (signers(9, 12), signatures.iter().collect::<Vec<_>>());
            let held = $verify::Held::hold(&keys, &$prove::Pool).unwrap();
            let ours = hold(&keys.iter().map(|k| &k[..]).collect::<Vec<_>>()).unwrap();
            let (each, prover) = (slices(&messages), $prove::Prover::default());
            let votes = |each| {
                let messages = $verify::Messages::ByIndex(each);
                $prove::Votes {
                    keys: &keys,
                    held: &held,
                    indices: &indices,
                    messages,
                    signatures: &signatures,
                }
            };
            let failed = |each: &[&[u8]], object: &[u8]| {
                let other = $verify::Messages::ByIndex(each);
                let other = $verify::verify(theirs, &held, other, object, &$verify::Serial).err();
                let failed =
                    flat::failed_checks(form, &ours, tables(), Messages::Each(each), object).unwrap();
                agreed(Kind::Held(form), failed, format!("{other:?}"))
            };
            let object = prover.aggregate(theirs, votes(&each)).unwrap();
            assert_eq!(
                flat::verify(form, &ours, tables(), Messages::Each(&each), &object),
                Ok(indices.clone())
            );
            let mut swapped = each.clone();
            swapped.swap(0, 1);
            assert!(!failed(&swapped, &object).is_empty());

            let pin = $verify::pins::pin(theirs, 9).unwrap();
            let claimed = prover.attempt(&pin, votes(&each), votes(&swapped), 0, &|_| ()).unwrap();
            let first = if half { Check::RowsF } else { Check::Carried };
            assert_eq!(failed(&swapped, &claimed), [first], "signatures shown for other messages");
            let cheat = |tamper: &dyn Fn(Stage)| {
                failed(&each, &prover.attempt(&pin, votes(&each), votes(&each), 0, tamper).unwrap())
            };
            let flip =
                |o: &mut $prove::SlotOracle, word: usize, slot: usize| o.block_mut()[word << 6 | slot] ^= 1;
            let built = |word| {
                cheat(&|at| {
                    if let Stage::Built(o, _) = at {
                        flip(o, word, 1)
                    }
                })
            };
            assert_eq!(built(5), [Check::RowsF], "a bit of z");
            if half {
                assert_eq!(
                    cheat(&|at| if let Stage::Built(_, w1) = at {
                        w1[1][0] ^= 1
                    }),
                    [Check::RowsF]
                );
            } else {
                assert_eq!(built(16 * 63)[0], Check::Carried, "a bit of mu");
            }
            if form != (Form::Whole1 { digest: false, small: false }) {
                let error = cheat(&|at| {
                    if let Stage::Digested(o, _) = at {
                        flip(o, 5, 9)
                    }
                });
                assert_eq!(error, [Check::RowsFPrime], "an error digit");
            }
            let late = cheat(&|at| {
                if let Stage::Digested(o, _) | Stage::Committed(o) = at {
                    flip(o, 5, 1)
                }
            });
            assert_eq!(late, [$late], "a committed bit that is not the proved one");
            // At category 3 a nonce of one bit less is refused in half of the attempts.
            for check in [Check::FirstNonce, Check::EtaNonce].into_iter().filter(|_| $late != Check::Last) {
                let mut short = pin;
                *(if check == Check::FirstNonce {
                    &mut short.grind_first
                } else {
                    &mut short.grind_roots
                }) -= 1;
                let attempt = |i| prover.attempt(&short, votes(&each), votes(&each), i, &|_| ()).unwrap();
                assert_eq!(
                    (0..9).map(|i| failed(&each, &attempt(i))).find(|f| !f.is_empty()),
                    Some(vec![check])
                );
            }
        }
    };
}
held!(no_digest, prove_142, verify_142, NoDigest, Form::Whole1 { digest: false, small: false }, Check::Last);
held!(digest, prove_142, verify_142, WithDigest, Form::Whole1 { digest: true, small: false }, Check::Last);
held!(whole, prove_203, verify_203, Whole, Form::Whole3, Check::Slices);
held!(half, prove_203, verify_203, Half, Form::Half3, Check::MergedSlices);

macro_rules! registered {
    ($test:ident, $prove:ident, $verify:ident, $category:expr) => {
        #[test]
        #[cfg_attr(not(target_feature = "avx512f"), ignore = "takes minutes without vector instructions")]
        fn $test() {
            use $prove::registered::{Prover, Stage, Votes};
            let (keys, ..) = signed(|_| 0);
            let key_table = $verify::registered::KeyTable::derive(&keys, &$prove::Pool).unwrap();
            let (id, cb) = derive($category, &keys.iter().map(|k| &k[..]).collect::<Vec<_>>()).unwrap();
            assert_eq!((&id[..], &cb), (&key_table.id()[..], &key_table.header().bytes()));
            let under = |id: &[u8], cb: &[u8], message: &[u8], object: &[u8]| {
                let other = $verify::registered::verify(id, cb, message, object, &$verify::Serial).err();
                let failed = registered::failed_checks($category, (id, cb), tables(), message, object);
                agreed(Kind::Registered($category), failed.unwrap(), format!("{other:?}"))
            };
            let failed = |message: &[u8], object: &[u8]| under(&id, &cb, message, object);
            let (indices, prover) = (signers(9, 12), Prover::default());
            let pin = $verify::pins::registered(12, 9).unwrap();
            // Strings M' of 2, 71, 72 and 207 bytes.
            for length in [0, 69, 70, 205] {
                let (_, messages, signatures) = signed(|_| length);
                let (message, signatures) = (&messages[0][..], &signatures.iter().collect::<Vec<_>>());
                let votes =
                    Votes { keys: &keys, key_table: &key_table, indices: &indices, message, signatures };
                let object = prover.aggregate(votes).unwrap();
                let verdict = registered::verify($category, (&id, &cb), tables(), message, &object);
                assert_eq!(verdict, Ok(indices.clone()), "{length}");
                if length != 70 {
                    continue;
                }
                let other = &message[1..];
                let claimed =
                    prover.attempt(&pin, votes, Votes { message: other, ..votes }, 0, &|_| ()).unwrap();
                assert_eq!(failed(other, &claimed), [Check::Closing], "signatures shown for another message");
                let mut changed = keys.clone();
                changed[1] = signer("provers", 12).public_key().try_into().unwrap();
                let table = $verify::registered::KeyTable::derive(&changed, &$prove::Pool).unwrap();
                let claimed =
                    prover.attempt(&pin, votes, Votes { key_table: &table, ..votes }, 0, &|_| ()).unwrap();
                let verdict = under(&table.id(), &table.header().bytes(), message, &claimed);
                assert_eq!(verdict, [Check::RowsF], "a signature shown for another key");
                let cheat = |tamper: &dyn Fn(Stage)| {
                    failed(message, &prover.attempt(&pin, votes, votes, 0, tamper).unwrap())
                };
                let built = |word: usize| {
                    cheat(&|at| {
                        if let Stage::Built(o) = at {
                            o.block_mut()[word << 6 | 1] ^= 1
                        }
                    })
                };
                assert_eq!(built(16 * 63 + 9), [Check::RowsF], "a bit after tr");
                assert_eq!(built(16 * 63), [Check::RowsF, Check::Closing, Check::Slices], "a bit of tr");
                let folded = |word: usize| {
                    cheat(&|at| {
                        if let Stage::Folded(e) = at {
                            e[70][word] ^= 8
                        }
                    })
                };
                assert_eq!([folded(0), folded(4)], [[Check::RowsF], [Check::RowsFPrime]], "a false fold");
                assert_eq!(folded(7), [Check::RowsFPrime, Check::Layer], "a false record");
                let late = cheat(&|at| {
                    if let Stage::Folded(e) | Stage::FoldsCommitted(e) = at {
                        e[70][0] ^= 8
                    }
                });
                assert_eq!(late, [Check::MergedSlices], "a committed fold that is not the proved one");
                // A nonce of one bit less is refused in half of the attempts.
                for check in [Check::FirstNonce, Check::KeyNonce, Check::EtaNonce] {
                    let mut short = pin;
                    match check {
                        Check::KeyNonce => short.grind_queries -= 1,
                        Check::EtaNonce => short.base.grind_roots -= 1,
                        _ if $category == Category::One => continue,
                        _ => short.base.grind_first -= 1,
                    }
                    let attempt =
                        |i| failed(message, &prover.attempt(&short, votes, votes, i, &|_| ()).unwrap());
                    assert_eq!((0..9).map(attempt).find(|f| !f.is_empty()), Some(vec![check]));
                }
            }
        }
    };
}
registered!(registered_at_category_1, prove_192, verify_192, Category::One);
registered!(registered_at_category_3, prove_203, verify_203, Category::Three);
