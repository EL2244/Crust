//! Provers that cheat, each refused by the check named beside it, and the votes that an honest prover refuses.
include!("kit/name.rs");
mod kit;

use flat_prove::{Error, Pool};
use flat_verify::Check;
use flat_verify::Refused;
use harness::seed::Seeds;
use kit::cheats::flip;
use kit::*;

fn signed() -> Signed {
    Signed::new(Seeds::Fixed("hostile"), 9, 12, b"a block")
}
/// One form of each kind of proof.
fn forms() -> impl Iterator<Item = Form> {
    FORMS.into_iter().filter(|f| !f.1.ends_with("small")).map(|f| f.0)
}

#[test]
fn an_honest_prover_refuses_bad_votes() {
    let v = signed();
    for form in forms() {
        let setup = Setup::new(form, &v.keys);
        let with = |change: &dyn Fn(&mut Signed)| {
            let mut x = v.clone();
            change(&mut x);
            setup.aggregate(&x).err()
        };
        let unsupported = Some(Error::Statement(Refused::Unsupported));
        // A changed challenge, response or hint, a signature of another signer, and another message.
        for at in [0, 100, 3250] {
            assert_eq!(with(&|x| x.signatures[2][at] ^= 1), Some(Error::Signature(2)), "{form:?} {at}")
        }
        assert_eq!(with(&|x| x.signatures.swap(0, 1)), Some(Error::Signature(0)));
        assert_eq!(with(&|x| x.message = message(b"another")), Some(Error::Signature(0)));
        assert_eq!(with(&|x| x.indices[1] = x.indices[0]), unsupported);
        assert_eq!(with(&|x| x.indices[8] = 12), unsupported);
        assert_eq!(with(&|x| x.keys[0][0] ^= 1), unsupported);
        assert_eq!(with(&|x| x.signatures.truncate(8)), unsupported);
    }
}
/// Key 11 repeats key 0. One of the two may sign, and both may only where no digest reads addresses.
#[test]
fn a_repeated_key_signs_once() {
    let mut v = signed();
    v.keys[11] = v.keys[0];
    let mut both = v.clone();
    (both.indices[8], both.signatures[8]) = (11, v.signatures[0]);
    for (form, name, _) in FORMS.into_iter().filter(|f| !f.1.ends_with("small")) {
        let setup = Setup::new(form, &v.keys);
        let mut object = setup.aggregate(&v).unwrap();
        assert_eq!(setup.check(&v.message, &object, &Pool), Ok(v.indices.clone()));
        object[1] ^= 1 << 3;
        if name == "no-digest" {
            assert!(matches!(setup.check(&v.message, &object, &Pool), Err(Refused::Proof(_))));
            let object = setup.aggregate(&both).unwrap();
            assert_eq!(setup.check(&v.message, &object, &Pool), Ok(both.indices.clone()))
        } else {
            assert_eq!(setup.check(&v.message, &object, &Pool), Err(Refused::Address));
            assert_eq!(setup.aggregate(&both), Err(Error::Statement(Refused::Address)))
        }
    }
}
#[cfg(not(feature = "gf192"))]
#[test]
fn cheats_on_held_keys_meet_their_checks() {
    use flat_prove::Votes;
    use flat_prove::held::Stage;
    use flat_verify::pins::{Pin, pin};
    use flat_verify::{Form::Half, Messages};
    let v = signed();
    let (signatures, other) = (&v.signatures.iter().collect::<Vec<_>>(), message(b"another"));
    for form in forms() {
        let setup = Setup::new(form, &v.keys);
        #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
        let Setup::Held(kind, held, prover) = &setup else { continue };
        let messages = Messages::One(&v.message);
        let (votes, pin) = (
            Votes { keys: &v.keys, held, indices: &v.indices, messages, signatures },
            &pin(*kind, 9).unwrap(),
        );
        let verdict = |pin: Pin, tamper: &dyn Fn(Stage)| {
            let object = prover.attempt(Box::leak(Box::new(pin)), votes, votes, 0, tamper).unwrap();
            setup.check(&v.message, &object, &Pool).err()
        };
        let proof = |check| Some(Refused::Proof(check));
        let (ring, digest) = (proof(Check::RowsOverF), proof(Check::RowsOverFp));
        assert_eq!(verdict(*pin, &|_| ()), None, "the twin that does not cheat");
        // Signatures on one message, shown as signatures on another.
        let claimed = Votes { messages: Messages::One(&other), ..votes };
        let forged = prover.attempt(pin, votes, claimed, 0, &|_| ()).unwrap();
        let first = if pin.form == Half { ring } else { proof(Check::Carried) };
        assert_eq!(setup.check(&other, &forged, &Pool).err(), first);
        assert_eq!(
            verdict(*pin, &|at| if let Stage::Built(o, _) = at {
                flip(o, 5, 1)
            }),
            ring,
            "a bit of z"
        );
        if pin.digested() {
            let moved = |at: Stage| {
                if let Stage::Digested(_, ct) = at {
                    ct[..30].rotate_left(15)
                }
            };
            assert_eq!(verdict(*pin, &moved), digest, "moved words of the digest");
            assert_eq!(
                verdict(*pin, &|at| if let Stage::Digested(o, _) = at {
                    flip(o, 5, 9)
                }),
                digest,
                "an error digit"
            )
        }
        if pin.form == Half {
            assert_eq!(
                verdict(*pin, &|at| if let Stage::Built(_, w1) = at {
                    w1[1][0] ^= 1
                }),
                ring,
                "another w1"
            )
        } else {
            let mu = verdict(*pin, &|at| {
                if let Stage::Built(o, _) = at {
                    flip(o, 16 * 63, 1)
                }
            });
            assert_eq!(mu, proof(Check::Carried))
        }
        // It commits a flipped bit and proves the true one.
        let late = verdict(*pin, &|at| match at {
            Stage::Digested(o, _) | Stage::Committed(o) => flip(o, 5, 1),
            _ => (),
        });
        let last = if cfg!(feature = "gf128") {
            Check::OpeningEnd
        } else if pin.form == Half {
            Check::Alignment
        } else {
            Check::RingSwitch
        };
        assert_eq!(late, proof(last));
        // The same prover sends the slices of what it committed, so only their sum against the claim fails.
        #[cfg(feature = "gf128")]
        assert_eq!(
            verdict(*pin, &|at| match at {
                Stage::Digested(o, _) | Stage::Committed(o) => flip(o, 5, 1),
                Stage::Sliced(c, slices) => {
                    use flat_verify::e::eq_at;
                    let word = flat_verify::boolean::fixed::BLOCK_AT + 5;
                    slices[0] += flat_prove::writer::to_engine(eq_at(&c.slot, 1) * eq_at(&c.word, word))
                }
                _ => (),
            }),
            proof(Check::Slices)
        );
        // It takes one nonce without a search: a named one, or the first that a round owes.
        #[cfg(feature = "gf128")]
        for (value, check) in [(6, Check::RingNonce), (16, Check::Grinding), (19, Check::ZerocheckNonce)] {
            let idle = |at: Stage| {
                if let Stage::Started(x) = at {
                    *x = Some(value)
                }
            };
            assert_eq!(verdict(*pin, &idle), proof(check))
        }
        #[cfg(not(feature = "gf128"))]
        for short in [Pin { grind_first: 1, ..*pin }, Pin { grind_roots: 1, ..*pin }] {
            assert_eq!(verdict(short, &|_| ()), proof(Check::Grinding))
        }
        // It grinds one bit at a boundary of the opening. The registered build tests the first with no flag.
        #[cfg(all(not(feature = "gf128"), target_feature = "avx512f"))]
        for l in 0..pin.opening.grinding.len {
            let mut short = *pin;
            short.opening.grinding.items[l] = 1;
            assert_eq!(verdict(short, &|_| ()), proof(Check::Grinding), "boundary {l}")
        }
    }
}
#[cfg(not(feature = "gf128"))]
#[test]
fn cheats_on_registered_keys_meet_their_checks() {
    use flat_prove::registered::{Stage, Votes};
    use flat_verify::pins::{RegisteredPin, registered};
    let v = signed();
    let (signatures, other) = (&v.signatures.iter().collect::<Vec<_>>(), message(b"another"));
    let setup = Setup::new(Form::Registered, &v.keys);
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Registered(key_table, prover) = &setup else { unreachable!() };
    let votes = Votes { keys: &v.keys, key_table, indices: &v.indices, message: &v.message, signatures };
    let pin = &registered(12, 9).unwrap();
    let verdict = |pin: RegisteredPin, tamper: &dyn Fn(Stage)| {
        let object = prover.attempt(Box::leak(Box::new(pin)), votes, votes, 0, tamper).unwrap();
        setup.check(&v.message, &object, &Pool).err()
    };
    let proof = |check| Some(Refused::Proof(check));
    let (ring, digest) = (proof(Check::FoldsOverF), proof(Check::FoldsOverFp));
    assert_eq!(verdict(*pin, &|_| ()), None, "the twin that does not cheat");
    let forged = prover.attempt(pin, votes, Votes { message: &other, ..votes }, 0, &|_| ()).unwrap();
    assert!(matches!(setup.check(&other, &forged, &Pool), Err(Refused::Proof(_))));
    assert_eq!(
        verdict(*pin, &|at| if let Stage::Built(o) = at {
            flip(o, 5, 1)
        }),
        ring,
        "a bit of z"
    );
    assert_eq!(
        verdict(*pin, &|at| if let Stage::Built(o) = at {
            flip(o, 16 * 63 + 9, 1)
        }),
        ring,
        "a bit after tr"
    );
    let moved = |at: Stage| {
        if let Stage::Digested(_, ct) = at {
            ct[..30].rotate_left(15)
        }
    };
    assert_eq!(verdict(*pin, &moved), digest, "moved words of the digest");
    assert_eq!(
        verdict(*pin, &|at| if let Stage::Folded(e) = at {
            e[70][0] ^= 8
        }),
        ring,
        "a false fold mod q"
    );
    assert_eq!(
        verdict(*pin, &|at| if let Stage::Folded(e) = at {
            e[70][4] ^= 8
        }),
        digest,
        "a false fold mod p"
    );
    // False weights on the plane block also meet the check on the leaves, which runs beside the equations.
    let weigh = |at: Stage| {
        if let Stage::Valued(x) = at {
            x.ends.ring_weights.swap(7, 8)
        }
    };
    let object = prover.attempt(pin, votes, votes, 0, &weigh).unwrap();
    assert_eq!(setup.check(&v.message, &object, &Backwards).err(), proof(Check::Leaves));
    // It commits a false fold and proves the true one.
    let late = verdict(*pin, &|at| {
        if let Stage::Folded(e) | Stage::FoldsCommitted(e) = at {
            e[70][0] ^= 8
        }
    });
    assert_eq!(late, proof(Check::Alignment));
    assert_eq!(verdict(RegisteredPin { grind_queries: 1, ..*pin }, &|_| ()), proof(Check::Grinding));
    let all = pin.base.opening.grinding.len;
    for l in 0..if cfg!(target_feature = "avx512f") { all } else { usize::from(cfg!(feature = "gf192")) } {
        let mut short = *pin;
        short.base.opening.grinding.items[l] = 1;
        assert_eq!(verdict(short, &|_| ()), proof(Check::Grinding), "boundary {l}")
    }
}
/// M' may have 207 bytes, and a message of 208 bytes that looks like a padded one is refused.
#[cfg(not(feature = "gf128"))]
#[test]
fn a_registered_message_has_at_most_207_bytes() {
    let mut v = Signed::new(Seeds::Fixed("hostile"), 2, 3, &[7; 201]);
    let setup = Setup::new(Form::Registered, &v.keys);
    let object = setup.aggregate(&v).unwrap();
    assert_eq!((v.message.len(), setup.check(&v.message, &object, &Pool)), (207, Ok(v.indices.clone())));
    v.message.push(0x1f);
    assert_eq!(setup.check(&v.message, &object, &Pool), Err(Refused::Unsupported));
    assert_eq!(setup.aggregate(&v), Err(Error::Statement(Refused::Unsupported)));
}
/// A prover that leaves one constraint out of the circuit proves another table.
#[cfg(not(feature = "gf192"))]
#[test]
fn a_weaker_circuit_meets_the_slot_table() {
    let v = signed();
    let mut setup = Setup::new(FORMS[0].0, &v.keys);
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Held(kind, held, prover) = &mut setup else { unreachable!() };
    *prover = cheats::weaker();
    let (signatures, messages) =
        (&v.signatures.iter().collect::<Vec<_>>(), flat_verify::Messages::One(&v.message));
    let votes = flat_prove::Votes { keys: &v.keys, held, indices: &v.indices, messages, signatures };
    let object =
        prover.attempt(&flat_verify::pins::pin(*kind, 9).unwrap(), votes, votes, 0, &|_| ()).unwrap();
    assert_eq!(setup.check(&v.message, &object, &Pool), Err(Refused::Proof(Check::SlotTable)));
    // Aggregate keeps such an object back. It takes four proofs to see it.
    if cfg!(any(feature = "gf128", target_feature = "avx512f")) {
        assert_eq!(setup.aggregate(&v), Err(Error::Attempts(Refused::Proof(Check::SlotTable))))
    }
}
/// The registered prover keeps such an object back too.
#[cfg(all(not(feature = "gf128"), target_feature = "avx512f"))]
#[test]
fn a_weaker_registered_circuit_meets_the_slot_table() {
    let v = signed();
    let mut setup = Setup::new(Form::Registered, &v.keys);
    assert!(setup.aggregate(&v).is_ok());
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Registered(_, prover) = &mut setup else { unreachable!() };
    let (mut circuit, layout) = flat_prove::boolean::registered_circuit();
    let row = circuit.gen_rows.len() - 1;
    circuit.gen_rows[row] = circuit.gen_rows[row - 1].clone();
    prover.slot.prepared = engine::boolean::rounds::Prepared::with_public(circuit, layout.public_lanes());
    assert_eq!(setup.aggregate(&v), Err(Error::Attempts(Refused::Proof(Check::SlotTable))))
}
