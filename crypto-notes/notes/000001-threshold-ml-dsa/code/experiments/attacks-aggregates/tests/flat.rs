//! Stored objects of flat Moraine at category 1 get a twin with other bytes.
use attacks_aggregates::{Block, Checker, Verdict, last_nonce, nonce_before};
use flat_verify::{Check, Held, Kind, Messages, Refused, Serial};
use harness::seed::Seeds;
use harness::stock::{Set, Signer};

/// Each form, the name of its stored object and the count of trials, which the object fixes.
const FORMS: [(Kind, &str, usize); 4] = [
    (Kind::NoDigest, "no-digest", 14993),
    (Kind::WithDigest, "digest", 11644),
    (Kind::NoDigestSmall, "no-digest-small", 12441),
    (Kind::WithDigestSmall, "digest-small", 20256),
];
const MESSAGE: &[u8] = b"\0\x04flata block";

/// An object of 43 signers among 64 keys, the place of its nonces, and the check on a message.
fn stored(kind: Kind, name: &str) -> (Vec<u8>, Block, Checker) {
    let path = format!("{}/../../aggregate/flat-verify/data/{name}.dat", env!("CARGO_MANIFEST_DIR"));
    let key =
        |i| Signer::from_seed(Set::MlDsa65, &Seeds::Fixed("vectors").get("flat/key", i, 0)).public_key();
    let keys: Vec<[u8; 1952]> = (0..64).map(|i| key(i).try_into().unwrap()).collect();
    let (held, pin) = (Held::hold(&keys, &Serial).unwrap(), flat_verify::pins::pin(kind, 43).unwrap());
    let block = flat_verify::object::bitmap_bytes(64) + flat_verify::primes::ct_bytes(&pin);
    let check = move |message: &[u8], x: &[u8]| match flat_verify::verify(
        kind,
        &held,
        Messages::One(message),
        x,
        &Serial,
    ) {
        Ok(signers) => Verdict::Signers(signers),
        Err(Refused::Proof(Check::OpeningNonce)) => Verdict::Grinding,
        Err(Refused::Proof(Check::ProofShort)) => Verdict::Short,
        Err(other) => Verdict::Refused(format!("{other:?}")),
    };
    (std::fs::read(path).unwrap(), (block, pin.nonce_bits()), Box::new(check))
}

#[test]
fn anyone_makes_a_second_object() {
    for (kind, name, count) in FORMS {
        let (first, place, check) = stored(kind, name);
        let (second, trials) = last_nonce(&first, place, |x| check(MESSAGE, x));
        let signers = Verdict::Signers((0..43).map(|j| j * 64 / 43).collect());
        println!("flat, {name}, 43 signers: a second object at trial {trials}");
        assert_eq!(trials, count);
        assert!((1..=4).contains(&first.iter().zip(&second).filter(|(a, b)| a != b).count()));
        assert_eq!([check(MESSAGE, &first), check(MESSAGE, &second)], [signers.clone(), signers]);
        assert!(matches!(check(b"\0\x04flatanother", &second), Verdict::Refused(_)));
    }
}

#[test]
fn the_nonce_before_the_last_needs_a_new_round() {
    let (first, place, check) = stored(Kind::NoDigestSmall, "no-digest-small");
    let changed = nonce_before(&first, place, |x| check(MESSAGE, x));
    let verdict = check(MESSAGE, &changed);
    println!("flat, no-digest-small, the nonce before the last: {verdict:?}");
    assert_eq!(verdict, Verdict::Refused("Proof(\"the end of the opening\")".into()));
}
