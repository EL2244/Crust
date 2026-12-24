//! Stored aggregates of two-layer Moraine get a twin with other bytes.
use aggregate_reference as plain;
use aggregate_vectors::file;
use aggregate_verify::prover::{pins_module, plain_terms};
use aggregate_verify::two_layer::{load_for, open, verify};
use aggregate_verify::{Check, Failure, Id, Message, Need, Refusal};
use attacks_aggregates::{Block, Checker, Verdict, last_nonce, nonce_before};

const CONTEXT: &[u8] = b"cases";
const BODY: [u8; 32] = [0x5e; 32];

/// Each list, the name of a stored aggregate and the count of trials, which the aggregate fixes.
const STORED: [(&str, &str, usize); 5] = [
    ("256", "16", 41811),
    ("253", "four", 8735),
    ("1024", "24", 53822),
    ("16128", "48", 72810),
    ("16128", "52", 38148),
];

/// An aggregate, the place of its nonces by section 9 of the scheme, and the check on a message.
fn stored(keys: &str, name: &str) -> (Vec<u8>, Block, Checker) {
    let (bytes, object) = (file("two-layer", "header", keys), file("two-layer", "aggregate", name));
    let id = file("two-layer", "id", keys);
    let list = plain::register::open(&bytes, &id.clone().try_into().unwrap()).unwrap();
    let system = plain::constants::system(object[0]).unwrap();
    let entries = 1 + system.k * (1 + list.shard_keys(0).div_ceil(8));
    let place = (entries + 32 * (system.class.cz + 24), plain::outer::nonce_bits(&system));
    let header = open(&bytes, &Id::trusted(&id).unwrap()).unwrap();
    let systems = load_for(&header);
    let check = move |body: &[u8], x: &[u8]| match verify(
        &systems,
        &header,
        &Message::new(CONTEXT, body).unwrap(),
        x,
        Need::MoreThan(0, 1),
    ) {
        Ok(signers) => Verdict::Signers(signers.indices().map(|i| i as usize).collect()),
        Err(Refusal::Proof(Failure::Check(Check::Grinding))) => Verdict::Grinding,
        Err(Refusal::Proof(Failure::Length)) => Verdict::Short,
        Err(other) => Verdict::Refused(format!("{other:?}")),
    };
    (object, place, Box::new(check))
}

/// The verdict of the plain verifier, which shares no code of the check with the other.
fn plainly(keys: &str, object: &[u8]) -> Result<Vec<usize>, plain::Refusal> {
    let id = file("two-layer", "id", keys).try_into().unwrap();
    let list = plain::register::open(&file("two-layer", "header", keys), &id).unwrap();
    let terms = plain_terms(&pins_module().iter().find(|p| p.class == object[0]).unwrap().pin).unwrap();
    let message = [&[0, CONTEXT.len() as u8], CONTEXT, &BODY].concat();
    let tables = [plain::tables::load(&terms).unwrap()];
    plain::aggregate::verify(&list, &tables, &message, object, plain::aggregate::Need::AtLeast(1))
}

#[test]
fn anyone_makes_a_second_aggregate() {
    for (keys, name, count) in STORED {
        let (first, place, check) = stored(keys, name);
        let (second, trials) = last_nonce(&first, place, |x| check(&BODY, x));
        let Verdict::Signers(signers) = check(&BODY, &first) else { panic!("the stored aggregate fails") };
        println!(
            "two layers, system {}, {} signers: a second aggregate at trial {trials}",
            first[0],
            signers.len()
        );
        assert_eq!(trials, count);
        assert!((1..=4).contains(&first.iter().zip(&second).filter(|(a, b)| a != b).count()));
        assert_eq!(plainly(keys, &second), Ok(signers.clone()));
        assert_eq!(check(&BODY, &second), Verdict::Signers(signers));
        assert_eq!(check(b"another message", &second), Verdict::Grinding);
    }
}

#[test]
fn the_nonce_before_the_last_needs_a_new_round() {
    let (first, place, check) = stored("256", "16");
    let changed = nonce_before(&first, place, |x| check(&BODY, x));
    let verdict = check(&BODY, &changed);
    println!("two layers, system 16, the nonce before the last: {verdict:?}");
    assert_eq!(verdict, Verdict::Refused("Proof(Check(OpeningFinal))".into()));
    assert!(plainly("256", &changed).is_err());
}
