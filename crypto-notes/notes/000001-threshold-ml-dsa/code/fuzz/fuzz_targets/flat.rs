//! Objects and headers of flat Moraine in eight forms. The verifier and the reference verifier give the same signers
//! or the same kind of refusal.
#![no_main]
use aggregate_flat_reference::class::{Category, Form};
use aggregate_flat_reference::flat::{self, Messages};
use aggregate_flat_reference::{keys, registered, tables::Tables};
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use {
    aggregate_flat_verify as one, aggregate_flat_verify_203 as three,
    aggregate_flat_verify_registered as listed,
};

/// Folder and name of each set; the last two have headers.
const SETS: [(&str, &str); 8] = [
    ("flat-verify", "no-digest"),
    ("flat-verify", "digest"),
    ("flat-verify", "no-digest-small"),
    ("flat-verify", "digest-small"),
    ("flat-verify-203", "whole"),
    ("flat-verify-203", "half"),
    ("flat-verify-203", "registered"),
    ("flat-verify-registered", "registered"),
];
/// The keys as each program holds them, the tables of the reference, and the message and identifier of each set.
type State = (one::Held, three::Held, keys::Held, Tables, Vec<[Vec<u8>; 2]>);

fn valid() -> (State, Vec<Vec<u8>>) {
    let path = |name: String| format!("{}/../aggregate/{name}", env!("CARGO_MANIFEST_DIR"));
    let file = |name| std::fs::read(path(name)).unwrap();
    let value = |(folder, name), line| {
        let lines = harness::vectors::read(path(format!("{folder}/vectors/{name}.txt")));
        lines.iter().find(|l| l.0 == line).map_or(Vec::new(), |l| harness::unhex(&l.1))
    };
    let key =
        |i| Signer::from_seed(Set::MlDsa65, &Seeds::Fixed("vectors").get("flat/key", i, 0)).public_key();
    let list: Vec<[u8; 1952]> = (0..64).map(|i| key(i).try_into().unwrap()).collect();
    let [terms, constants] = ["terms", "constants"].map(|t| file(format!("flat-verify/tables/slot-{t}.dat")));
    let state = (
        one::Held::hold(&list, &one::Serial).unwrap(),
        three::Held::hold(&list, &three::Serial).unwrap(),
        keys::hold(&Vec::from_iter(list.iter().map(|k| &k[..]))).unwrap(),
        Tables::load(&terms, &constants).unwrap(),
        SETS.map(|set| [value(set, "message"), value(set, "id")]).into(),
    );
    let objects = SETS.map(|(folder, name)| file(format!("{folder}/data/{name}.dat")));
    (state, [&objects[..], &[value(SETS[6], "header"), value(SETS[7], "header")]].concat())
}

fn kind<E: std::fmt::Debug>(x: Result<Vec<usize>, E>) -> Result<Vec<usize>, String> {
    x.map_err(|e| format!("{e:?}").split('(').next().unwrap().into())
}

fn test((held1, held3, held, tables, texts): &State, all: &[Vec<u8>], k: usize, b: Vec<u8>) {
    let set = if k < 8 { k } else { k - 2 };
    let ([m, id], object) = (&texts[set], if k < 8 { &b } else { &all[set] });
    let header = if k < 8 { &all[set.max(6) + 2] } else { &b };
    let ours = match set {
        0..4 => {
            use one::Kind::*;
            let form = [NoDigest, WithDigest, NoDigestSmall, WithDigestSmall][set];
            kind(one::verify(form, held1, one::Messages::One(m), object, &one::Serial))
        }
        4 | 5 => {
            let form = [three::Kind::Whole, three::Kind::Half][set - 4];
            kind(three::verify(form, held3, three::Messages::One(m), object, &three::Serial))
        }
        6 => kind(three::registered::verify(id, header, m, object, &three::Serial)),
        _ => kind(listed::registered::verify(id, header, m, object, &listed::Serial)),
    };
    let theirs = match set {
        0..6 => {
            let first = Form::Whole1 { digest: set % 2 == 1, small: set > 1 };
            let form = [first, first, first, first, Form::Whole3, Form::Half3][set];
            flat::verify(form, held, tables, Messages::One(m), object)
        }
        _ => registered::verify([Category::Three, Category::One][set - 6], (id, header), tables, m, object),
    };
    assert_eq!(ours, kind(theirs));
    assert_eq!(ours.is_ok(), b == all[k]);
}

crates_fuzz::target!(valid, test);
