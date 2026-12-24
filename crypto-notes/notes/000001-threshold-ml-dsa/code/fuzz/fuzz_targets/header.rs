//! Headers of two-layer Moraine, each under its own identifier, checked against the two reference verifiers.
#![no_main]
use aggregate_variants_reference::header::{self, Version};
use aggregate_verify::{Header, Id, OpenError, level3, ring, tree, two_layer};

type State = ();
type Open = fn(&[u8], &Id) -> Result<Header, OpenError>;
const FORMS: [(&str, Open); 4] =
    [("two-layer", two_layer::open), ("ring", ring::open), ("tree", tree::open), ("level3", level3::open)];

fn valid() -> (State, Vec<Vec<u8>>) {
    let of = |name| FORMS.map(|form| aggregate_vectors::file(form.0, "header", name));
    ((), [of("256"), of("253")].concat())
}

fn test(_: &State, all: &[Vec<u8>], k: usize, bytes: Vec<u8>) {
    let id = aggregate_reference::register::identifier(&bytes[..bytes.len() / 8 * 8]);
    let ours = FORMS[k % 4].1(&bytes, &Id::trusted(&id).unwrap());
    let theirs = match k % 4 {
        0 => aggregate_reference::register::open(&bytes, &id).map(drop).map_err(|e| format!("{e:?}")),
        form => {
            let version = [Version::Ring, Version::Tree, Version::Level3][form - 1];
            header::open(version, &bytes, &id).map(drop).map_err(|e| format!("{e:?}"))
        }
    };
    assert_eq!(ours.as_ref().map(drop).map_err(|e| format!("{e:?}")), theirs);
    assert!(ours.map_or(bytes != all[k], |header| header.to_bytes() == bytes));
}

crates_fuzz::target!(valid, test);
