//! What the tests share: messages, headers and verdicts in the words of the cases.
#![allow(dead_code, reason = "each test file uses a part")]
use aggregate_vectors::{Json, Text, file, pairs};
use aggregate_verify::*;
use core::num::NonZeroU64;

pub const ANY: Need = Need::AtLeast(NonZeroU64::MIN);

pub fn function(form: &str) -> Option<PreHash> {
    match form {
        "pure" => None,
        "sha512" => Some(PreHash::Sha512),
        "sha3-512" => Some(PreHash::Sha3_512),
        _ => Some(PreHash::Shake256),
    }
}
pub fn message(t: &Text) -> Message {
    match function(&t.form) {
        None => Message::new(&t.ctx, &t.body).unwrap(),
        Some(f) => Message::prehashed(&t.ctx, f, t.body[..].try_into().unwrap()).unwrap(),
    }
}
pub fn id(form: &str, name: &str) -> Id {
    Id::trusted(&file(form, "id", name)).unwrap()
}
pub fn need(case: &Json) -> Need {
    let x = case.get("need").list();
    match x[0].text() {
        "at_least" => Need::AtLeast(NonZeroU64::new(x[1].number().unwrap()).unwrap()),
        _ => Need::MoreThan(x[1].index() as u32, x[2].index() as u32),
    }
}
/// A refusal as the cases write it: its name, and the failure of a refused proof.
pub fn words(r: Refusal) -> (String, String) {
    match r {
        Refusal::Proof(Failure::Check(c)) => ("Proof".into(), format!("{c:?}")),
        Refusal::Proof(other) => ("Proof".into(), format!("{other:?}")),
        other => (format!("{other:?}"), String::new()),
    }
}
/// Runs jobs on all cores.
pub struct Threads;
impl Runner for Threads {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        let n = std::thread::available_parallelism().map_or(1, usize::from);
        std::thread::scope(|s| (0..n).for_each(|t| drop(s.spawn(move || (t..jobs).step_by(n).for_each(f)))))
    }
}

/// The calls that open headers, with the folder, the version byte and the most keys of each form.
pub type Open = fn(&[u8], &Id) -> Result<Header, OpenError>;
pub const LISTED: [(&str, u64, u64, Open); 4] = [
    ("two-layer", 0x7d, 16_128, two_layer::open),
    ("ring", 0x77, 16_320, ring::open),
    ("tree", 0x6f, 16_384, tree::open),
    ("level3", 0x6b, 1024, level3::open),
];
/// The words of a header of n keys with these weights (none for weights of 1), with zero top and salt.
pub fn header_words(version: u64, n: u64, weights: &[u64]) -> Vec<u64> {
    let first = version | u64::from(weights.is_empty()) << 8 | n << 32;
    [&[first][..], &[0; 14], weights].concat()
}
pub fn bytes_of(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
/// Opens a header under its own identifier.
pub fn opened(open: Open, words: &[u64]) -> Result<Header, OpenError> {
    let id = aggregate_hash::list_id(&aggregate_hash::One, words);
    open(&bytes_of(words), &Id::trusted(&bytes_of(&id)).unwrap())
}
/// An entry of an aggregate for unregistered keys.
pub fn entry(key: &[u8], t: &Text) -> Result<(any_keys::Key, any_keys::Message), &'static str> {
    let key = any_keys::Key::new(key).map_err(|_| "key KeyLength")?;
    let message = match function(&t.form) {
        None => any_keys::Message::new(&t.ctx, &t.body),
        Some(f) => any_keys::Message::prehashed(&t.ctx, f, t.body[..].try_into().unwrap()),
    };
    Ok((key, message.map_err(|_| "message TooLong")?))
}
/// The pair lists of a case.
pub fn pair_lists(form: &str, case: &Json) -> Vec<PairList> {
    let list = |l| PairList::new(pairs(form, l).iter().map(|p| (p.0, message(&p.1)))).unwrap();
    case.get("lists").list().iter().map(list).collect()
}
