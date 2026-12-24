//! What the tests and the demo share: the files that the other verifier publishes, read as data.
#![allow(dead_code, reason = "each target uses a part")]
pub mod names;

use aggregate_flat_reference::class::{Category, Form};
use aggregate_flat_reference::flat::{self, Messages};
use aggregate_flat_reference::keys::{Held, hold};
use aggregate_flat_reference::tables::Tables;
use aggregate_flat_reference::{Check, Checked, registered};
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use harness::unhex;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The path of a file under code/aggregate.
pub fn path(name: &str) -> String {
    format!("{}/../{name}", env!("CARGO_MANIFEST_DIR"))
}
/// The two shipped diagrams.
pub fn diagrams() -> [Vec<u8>; 2] {
    ["terms", "constants"].map(|t| std::fs::read(path(&format!("flat-verify/tables/slot-{t}.dat"))).unwrap())
}
pub fn tables() -> &'static Tables {
    static LOADED: OnceLock<Tables> = OnceLock::new();
    LOADED.get_or_init(|| {
        let [terms, constants] = diagrams();
        Tables::load(&terms, &constants).unwrap()
    })
}
/// f(0), ..., f(jobs - 1), on the machine's threads.
pub fn spread<T: Send>(jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let take = || Some(next.fetch_add(1, Ordering::Relaxed)).filter(|&i| i < jobs);
    let work = || std::iter::from_fn(take).map(|i| (i, f(i))).collect::<Vec<_>>();
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let started: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        started.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}
/// The signer at an index, from a public ML-DSA crate.
pub fn signer(label: &'static str, index: usize) -> Signer {
    Signer::from_seed(Set::MlDsa65, &Seeds::Fixed(label).get("flat/key", index, 0))
}
pub fn keys(label: &'static str, n: usize) -> Vec<Vec<u8>> {
    spread(n, |i| signer(label, i).public_key())
}
pub fn slices(list: &[Vec<u8>]) -> Vec<&[u8]> {
    list.iter().map(|x| &x[..]).collect()
}
/// The indices of s signers, spread over n keys.
pub fn signers(s: usize, n: usize) -> Vec<usize> {
    (0..s).map(|j| j * n / s).collect()
}

/// A form, on held or on registered keys.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Held(Form),
    Registered(Category),
}
const fn whole1(digest: bool, small: bool) -> Kind {
    Kind::Held(Form::Whole1 { digest, small })
}
/// The eight forms, each with the set that stands for it on 64 keys.
pub const KINDS: [Kind; 8] = [
    whole1(false, false),
    whole1(true, false),
    whole1(false, true),
    whole1(true, true),
    Kind::Held(Form::Whole3),
    Kind::Held(Form::Half3),
    Kind::Registered(Category::Three),
    Kind::Registered(Category::One),
];
/// The published sets: folder, name, form, keys and signers. The first eight follow KINDS.
pub const SETS: [(&str, &str, Kind, usize, usize); 14] = [
    ("flat-verify", "no-digest", KINDS[0], 64, 43),
    ("flat-verify", "digest", KINDS[1], 64, 43),
    ("flat-verify", "no-digest-small", KINDS[2], 64, 43),
    ("flat-verify", "digest-small", KINDS[3], 64, 43),
    ("flat-verify-203", "whole", KINDS[4], 64, 43),
    ("flat-verify-203", "half", KINDS[5], 64, 43),
    ("flat-verify-203", "registered", KINDS[6], 64, 43),
    ("flat-verify-registered", "registered", KINDS[7], 64, 43),
    ("flat-verify", "no-digest-12", KINDS[0], 12, 9),
    ("flat-verify", "digest-12", KINDS[1], 12, 9),
    ("flat-verify-203", "half-12", KINDS[5], 12, 9),
    ("flat-verify-registered", "registered-12", KINDS[7], 12, 9),
    ("flat-verify", "digest-small-256", KINDS[3], 256, 171),
    ("flat-verify", "unrounded", KINDS[1], 1024, 1024),
];

/// What a verifier holds for one list.
pub enum Verifier {
    Held(Form, Held),
    Registered(Category, Vec<u8>, Vec<u8>),
}
impl Verifier {
    pub fn verify(&self, message: &[u8], object: &[u8]) -> Checked<Vec<usize>> {
        match self {
            Self::Held(form, held) => flat::verify(*form, held, tables(), Messages::One(message), object),
            Self::Registered(c, id, cb) => registered::verify(*c, (id, cb), tables(), message, object),
        }
    }
    pub fn failed(&self, message: &[u8], object: &[u8]) -> Checked<Vec<Check>> {
        match self {
            Self::Held(form, held) => {
                flat::failed_checks(*form, held, tables(), Messages::One(message), object)
            }
            Self::Registered(c, id, cb) => registered::failed_checks(*c, (id, cb), tables(), message, object),
        }
    }
}

/// A published set.
pub struct Vector {
    pub name: String,
    pub kind: Kind,
    pub keys: Vec<Vec<u8>>,
    pub verifier: Verifier,
    pub signers: Vec<usize>,
    pub message: Vec<u8>,
    pub object: Vec<u8>,
    /// The name of a change or a cheat, the object, and the checks that the other verifier names in its two orders.
    pub refused: Vec<(String, Vec<u8>, [String; 2])>,
}
/// Reads set i, and holds its keys and objects against the digests in its file.
pub fn vector(i: usize) -> Vector {
    let (folder, name, kind, n, s) = SETS[i];
    let lines = harness::vectors::read(path(&format!("{folder}/vectors/{name}.txt")));
    let value = |name: &str| unhex(&lines.iter().find(|l| l.0 == name).unwrap().1);
    let file = |name: &str, digest: &[u8]| {
        let bytes = std::fs::read(path(&format!("{folder}/data/{name}.dat"))).unwrap();
        assert_eq!(harness::vectors::digest(&bytes)[..], *digest, "{name}");
        bytes
    };
    // On 12 keys the last one repeats the first.
    let mut keys = keys("vectors", n);
    if n == 12 {
        keys[11] = keys[0].clone()
    }
    assert_eq!(harness::vectors::digest(&keys.concat())[..], value("keys digest"));
    let verifier = match kind {
        Kind::Held(form) => Verifier::Held(form, hold(&slices(&keys)).unwrap()),
        Kind::Registered(category) => Verifier::Registered(category, value("id"), value("header")),
    };
    let (object, mut refused) = (file(name, &value("object")), Vec::new());
    for (row, rest) in &lines {
        let (bytes, verdicts) = match row.split(' ').collect::<Vec<_>>()[..] {
            ["xor", at, mask] => {
                let mut changed = object.clone();
                changed[at.parse::<usize>().unwrap()] ^= mask.parse::<u8>().unwrap();
                (changed, &rest[..])
            }
            ["forged", cheat] => (file(&format!("{name}-{cheat}"), &unhex(&rest[..64])), &rest[65..]),
            _ => continue,
        };
        let names: Vec<&str> = verdicts.split('"').collect();
        assert!(names.len() == 5 && names[0] == "Proof(" && names[2] == "), Proof(", "{row}");
        refused.push((row.clone(), bytes, [names[1].into(), names[3].into()]))
    }
    let (name, signers, message) = (format!("{folder}/{name}"), signers(s, n), value("message"));
    Vector { name, kind, keys, verifier, signers, message, object, refused }
}
/// All sets, read once.
pub fn vectors() -> &'static [Vector] {
    static ALL: OnceLock<Vec<Vector>> = OnceLock::new();
    ALL.get_or_init(|| (0..SETS.len()).map(vector).collect())
}
