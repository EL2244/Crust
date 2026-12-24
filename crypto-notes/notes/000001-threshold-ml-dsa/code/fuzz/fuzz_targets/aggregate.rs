//! Aggregates of two-layer Moraine in four forms. The build with the feature vector agrees with the portable build;
//! the reference verifiers return the same signers or the same kind of refusal.
#![no_main]
use aggregate_reference::{aggregate, register, tables as module};
use aggregate_variants_reference::{header, level3, ring, tables, tree};
use aggregate_vectors::file;
use aggregate_verify::prover;
use std::num::NonZeroU64;
use std::sync::OnceLock;

/// The form, the header and the aggregate.
const CASES: [(&str, &str, &str); 8] = [
    ("two-layer", "256", "16"),
    ("two-layer", "253", "four"),
    ("two-layer", "253", "cheat-bitmap-first"),
    ("ring", "256", "17"),
    ("ring", "253", "cheat-acc-one"),
    ("tree", "256", "157"),
    ("tree", "253", "cheat-below-claimed"),
    ("level3", "256", "61"),
];
type Verify = Box<dyn Fn(&[u8]) -> Result<Vec<usize>, String>>;
type State = Vec<[Verify; 3]>;

macro_rules! build {
    ($name:ident, $build:ident) => {
        fn $name(form: &'static str, list: &str) -> Verify {
            use $build::{Id, Message, Need, level3, ring, tree, two_layer};
            let (bytes, id) = (file(form, "header", list), Id::trusted(&file(form, "id", list)).unwrap());
            let (m, need) = (Message::new(b"cases", &[0x5e; 32]).unwrap(), Need::AtLeast(NonZeroU64::MIN));
            let open = match form {
                "two-layer" => two_layer::open,
                "ring" => ring::open,
                "tree" => tree::open,
                _ => level3::open,
            };
            let h = open(&bytes, &id).unwrap();
            let wide = [two_layer::load_for, ring::load_for][(form == "ring") as usize](&h);
            let other = [tree::load_for, level3::load_for][(form == "level3") as usize](&h);
            Box::new(move |b| {
                let signers = match form {
                    "two-layer" => two_layer::verify(&wide, &h, &m, b, need),
                    "ring" => ring::verify(&wide, &h, &m, b, need),
                    "tree" => tree::verify(&other, &h, &m, b, need, tree::DEFAULT_DEPTH),
                    _ => level3::verify(&other, &h, &m, b, need),
                };
                signers.map(|x| x.indices().map(|i| i as usize).collect()).map_err(|e| format!("{e:?}"))
            })
        }
    };
}
build!(vector, aggregate_verify);
build!(portable, aggregate_verify_portable);

/// Loads term lists, each on its own thread.
fn lists<T: Send>(plain: impl Iterator<Item = Option<Vec<u8>>>, load: fn(&[u8]) -> Option<T>) -> Vec<T> {
    std::thread::scope(|scope| {
        let all: Vec<_> = plain.map(|list| scope.spawn(move || load(&list?))).collect();
        all.into_iter().map(|list| list.join().unwrap().unwrap()).collect()
    })
}

/// The lists are those of all systems that a header of up to 256 keys admits.
fn reference(form: &'static str, list: &str) -> Verify {
    static MODULE: OnceLock<Vec<module::Tied>> = OnceLock::new();
    static OTHERS: OnceLock<Vec<tables::Tied>> = OnceLock::new();
    let pins = [prover::pins_module(), prover::pins_ring(), prover::pins_tree(), prover::pins()];
    let pin = |byte| &pins.into_iter().flatten().find(|p| p.class == byte).unwrap().pin;
    let (bytes, id, m) =
        (file(form, "header", list), file(form, "id", list), [b"\0\x05cases", &[0x5e; 32][..]].concat());
    if form == "two-layer" {
        let h = register::open(&bytes, &id.try_into().unwrap()).unwrap();
        let plain = [16, 20].map(pin).map(prover::plain_terms);
        let lists = MODULE.get_or_init(|| lists(plain.into_iter(), module::load));
        let verify = move |b: &_| aggregate::verify(&h, lists, &m, b, aggregate::Need::AtLeast(1));
        return Box::new(move |b| verify(b).map_err(|e| format!("{e:?}")));
    }
    let version = match form {
        "ring" => header::Version::Ring,
        "tree" => header::Version::Tree,
        _ => header::Version::Level3,
    };
    let (h, need) = (header::open(version, &bytes, &id).unwrap(), header::Need::AtLeast(1));
    let own = [17, 21, 61, 157, 161, 165].map(pin).into_iter().chain(&prover::pins_middle()[..1]);
    let lists = OTHERS.get_or_init(|| lists(own.map(prover::plain_terms), tables::load));
    Box::new(move |b| {
        let checks = &mut Default::default();
        let set = match form {
            "ring" => ring::verify(&h, lists, ring::Ask::One(&m, need), b, checks),
            "tree" => tree::verify(&h, lists, (&m, need, 7), b, checks),
            _ => level3::verify(&h, lists, (&m, need), b, checks),
        };
        set.map_err(|e| format!("{e:?}"))
    })
}

fn valid() -> (State, Vec<Vec<u8>>) {
    let all = |(form, list, _)| [vector(form, list), portable(form, list), reference(form, list)];
    (CASES.map(all).into(), CASES.map(|c| file(c.0, "aggregate", c.2)).into())
}

fn test(state: &State, all: &[Vec<u8>], k: usize, bytes: Vec<u8>) {
    let [vector, portable, reference] = state[k].each_ref().map(|verify| verify(&bytes));
    assert_eq!(vector, portable);
    let kind =
        |x: &Result<Vec<usize>, String>| x.clone().map_err(|e| e.split('(').next().unwrap().to_string());
    assert_eq!(kind(&vector), kind(&reference), "{vector:?} {reference:?}");
    assert!(vector.is_err() || all.contains(&bytes));
    assert!(vector.is_ok() || bytes != all[k] || CASES[k].2.starts_with("cheat"));
}

crates_fuzz::target!(valid, test);
