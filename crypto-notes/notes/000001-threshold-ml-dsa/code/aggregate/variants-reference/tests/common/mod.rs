//! What the tests and the demo share: term lists, and one way to run a case of the shared vectors.
#![allow(dead_code, reason = "each target uses a part")]
use aggregate_variants_reference::header::{Header, Need, Version, open};
use aggregate_variants_reference::inner_hash::Seven;
use aggregate_variants_reference::message::{PairList, formed};
use aggregate_variants_reference::ring::Ask;
use aggregate_variants_reference::system::{System, systems};
use aggregate_variants_reference::tables::{Tied, load};
use aggregate_variants_reference::{Checked, any, level3, ring, tree};
use aggregate_vectors::{Json, Text, cases, changed, entries, file, pairs};
use aggregate_verify::prover;
use shared::binary::{E, E4};
use shared::{Checks, words_of};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The folders of the four forms.
pub const FORMS: [&str; 4] = ["ring", "tree", "level3", "any-keys"];

/// f(0), ..., f(jobs - 1), on at most this many threads.
pub fn spread<T: Send>(threads: usize, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let take = || Some(next.fetch_add(1, Ordering::Relaxed)).filter(|&i| i < jobs);
    let work = || std::iter::from_fn(take).map(|i| (i, f(i))).collect::<Vec<_>>();
    let threads = threads.min(std::thread::available_parallelism().map_or(1, usize::from));
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let started: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        started.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

pub fn point(n: u64, first: u64) -> Vec<E4> {
    (0..n).map(|i| E::from_words(&[0, 1, 2, 3].map(|l| 4 * i + first + l))).collect()
}
pub fn seven(bytes: &[u8]) -> Seven {
    words_of(bytes).try_into().unwrap()
}
pub fn counting() -> Seven {
    seven(&(0..56).collect::<Vec<u8>>())
}
pub fn slices(list: &[Vec<u8>]) -> Vec<&[u8]> {
    list.iter().map(|x| &x[..]).collect()
}

/// The plain term list of a system. aggregate-verify expands it, and load ties it to the printed key.
pub fn term_list(s: &System) -> Vec<u8> {
    let outer = [prover::pins_ring(), prover::pins_tree(), prover::pins(), prover::any::pins()];
    let pin = match s.byte {
        Some(byte) => &outer.into_iter().flatten().find(|p| p.class == byte).unwrap().pin,
        None => &prover::pins_middle()[systems().iter().skip(44).position(|m| m.class == s.class).unwrap()],
    };
    prover::plain_terms(pin).unwrap()
}
/// One system for each of the 25 lists: the small ones, each of which shares its list with the next, and the middle.
pub fn one_for_each_list() -> Vec<System> {
    systems().into_iter().enumerate().filter(|(i, _)| i % 2 == 0 || *i >= 44).map(|x| x.1).collect()
}
/// The lists that the cases need.
pub fn lists() -> &'static [Tied] {
    static LISTS: OnceLock<Vec<Tied>> = OnceLock::new();
    let used = |s: &System| match s.byte {
        Some(byte) => [17, 21, 25, 157, 165, 173, 61, 29, 109, 141].contains(&byte),
        None => s.class[0] < 14,
    };
    LISTS.get_or_init(|| {
        let all: Vec<System> = one_for_each_list().into_iter().filter(used).collect();
        spread(4, all.len(), |i| load(&term_list(&all[i])).unwrap())
    })
}

pub fn version(form: &str) -> Version {
    [Version::Ring, Version::Tree, Version::Level3][FORMS.iter().position(|f| *f == form).unwrap()]
}
fn message(text: &Text) -> Checked<Vec<u8>> {
    let last = [("sha512", 3), ("sha3-512", 10), ("shake256", 12)].iter().find(|f| f.0 == text.form);
    formed(last.map(|f| f.1), &text.ctx, &text.body)
}
fn weight(header: &Header, indices: impl Iterator<Item = usize>) -> u64 {
    indices.map(|i| header.weights()[i]).sum()
}

/// What a case gives: the numbers of an acceptance as the case lists them, or a refusal.
pub fn run(form: &str, case: &Json, checks: &mut Checks) -> Checked<Vec<usize>> {
    let bytes = changed(form, "aggregate", case);
    if form == "any-keys" {
        let owned = entries(cases(form).get("key_seed").index() as u64, case.get("entries"));
        let messages: Vec<Vec<u8>> = owned.iter().map(|e| message(&e.1)).collect::<Checked<_>>()?;
        let all: Vec<any::Entry> = owned.iter().zip(&messages).map(|(e, m)| (&e.0[..], &m[..])).collect();
        return any::verify(lists(), &all, &bytes, checks).map(|_| vec![]);
    }
    if !case.get("lists").list().is_empty() {
        let name = case.get("header").text();
        let header = open(version(form), &file(form, "header", name), &file(form, "id", name))?;
        let owned =
            |l: &Json| pairs(form, l).iter().map(|(i, m)| (*i as usize, message(m).unwrap())).collect();
        let owned: Vec<Vec<(usize, Vec<u8>)>> = case.get("lists").list().iter().map(owned).collect();
        let pairs: Vec<Vec<(usize, &[u8])>> =
            owned.iter().map(|l| l.iter().map(|(i, m)| (*i, &m[..])).collect()).collect();
        let all: Vec<PairList> = pairs.iter().map(|l| &l[..]).collect();
        ring::verify(&header, lists(), Ask::Each(&all), &bytes, checks)?;
        let weights = pairs.iter().map(|l| weight(&header, l.iter().map(|p| p.0)) as usize);
        return Ok(pairs.iter().map(Vec::len).chain(weights).collect());
    }
    let header =
        open(version(form), &changed(form, "header", case), &file(form, "id", case.get("id").text()))?;
    let (m, need) = (message(&Text::of_case(case))?, case.get("need").list());
    let need = match need[0].text() {
        "at_least" => Need::AtLeast(need[1].index() as u64),
        _ => Need::Above(need[1].index() as u32, need[2].index() as u32),
    };
    let set = match form {
        "ring" => ring::verify(&header, lists(), Ask::One(&m, need), &bytes, checks),
        "tree" => tree::verify(&header, lists(), (&m, need, case.get("max_depth").index()), &bytes, checks),
        _ => level3::verify(&header, lists(), (&m, need), &bytes, checks),
    }?;
    let weight = weight(&header, set.iter().copied()) as usize;
    Ok(vec![set.len(), weight, set[0], set[set.len() - 1], set.iter().sum()])
}
