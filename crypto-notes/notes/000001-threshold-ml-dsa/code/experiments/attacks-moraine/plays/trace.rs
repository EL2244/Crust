//! Which words of an outer proof the verifier's transcript absorbs. The shared vectors hold 26 accepted aggregates
//! under 19 of the 56 systems, and three of them are checked by both calls. A probe notes the words that are absorbed,
//! those taken as opened rows or siblings, and the place of each nonce in its block. Then one bit of each word and of
//! each nonce is changed in turn. The trace covers the proof. The bytes before it belong to the statement.
#[path = "../../../aggregate/verify/tests/common/mod.rs"]
mod common;
use aggregate_vectors::{Json, Text, cases, entries, file};
use aggregate_verify::*;
use attacks_moraine::report;
use common::*;
use rayon::prelude::*;
use std::collections::BTreeSet;

fn trace(form: &str, name: &str, check: impl Fn(&[u8]) -> Result<(), Refusal> + Sync) {
    let bytes = file(form, "aggregate", name);
    probe::start();
    check(&bytes).unwrap();
    let seen = probe::SEEN.take().unwrap();
    let of = |kind: char| seen.iter().filter(move |x| x.0 == kind).map(|x| (x.1, x.2));
    let ((start, words), block) = (of('p').next().unwrap(), of('b').map(|x| x.1).sum::<usize>());
    let places = |kind: char| -> BTreeSet<usize> {
        let inside = of(kind).filter(|x| start <= x.0 && x.0 < start + 8 * words);
        inside.flat_map(|x| (0..x.1).map(move |i| (x.0 - start) / 8 + i)).collect()
    };
    let (absorbed, opened) = (places('a'), places('o'));
    let apart: BTreeSet<usize> = (block..words).filter(|i| !absorbed.contains(i)).collect();
    // The nonces must follow one another from bit 0 into the last word of their block.
    let end = of('n').try_fold(0, |at, x| (x.0 == at).then_some(at + x.1));
    let changed = |bit: usize| {
        let mut other = bytes.clone();
        other[bytes.len() - 8 * words + bit / 8] ^= 1 << (bit % 8);
        check(&other)
    };
    let verdicts: Vec<_> = (0..words).into_par_iter().map(|i| changed(64 * i + i % 64)).collect();
    let nonces: Vec<_> = of('n').collect();
    let taken = verdicts.iter().filter(|v| v.is_ok()).count()
        + nonces.par_iter().filter(|x| changed(x.0).is_ok()).count();
    let path = Err(Refusal::Proof(Failure::Check(Check::Merkle)));
    let outcome = format!(
        "{words} words, {block} filled by {} nonces ({}), {} absorbed, {} others; these are the rows and siblings: \
         {}; a path refuses each: {}; changes accepted: {taken}",
        nonces.len(),
        end.is_some_and(|bits| bits.div_ceil(64) == block),
        absorbed.len(),
        apart.len(),
        apart == opened,
        apart.iter().all(|&i| verdicts[i] == path),
    );
    report(&format!("{form}, system {}, aggregate {name}", bytes[0]), &outcome, "")
}
/// The first accepted case of each stored aggregate, among the cases under this key.
fn accepted<'a>(all: &'a Json, key: &str) -> Vec<&'a Json> {
    let mut names = BTreeSet::new();
    let whole =
        |c: &&Json| c.get("verdict").text() == "accept" && c.get("aggregate_changes").list().is_empty();
    all.get(key).list().iter().filter(whole).filter(|c| names.insert(c.get("aggregate").text())).collect()
}
macro_rules! on_one_message {
    ($folder:literal, $form:ident $(, $depth:expr)?) => {
        for c in accepted(&cases($folder), "cases") {
            let header = file($folder, "header", c.get("header").text());
            let header = $form::open(&header, &id($folder, c.get("id").text())).unwrap();
            let (systems, m) = ($form::load_for(&header), message(&Text::of_case(c)));
            let check = |b: &[u8]| $form::verify(&systems, &header, &m, b, ANY $(, $depth)?).map(|_| ());
            trace($folder, c.get("aggregate").text(), check)
        }
    };
}
macro_rules! on_pair_lists {
    ($folder:literal, $form:ident) => {
        for c in accepted(&cases($folder), "list_cases") {
            let name = c.get("header").text();
            let header = $form::open(&file($folder, "header", name), &id($folder, name)).unwrap();
            let (systems, lists) = ($form::load_for(&header), pair_lists($folder, c));
            let check = |b: &[u8]| $form::verify_each(&systems, &header, &lists, b).map(|_| ());
            trace($folder, c.get("aggregate").text(), check)
        }
    };
}

#[test]
fn only_rows_and_paths_stay_outside() {
    on_one_message!("two-layer", two_layer);
    on_one_message!("ring", ring);
    on_pair_lists!("two-layer", two_layer);
    on_pair_lists!("ring", ring);
    on_one_message!("tree", tree, 32);
    on_one_message!("level3", level3);
    let (all, systems) = (cases("any-keys"), any_keys::load());
    for c in accepted(&all, "cases") {
        let listed = entries(all.get("key_seed").number().unwrap(), c.get("entries"));
        let held: Vec<_> = listed.iter().map(|(key, t)| entry(key, t).unwrap()).collect();
        let held: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
        trace("any-keys", c.get("aggregate").text(), |b| any_keys::verify(&systems, &held, b))
    }
}
