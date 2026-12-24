//! The checks of the outer proof, against the stored cases of all five forms and against a forger with no witness.
#[path = "../../../aggregate/verify/tests/common/mod.rs"]
mod common;
use aggregate_reference::aggregate as second;
use aggregate_vectors::{Json, Text, cases, changed, entries, file, pairs};
use aggregate_verify::{Header, Id, Message, Need, Signers, any_keys, level3, prover, ring, tree, two_layer};
use attacks_moraine::*;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::ops::Range;

/// A key and a message. All stored headers take their keys from one seed, so an index names a key.
type Pair = (Vec<u8>, Vec<u8>);
fn pair(index: usize, message: &[u8]) -> Pair {
    (index.to_le_bytes().to_vec(), message.to_vec())
}
/// A case that must pass, or that a test of the proof must refuse, with the pairs returned or the name of the refusal.
struct Run {
    name: String,
    honest: bool,
    got: Result<Vec<Pair>, String>,
}
fn run<E: Debug>(form: &str, verdict: impl Fn(&Json) -> Result<Vec<Pair>, E> + Sync) -> Vec<Run> {
    let all = cases(form);
    let all: Vec<_> = ["cases", "list_cases"].iter().flat_map(|k| all.get(k).list()).collect();
    let test = |e: E| format!("{e:?}").replace("Proof", "").replace("Check", "").replace(['(', ')', '"'], "");
    let one = |c: &&Json| {
        let (name, honest) = (c.get("case").text().into(), c.get("verdict").text() == "accept");
        Run { name, honest, got: verdict(c).map_err(test) }
    };
    all.par_iter().filter(|c| matches!(c.get("verdict").text(), "accept" | "Proof")).map(one).collect()
}
/// The same for a form with a header. Systems are loaded once for each size class.
fn listed<S: Sync>(
    form: &str,
    (open, load): (common::Open, fn(&Header) -> S),
    verdict: impl Fn(&S, &Header, &Json, &[u8]) -> Result<Vec<Signers>, aggregate_verify::Refusal> + Sync,
) -> Vec<Run> {
    let mut loaded = BTreeMap::new();
    for name in cases(form).get("headers").list().iter().map(|h| h.get("name").text()) {
        let h = open(&file(form, "header", name), &common::id(form, name)).unwrap();
        loaded.entry(prover::lc(&h)).or_insert_with(|| load(&h));
    }
    run(form, |c| {
        let named = if c.get("id").text().is_empty() { "header" } else { "id" };
        let h = open(&changed(form, "header", c), &common::id(form, c.get(named).text())).unwrap();
        let got = verdict(&loaded[&prover::lc(&h)], &h, c, &changed(form, "aggregate", c));
        got.map(|all| {
            all.iter().flat_map(Signers::pairs).map(|p| pair(p.0 as usize, prover::bytes_of(&p.1))).collect()
        })
    })
}
fn tied(byte: u8) -> aggregate_reference::tables::Tied {
    let pin = prover::pins_module().iter().find(|p| p.class == byte).unwrap();
    aggregate_reference::tables::load(&prover::plain_terms(&pin.pin).unwrap()).unwrap()
}

/// Prints the cases that pass and should not. The adversary's part lies in the stored objects. A case that returns no
/// other pair than the honest cases do shows a second encoding, saved work or a false claim, and no forgery.
#[test]
fn stored() {
    let (one, need) = (|c: &Json| common::message(&Text::of_case(c)), common::need);
    let on_lists = |c: &Json| !c.get("lists").list().is_empty();
    let main = listed("two-layer", (two_layer::open, two_layer::load_for), |s, h, c, b| match on_lists(c) {
        true => two_layer::verify_each(s, h, &common::pair_lists("two-layer", c), b),
        false => two_layer::verify(s, h, &one(c), b, need(c)).map(|x| vec![x]),
    });
    let ring = listed("ring", (ring::open, ring::load_for), |s, h, c, b| match on_lists(c) {
        true => ring::verify_each(s, h, &common::pair_lists("ring", c), b),
        false => ring::verify(s, h, &one(c), b, need(c)).map(|x| vec![x]),
    });
    let tree = listed("tree", (tree::open, tree::load_for), |s, h, c, b| {
        tree::verify(s, h, &one(c), b, need(c), c.get("max_depth").index() as u8).map(|x| vec![x])
    });
    let high = listed("level3", (level3::open, level3::load_for), |s, h, c, b| {
        level3::verify(s, h, &one(c), b, need(c)).map(|x| vec![x])
    });
    let (seed, systems) = (cases("any-keys").get("key_seed").number().unwrap(), any_keys::load());
    let any = run("any-keys", |c| {
        let listed = entries(seed, c.get("entries"));
        let held: Vec<_> = listed.iter().map(|(key, t)| common::entry(key, t).unwrap()).collect();
        let held: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
        let got = any_keys::verify(&systems, &held, &changed("any-keys", "aggregate", c));
        got.map(|()| listed.iter().map(|x| (x.0.clone(), x.1.formatted())).collect())
    });
    let tables: Vec<_> = [16, 20, 24, 28, 48, 52].into_par_iter().map(tied).collect();
    let again = run("two-layer", |c| {
        let named = c.get(if on_lists(c) { "header" } else { "id" }).text();
        let id = file("two-layer", "id", named).try_into().unwrap();
        let h = aggregate_reference::register::open(&changed("two-layer", "header", c), &id).unwrap();
        let (b, m) = (changed("two-layer", "aggregate", c), || Text::of_case(c).formatted());
        if !on_lists(c) {
            let got = second::verify(&h, &tables, &m(), &b, second::Need::AtLeast(1));
            return got.map(|all| all.iter().map(|&i| pair(i, &m())).collect());
        }
        let texts =
            |l| pairs("two-layer", l).iter().map(|p| (p.0 as usize, p.1.formatted())).collect::<Vec<_>>();
        let lists: Vec<_> = c.get("lists").list().iter().map(texts).collect();
        let lists: Vec<Vec<_>> = lists.iter().map(|l| l.iter().map(|p| (p.0, &p.1[..])).collect()).collect();
        let got = second::verify_each(&h, &tables, &lists.iter().map(|l| &l[..]).collect::<Vec<_>>(), &b);
        got.map(|all| all.iter().map(|p| pair(p.0, p.1)).collect())
    });

    let all = [
        ("two-layer", main),
        ("ring", ring),
        ("tree", tree),
        ("level3", high),
        ("any-keys", any),
        ("two-layer, reference", again),
    ];
    let honest = all.iter().flat_map(|x| &x.1).filter(|r| r.honest);
    let signed: BTreeSet<&Pair> = honest.flat_map(|r| r.got.as_ref().unwrap()).collect();
    for (form, runs) in &all {
        let (runs, mut refused): (Vec<_>, _) = (runs.iter().filter(|r| !r.honest).collect(), BTreeMap::new());
        runs.iter().filter_map(|r| r.got.as_ref().err()).for_each(|e| *refused.entry(e).or_insert(0) += 1);
        let passed: Vec<_> = runs.iter().filter_map(|r| Some((&r.name, r.got.as_ref().ok()?))).collect();
        let refused: Vec<_> = refused.iter().map(|(e, n)| format!("{e} {n}")).collect();
        println!("play: {form}: {} of {} pass; refused: {}", passed.len(), runs.len(), refused.join(", "));
        for (name, got) in passed {
            println!(
                "play:   {name}; pairs that no honest case returns: {}",
                got.iter().filter(|p| !signed.contains(p)).count()
            )
        }
    }
}

const BODY: &[u8] = b"no key signed this";
/// Runs a play on three systems: its target, its claim and the verdicts on bytes. The claim names the most signers that
/// the system admits among the 256 keys of a stored header. No secret key is made here, and no stored object holds the
/// message, so each index that a verifier returns is a forgery.
fn on_systems(play: impl Fn(&Target, &Claim, &dyn Fn(&[u8]) -> String)) {
    let (message, need) = (Message::new(b"", BODY).unwrap(), Need::MoreThan(2, 3));
    let on = |what: &str, form: &str, byte: u8, sets: &[Range<usize>], judge: &dyn Fn(&[u8]) -> String| {
        println!(
            "play: system {byte} ({what}), no witness, trees of zeros, linear check and test on rows met"
        );
        let target = Target::new(byte, &file(form, "header", "256"), &file(form, "id", "256"));
        let claim =
            target.claim(sets.iter().map(|r| r.clone().collect()).collect(), prover::bytes_of(&message));
        play(&target, &claim, judge)
    };
    let forged = |x: Result<Signers, _>| {
        x.map_or_else(|e| format!("{e:?}"), |s| format!("{} forged", s.indices().count()))
    };
    let (header, id) = (file("two-layer", "header", "256"), file("two-layer", "id", "256"));
    let (systems, opened) =
        (two_layer::load(&[18, 22]), two_layer::open(&header, &Id::trusted(&id).unwrap()).unwrap());
    let again = aggregate_reference::register::open(&header, &id.try_into().unwrap()).unwrap();
    let tables = [tied(18), tied(22)];
    let both = |bytes: &[u8]| {
        let two =
            second::verify(&again, &tables, prover::bytes_of(&message), bytes, second::Need::Above(2, 3));
        let two = two.map_or_else(|e| format!("{e:?}"), |s| format!("{} forged", s.len()));
        format!(
            "verify: {}; reference: {two}",
            forged(two_layer::verify(&systems, &opened, &message, bytes, need))
        )
    };
    on("one inner proof", "two-layer", 18, &[64..256], &both);
    on("four inner proofs", "two-layer", 22, &[0..64, 64..128, 128..192, 192..256], &both);
    let opened = ring::open(&file("ring", "header", "256"), &common::id("ring", "256")).unwrap();
    let systems = ring::load_for(&opened);
    on("ring digest", "ring", 19, &[16..256], &|bytes| {
        format!("verify: {}", forged(ring::verify(&systems, &opened, &message, bytes, need)))
    })
}
#[test]
fn bare() {
    on_systems(|target, claim, judge| {
        let bare = Bare::new(target, claim);
        println!("play:   nothing fitted to the last test: {}", judge(&target.bytes(claim, &bare.proof())));
        println!("play:   trials of nonces: 2^{:.1}", DESK.with_borrow(|d| d.trials as f64).log2());
        bare.fit_row();
        println!("play:   two words of an opened row fitted: {}", judge(&target.bytes(claim, &bare.proof())))
    })
}
/// The test on nonces costs the forger its trials, and the last test still stands behind it.
#[test]
fn idle() {
    on_systems(|target, claim, judge| {
        let bare = Bare::idle(target, claim);
        println!("play:   each nonce zero, with no trial: {}", judge(&target.bytes(claim, &bare.proof())))
    })
}
