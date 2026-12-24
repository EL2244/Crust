//! Two public signatures on one nonce, once all signers are copied or repeat their bytes. No signer is corrupt, and
//! the reader holds the public key and the signatures of two runs. Keys are generated and coins come from the engine.
#[allow(dead_code)]
mod bound_support;
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
use attacks_pingo::{expect, forges, from_signatures, plain, say};
use bound_support::{
    ALL, FORMS, SEEDS, all_reply, at_once, generated, generated_plain, joined, pool, share, yes,
};
use common::bound::{Run, Step};
use mldsa::Poly;
use pingo::bound::Key;
use pingo::engine::Layout;
use pingo::key;
use rayon::prelude::*;
use std::sync::Arc;

const LAYOUT: Layout = Layout { blocks: 6, attempts: 4 };

type Signatures = Vec<Vec<u8>>;

/// The reader tries each pair. The judge counts the pairs that give s1, and tests a forgery under the first result.
fn read(name: &str, keys: [&key::Key; 3], one: &Signatures, two: &Signatures) -> usize {
    let found: Vec<[Poly; 5]> =
        one.iter().flat_map(|a| two.iter().filter_map(|b| from_signatures(a, b))).collect();
    let group = keys[0].group();
    let s1 = joined(group, keys.map(share));
    let right = found.iter().filter(|x| **x == s1).count();
    let forged = found.first().is_some_and(|x| forges(&group.public.pk, x));
    let (a, b) = (one.len(), two.len());
    say!("{name}: {a} and {b} signatures, {right} pairs give s1, forgery {}", yes(forged));
    assert_eq!((right > 0, found.len()), (forged, right));
    right
}

fn plains(keys: &[Key]) -> [&key::Key; 3] {
    [0, 1, 2].map(|p| &**keys[p].plain())
}

/// The steps of a committed block on a message. Where a signer refuses Reveal, its reply from an earlier session stands
/// in. It gives the replies to Reveal, the count of replies to Score, and a signature if the block ends in one.
fn finish(
    run: &mut Run,
    b: usize,
    commits: &[Vec<u8>],
    message: &[u8],
    earlier: &[Vec<u8>],
) -> (Vec<Vec<u8>>, usize, Option<Vec<u8>>) {
    let block = run.coordinator.committed(b, commits).unwrap();
    let (mut s, each) = run.coordinator.reveal(block, b"", message).unwrap();
    let (step, active) = (Step::Reveal(Vec::new(), message.to_vec()), run.coordinator.actives(b));
    let replies = at_once(run, &ALL, &step, &each).into_iter().enumerate();
    let sent: Vec<_> = replies.map(|(p, x)| x.unwrap_or_else(|_| earlier[p].clone())).collect();
    let each = run.coordinator.revealed(&mut s, &sent).unwrap();
    let scores = at_once(run, &active, &Step::Score, &each);
    let scored = scores.iter().flatten().count();
    let rest = || {
        let scores = scores.into_iter().collect::<Result<Vec<_>, _>>().ok()?;
        let each = run.coordinator.scored_from(&mut s, &scores, 0).ok()??.1;
        let proofs = all_reply(run, &ALL, &Step::Prove, &each)?;
        let each = run.coordinator.proved(&mut s, &proofs).unwrap()?;
        let answers = all_reply(run, &ALL, &Step::Answer, &each)?;
        run.coordinator.answered(s, &answers).unwrap()
    };
    let signature = rest();
    let pk = &run.group.values().public.pk;
    signature.iter().for_each(|x| harness::stock::assert_verifies(pk, b"", message, x));
    (sent, scored, signature)
}

/// The signatures of a whole pool, with numbers for the bytes of Name, of the request and of Commit.
fn signed(keys: &[Key], [name, request, commit]: [u64; 3], message: &[u8]) -> Signatures {
    let mut run = pool(keys, LAYOUT, [name, request]);
    (0..5).for_each(|p| run.at(p).source.1 = commit);
    let block = |b| {
        let commits = run.commits(b);
        finish(&mut run, b, &commits, message, &[]).2
    };
    (0..LAYOUT.blocks).filter_map(block).collect()
}

/// The same in the plain form, with numbers for the bytes of Name, Roots, Commit and Score.
fn signed_plain(
    keys: &[Arc<key::Key>],
    [name, roots, commit, score]: [u64; 4],
    message: &[u8],
) -> Signatures {
    let (c, mut pools, _) = plain::whole(keys, LAYOUT, SEEDS, [name, roots]);
    let block = |b: usize| {
        let (active, bytes) = (c.actives(b), |step, p, n: u64| SEEDS.get(step, p, (n << 16) + b as u64));
        let mut each = |places: &[usize], step: &dyn Fn(usize, &mut _) -> Result<Vec<u8>, _>| {
            places.iter().map(|&p| step(p, &mut pools[p])).collect::<Result<Vec<_>, pingo::Abort>>().ok()
        };
        let sent = each(&active, &|p, x| x.commit(&c.commit(b), &bytes("commit", p, commit)))?;
        let (mut s, asks) = c.reveal(c.committed(b, &sent).unwrap(), b"", message).unwrap();
        let sent = each(&ALL, &|p, x| x.reveal_for(&asks[p], &plain::approval(&keys[p], message)))?;
        let ask = c.revealed(&mut s, &sent).unwrap();
        let sent = each(&active, &|p, x| x.score(&ask, &bytes("score", p, score)))?;
        let ask = c.scored(&mut s, &sent).unwrap()?.1;
        let sent = each(&active, &|_, x| x.prove(&ask))?;
        let asks = c.proved(&mut s, &sent).unwrap();
        let sent = each(&ALL, &|p, x| x.answer(&asks[p]))?;
        c.answered(s, &sent).unwrap()
    };
    (0..LAYOUT.blocks).filter_map(block).collect()
}

/// One snapshot of each signer after the last Commit, resumed on a second message. In the control the signer at place
/// 4 is never copied.
#[test]
fn copies_after_commit_give_the_key() {
    let play = |&(form, copied): &(usize, usize)| {
        let mut run = pool(generated(form), LAYOUT, [0, 0]);
        let commits: Vec<_> = (0..LAYOUT.blocks).map(|b| run.commits(b)).collect();
        let copies: Vec<_> = (0..copied).map(|p| run.at(p).copy()).collect();
        let one: Vec<_> =
            (0..LAYOUT.blocks).map(|b| finish(&mut run, b, &commits[b], b"first", &[])).collect();
        copies.into_iter().enumerate().for_each(|(p, x)| *run.at(p) = x);
        let two: Vec<_> =
            (0..LAYOUT.blocks).map(|b| finish(&mut run, b, &commits[b], b"second", &one[b].0)).collect();
        let scored: usize = two.iter().map(|x| x.1).sum();
        (scored, [one, two].map(|all| all.into_iter().filter_map(|x| x.2).collect::<Signatures>()))
    };
    let cases = [(0, 5), (0, 4), (1, 5), (1, 4)];
    let keys = [generated(0), generated(1)];
    for ((form, copied), (scored, [one, two])) in
        cases.iter().zip(cases.par_iter().map(play).collect::<Vec<_>>())
    {
        let name = format!("{}, {copied} of 5 signers copied after Commit", FORMS[*form].1);
        say!("{name}: {scored} of 18 requests of Score on the second message get a reply");
        expect((scored > 0) == (*copied == 5));
        expect((read(&name, plains(keys[*form]), &one, &two) > 0) == (*copied == 5));
    }
}

/// A first run on the bytes numbered 0 and a second run for each case: its name, its numbers and the outcome.
fn compare<const N: usize>(
    keys: [&key::Key; 3],
    run: impl Fn([u64; N], &[u8]) -> Signatures + Sync,
    cases: &[(String, [u64; N], bool)],
) {
    let later = || cases.par_iter().map(|c| run(c.1, b"second")).collect::<Vec<_>>();
    let (one, two) = rayon::join(|| run([0; N], b"first"), later);
    cases.iter().zip(two).for_each(|(c, two)| expect((read(&c.0, keys, &one, &two) > 0) == c.2));
}

fn compare_bound(cases: &[(&str, [u64; 3], bool)]) {
    for form in 0..2 {
        let named: Vec<_> = cases.iter().map(|c| (format!("{}, {}", FORMS[form].1, c.0), c.1, c.2)).collect();
        compare(plains(generated(form)), |n, m| signed(generated(form), n, m), &named);
    }
}

fn compare_plain(cases: &[(&str, [u64; 4], bool)]) {
    let keys = generated_plain();
    let named: Vec<_> = cases.iter().map(|c| (format!("plain form, {}", c.0), c.1, c.2)).collect();
    compare([&keys[0], &keys[1], &keys[2]], |n, m| signed_plain(keys, n, m), &named);
}

/// All signers repeat the bytes of Name and of Commit. New bytes in the request stop this.
#[test]
fn repeats_of_name_and_commit_give_the_key() {
    compare_bound(&[
        ("Name and Commit repeat, the old request", [0, 0, 0], true),
        ("Name and Commit repeat, new bytes in the request", [0, 1, 0], false),
    ]);
    compare_plain(&[("Name, Roots and Commit repeat", [0, 0, 0, 1], true)]);
}

/// All signers return to a state before Commit and then draw new bytes. In a bound form a restore to a ready pool gives
/// the state of a repeat of Name on the old request, which sends all old messages of the pool again. The variant
/// no-bytes-at-commit drops the fresh bytes of Commit in the bound forms.
#[test]
fn a_restore_before_commit_gives_new_nonces() {
    for (form, request, what) in [(0, 0, "the old"), (0, 1, "a new"), (1, 0, "the old"), (1, 1, "a new")] {
        let [mut one, mut two] = [0, request].map(|x| pool(generated(form), LAYOUT, [0, x]));
        let sent =
            |run: &mut Run| ALL.map(|p| Vec::from_iter(run.at(p).log.iter().flatten().map(|x| x.2.clone())));
        let pool = sent(&mut one) == sent(&mut two);
        (0..5).for_each(|p| two.at(p).source.1 = 1);
        let cm = one.commits(0).iter().zip(two.commits(0)).any(|(a, b)| a[..64] == b[..64]);
        let name = format!("{}, Name repeats on {what} request", FORMS[form].1);
        say!("{name}: the messages of the pool return {}, cm returns {}", yes(pool), yes(cm));
        expect(pool == (request == 0) && !cm);
    }
    compare_bound(&[
        ("Name repeats on the old request", [0, 0, 1], false),
        ("Name repeats on a new request", [0, 1, 1], false),
    ]);
    compare_plain(&[("Name repeats", [0, 1, 1, 1], false), ("Name and Roots repeat", [0, 0, 1, 1], false)]);
}
