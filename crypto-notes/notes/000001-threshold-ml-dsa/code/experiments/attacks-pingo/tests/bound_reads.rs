//! Reads of stores in the bound forms, and counts that copies raise with no approval. Keys are generated at 5 of 7 and
//! coins come from the engine. In block 0 the places 0, 1 and 2 are active.
#[allow(dead_code)]
mod bound_support;
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
use attacks_pingo::{expect, plain, say};
use bound_support::{
    ALL, FORMS, SEEDS, all_reply, call, generated, generated_plain, logged, pool, toward, yes,
};
use common::bound::{Step, reveal};
use common::rig::{CTX, MSG};
use glaze::draw::Draw;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::hash::{Digest, Seed, number};
use pingo::key::Key;
use pingo::names::{self, SD};
use pingo::params::{self, DIM, at};
use pingo::wire::{self, Reader};
use pingo::{latent, relation, tree};
use std::collections::BTreeSet;

const LAYOUT: Layout = Layout { blocks: 5, attempts: 8 };

/// What Roots draws for one attempt.
struct Guess {
    entries: Vec<i128>,
    salt: Seed,
}

/// The stream Draw(step, last) of a party for a block.
fn draw(own: &Seed, pid: &Digest, b: usize, party: usize, step: u8, last: &[u8]) -> Draw {
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], last])
}

/// Direction, u, the radii under late binding, and the salt of each attempt, read from a stream as Roots reads them.
fn guesses(mut r: Draw, late: bool) -> Vec<Guess> {
    let one = |_| {
        let fixed = latent::fix(&mut r);
        let mut entries: Vec<i128> = fixed.a.iter().map(|&x| x.into()).chain([fixed.u.into()]).collect();
        if late {
            let mut radii = [0; 16];
            latent::late::radii(&mut r, &mut radii);
            entries.extend(latent::late::rounded(&radii).map(i128::from));
        }
        Guess { entries, salt: r.key() }
    };
    (0..LAYOUT.attempts).map(one).collect()
}

/// The judge adds the true masks, and tests that the leaves give the root which the signer sent in Roots.
fn fit(key: &Key, pid: &Digest, b: usize, roots: &[u8], late: bool, guesses: &[Guess]) -> bool {
    let (name, (sizes, count)) = (names::input(pid, &[b, key.set()[key.place()]]), names::bound::sizes(late));
    let mask = key.seeds.known("pingo/early", &name, &sizes[..count], 0);
    let centre = |i| if late { relation::late::centre(i) } else { params::centre(i) };
    let leaf = |(k, g): (usize, &Guess)| {
        let masked: Vec<i128> = (0..count).map(|i| g.entries[i] - centre(i) + mask.ints[i]).collect();
        names::leaf(&name, k, &g.salt, &masked)
    };
    let leaves: Vec<_> = guesses.iter().enumerate().map(leaf).collect();
    let sent = names::read_roots(&key.group().d, LAYOUT, key.place(), roots).ok().unwrap();
    tree::build(&name, &leaves)[1] == sent.roots[b]
}

/// The attempts of the own blocks of place 0 whose values a seed and a last part of the input give.
fn count(key: &Key, pid: &Digest, roots: &[u8], late: bool, stream: impl Fn(usize) -> Draw) -> usize {
    let own = (0..LAYOUT.blocks).filter(|&b| key.turns[b].is_some());
    own.filter(|&b| fit(key, pid, b, roots, late, &guesses(stream(b), late))).count() * LAYOUT.attempts
}

/// The reader takes the 32 bytes of the own seed of place 0 between two pools, and knows the names of both.
#[test]
fn the_own_seed_shows_the_draws_of_roots() {
    for (form, name) in FORMS.iter().enumerate().map(|(i, f)| (i, f.1)) {
        let keys = generated(form);
        let past = pool(keys, LAYOUT, [1, 1]);
        let (read, other) = (keys[0].plain().pairs[0], keys[1].plain().pairs[1]);
        let future = pool(keys, LAYOUT, [2, 2]);
        for (mut run, when) in [(past, "past"), (future, "later")] {
            let (pid, roots) =
                (*run.coordinator.names()[0], logged(&mut run, 0, |s| matches!(s, Step::Roots)).1);
            let by =
                |seed| count(keys[0].plain(), &pid, &roots, form == 1, |b| draw(seed, &pid, b, 0, 4, &[]));
            let what = ["direction, u and salt", "direction, u, sixteen radii and salt"][form];
            let (own, control) = (by(&read), by(&other));
            say!("{name}, a {when} pool: {what} of {own} of 24 attempts, and of {control} from another seed");
            expect(own == 24 && control == 0);
        }
    }
    let keys = generated_plain();
    let (c, _, tape) = plain::whole(keys, LAYOUT, SEEDS, [1, 1]);
    let (pid, read) = (c.names()[0], keys[0].pairs[0]);
    let by = |bytes: Seed| {
        let stream = |b| draw(&read, pid, b, 0, 4, &draw(&read, pid, b, 0, 3, &bytes).key());
        count(&keys[0], pid, &tape.roots[0], false, stream)
    };
    let bare = count(&keys[0], pid, &tape.roots[0], false, |b| draw(&read, pid, b, 0, 4, &[]));
    let (guessed, known) = (by([0; 32]), by(SEEDS.get("roots", 0, 1)));
    say!(
        "plain form: {bare} of 24 attempts with no bytes, {guessed} on guessed bytes, {known} on the bytes of Roots"
    );
    expect(bare == 0 && guessed == 0 && known == 24);
}

/// The places 1 and 3 are corrupt, 0 and 2 are copied, and 4 is the good signer. Copies send a covered sd on a second
/// commitment and sealed proofs of a second attempt. The copies end, and the store of place 4 is read later.
#[test]
fn a_read_of_the_last_good_signer_opens_covers_and_seals() {
    for (form, name) in FORMS.iter().enumerate().map(|(i, f)| (i, f.1)) {
        let keys = generated(form);
        let mut run = pool(keys, LAYOUT, [3, 3]);
        let [pid, _, tr] = run.coordinator.names().map(|x| *x);
        let mut second = run.at(0).copy();
        second.source.1 = 99;
        let mut commits = run.commits(0);
        let mut early: Vec<_> = (1..4).map(|p| run.at(p).copy()).collect();
        let (mut s, each) =
            run.coordinator.reveal(run.coordinator.committed(0, &commits).unwrap(), CTX, MSG).unwrap();
        let sent = all_reply(&mut run, &ALL, &reveal(), &each).unwrap();
        let asks = run.coordinator.revealed(&mut s, &sent).unwrap();
        let scores = all_reply(&mut run, &[0, 1, 2], &Step::Score, &asks).unwrap();
        // A second commitment of place 0, bound to a content that the good signer never sees.
        commits[0] = second.step(&Step::Commit, &[0, 0]).unwrap();
        let (mut t, each) =
            run.coordinator.reveal(run.coordinator.committed(0, &commits).unwrap(), CTX, MSG).unwrap();
        let mut covered = vec![second.step(&reveal(), &each[0]).unwrap()];
        covered.extend((1..4).map(|p| early[p - 1].step(&reveal(), &each[p]).unwrap()));
        // A call on a second attempt, which the good signer never passes. The corrupt signer makes its score fit.
        let (first, other) =
            (call(&run, &mut s, &scores, 0).unwrap(), call(&run, &mut s, &scores, 1).unwrap());
        let late: Vec<_> =
            [0, 2, 3].map(|p| (p, run.at(p).copy().step(&Step::Prove, &other[p]).unwrap())).into();
        let passed: Vec<_> =
            [0, 2, 3, 4].map(|p| (p, run.at(p).step(&Step::Prove, &first[p]).unwrap())).into();
        let (corrupt, filler) = (keys[1].plain(), vec![0; late[0].1.len() - 64]);
        let replies = |from: &[(usize, Vec<u8>)], k, last: Vec<u8>| {
            let one = [toward(corrupt, "pingo/pass", s.content(), Some(k)), filler.clone()].concat();
            vec![from[0].1.clone(), one, from[1].1.clone(), from[2].1.clone(), last]
        };
        let (seen, sealed) =
            (replies(&passed, 0, passed[3].1.clone()), replies(&late, 1, passed[3].1.clone()));
        let ct = *s.content();
        drop((second, early));
        let (sizes, extra) = (names::bound::sizes(form == 1).0, corrupt.group().d.extra);
        let from = 32 + 64 * tree::depth(LAYOUT.attempts);
        let mut direction = |k: usize, replies: &[Vec<u8>]| {
            call(&run, &mut s, &scores, k);
            let proof = run.coordinator.unsealed(&s, replies).unwrap().swap_remove(0);
            wire::unpack_masked(&proof[from..from + wire::masked_len(&sizes, extra)], &sizes, extra).ok()
        };
        let known = direction(0, &seen).unwrap();
        // The judge draws the true directions from the own seed of place 0.
        let truth = guesses(draw(&keys[0].plain().pairs[0], &pid, 0, 0, 4, &[]), form == 1);
        for read in [false, true] {
            let (mut gates, mut sealed) = (covered.clone(), sealed.clone());
            gates.push(sent[4].clone());
            if read {
                gates[4] = toward(keys[4].plain(), "pingo/gate", t.content(), None);
                sealed[4] = toward(keys[4].plain(), "pingo/pass", &ct, Some(1));
            }
            let sd = run.coordinator.revealed(&mut t, &gates).unwrap()[0][2..2 + SD].try_into().unwrap();
            let opens = names::bound::commit(&pid, &tr, 0, 0, &sd, LAYOUT.attempts).0 == commits[0][..64];
            let apart = |x: Vec<i128>| {
                (0..=at::U).all(|i| known[i] - x[i] == truth[0].entries[i] - truth[1].entries[i])
            };
            let shows = direction(1, &sealed).is_some_and(apart);
            let when = if read { "after the read" } else { "before the read" };
            say!(
                "{name}, {when}: the cover opens {}, the difference of two directions shows {}",
                yes(opens),
                yes(shows)
            );
            expect(opens == read && shows == read && DIM == at::U);
        }
    }
}

/// Whether coefficients give the true point of each signer on a list.
fn true_toss(keys: &[pingo::bound::Key], lst: &Digest, toss: &[u8]) -> bool {
    let c: Vec<Fe> = (0..3).map(|l| Reader::new(&toss[32 * l..]).field().unwrap()).collect();
    let point = |p: usize| c[0] + Fe::small(p as u64 + 1) * (c[1] + Fe::small(p as u64 + 1) * c[2]);
    (0..5).all(|p| point(p) == keys[p].plain().seeds.common("pingo/toss", lst))
}

/// The places 1 and 2 are corrupt and place 0 is copied. No step here takes an approval. States are counted by cm, and
/// in form 3 they share their latents.
#[test]
fn copies_raise_tosses_and_states() {
    for (form, name) in FORMS.iter().enumerate().map(|(i, f)| (i, f.1)) {
        let keys = generated(form);
        let mut run = pool(keys, LAYOUT, [4, 4]);
        let roots: Vec<_> = (0..5).map(|p| logged(&mut run, p, |s| matches!(s, Step::Roots)).1).collect();
        let after = 2 + form;
        let (mut tosses, mut alone, mut states) = (BTreeSet::new(), 0, BTreeSet::new());
        for j in 0..16 {
            let mut state = run.at(0).copy();
            state.source.1 = 100 + j;
            states.insert(state.step(&Step::Commit, &[0, 0]).unwrap()[..64].to_vec());
            // A corrupt signer lists another root, so the list is new.
            let mut other = roots.clone();
            *other[1].last_mut().unwrap() ^= 1 + j as u8;
            let lists = run.coordinator.rooted(&other).unwrap();
            let lst = *run.coordinator.names()[1];
            let corrupt = |p: usize| keys[p].plain().seeds.common("pingo/toss", &lst).encode().to_vec();
            let copied = run.at(0).copy_before(after).step(&Step::Toss, &lists[0]).unwrap();
            let mut points = [copied, corrupt(1), corrupt(2), vec![0; 32], vec![0; 32]];
            let toss = run.coordinator.tossed(&points).unwrap();
            if true_toss(keys, &lst, &toss) {
                tosses.insert(toss);
            }
            points[0] = logged(&mut run, 0, |s| matches!(s, Step::Toss)).1;
            alone += true_toss(keys, &lst, &run.coordinator.tossed(&points).unwrap()) as usize;
        }
        run.commits(0);
        let again = run.at(0).step(&Step::Commit, &[0, 0]).is_ok();
        let (tosses, states) = (tosses.len(), states.len());
        say!("{name}: 16 copies open {tosses} new true tosses, and the recorded point opens {alone}");
        say!(
            "{name}: 16 copies commit {states} states of one block, and one process commits again: {}",
            yes(again)
        );
        expect(tosses == 16 && alone == 0 && states == 16 && !again);
    }
}
