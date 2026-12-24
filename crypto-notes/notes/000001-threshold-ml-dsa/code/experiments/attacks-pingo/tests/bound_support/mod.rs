//! Generated keys at 5 of 7 with three active signers, and what a judge knows of them.
use crate::common::bound::{self, Run, Signer, Step};
use crate::common::{Source, keys};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{self, Poly};
use pingo::bound::{Form, Key};
use pingo::coordinator::Session;
use pingo::engine::Layout;
use pingo::hash::Digest;
use pingo::{Abort, key, names, params, stream};
use rayon::prelude::*;
use std::sync::{Arc, OnceLock};

/// The signer set.
pub const SET: [usize; 5] = [0, 1, 3, 5, 6];
/// All places.
pub const ALL: [usize; 5] = [0, 1, 2, 3, 4];
pub const SEEDS: Seeds = Seeds::Fixed("bound");
pub const FORMS: [(Form, &str); 2] = [(Form::Bound, "form 2"), (Form::Late, "form 3")];

/// The keys of the signer set in the form FORMS[form], from the first run of key generation that passes.
pub fn generated(form: usize) -> &'static [Key] {
    static KEYS: [OnceLock<Vec<Key>>; 2] = [const { OnceLock::new() }; 2];
    KEYS[form].get_or_init(|| {
        let row = params::row(5, 7, 3).unwrap();
        let make = |run| keys::make_bound(&mut Meter::new(7), &row, FORMS[form].0, SEEDS, run).ok();
        let stores = (0..8).find_map(make).expect("a key").1;
        SET.iter().map(|&i| stores[i].key(&SET).unwrap()).collect()
    })
}

/// The same in the plain form.
pub fn generated_plain() -> &'static [Arc<key::Key>] {
    static KEYS: OnceLock<Vec<Arc<key::Key>>> = OnceLock::new();
    KEYS.get_or_init(|| {
        let row = params::row(5, 7, 3).unwrap();
        let make = |run| keys::generate(&mut Meter::new(7), &row, SEEDS, run).ok();
        let stores = (0..8).find_map(make).expect("a key").1;
        SET.iter().map(|&i| Arc::new(stores[i].key(&SET).unwrap())).collect()
    })
}

/// The share of a signer that is active in turn 0.
pub fn share(key: &key::Key) -> &[Poly] {
    &key.turns[0].as_ref().expect("an active signer").share
}

/// s1 from the shares of the three signers of turn 0 and the public fraction.
pub fn joined(group: &key::Group, shares: [&[Poly]; 3]) -> [Poly; 5] {
    std::array::from_fn(|l| {
        let mut s = [0; 256];
        shares.iter().for_each(|x| ring::add_assign(&mut s, &x[l]));
        ring::sub_assign(&mut s, &group.fraction[l]);
        s
    })
}

/// A ready pool on the engine, with numbers for the bytes of Name at the signers and at the coordinator. Signers keep
/// their requests, so that copies can be made.
pub fn pool(keys: &[Key], layout: Layout, numbers: [u64; 2]) -> Run {
    bound::pool_on(&mut Meter::new(7), keys, layout, Source::Engine, SEEDS, numbers, true).expect("a pool")
}

/// One step at the listed places, side by side, with requests in the order of the list.
pub fn at_once(
    run: &mut Run,
    places: &[usize],
    step: &Step,
    each: &[Vec<u8>],
) -> Vec<Result<Vec<u8>, Abort>> {
    let asked = |p: usize| places.iter().position(|&x| x == p);
    let signers: Vec<_> = run.signers.iter_mut().flatten().enumerate().collect();
    let one = |(p, x): (usize, &mut Signer)| asked(p).map(|a| (a, x.step(step, &each[a])));
    let mut out: Vec<_> = signers.into_par_iter().filter_map(one).collect();
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

/// The same, if all reply.
pub fn all_reply(run: &mut Run, places: &[usize], step: &Step, each: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
    at_once(run, places, step, each).into_iter().collect::<Result<_, _>>().ok()
}

/// The 32 bytes that the holder of a key sends under a label toward each other active signer of block 0.
pub fn toward(key: &key::Key, label: &str, ct: &Digest, k: Option<usize>) -> Vec<u8> {
    let one = |p: usize| {
        let numbers: Vec<usize> = k.into_iter().chain([key.set()[key.place()], key.set()[p]]).collect();
        let mut out = [0; 32];
        stream::one(label, &key.pairs[p], key.pair(p), &names::input(ct, &numbers)).squeeze(&mut out);
        out
    };
    (0..3).filter(|&p| p != key.place()).flat_map(one).collect()
}

/// The requests of Prove on attempt k of block 0, once the corrupt signer in slot 1 has moved its score so that the sum
/// lies in the window.
pub fn call(run: &Run, s: &mut Session, scores: &[Vec<u8>], k: usize) -> Option<Vec<Vec<u8>>> {
    (0..8192u16).step_by(512).find_map(|v| {
        let mut listed = scores.to_vec();
        listed[1][2 * k..2 * k + 2].copy_from_slice(&v.to_le_bytes());
        run.coordinator.scored_from(s, &listed, k).unwrap().filter(|x| x.0 == k).map(|x| x.1)
    })
}

/// The request and the reply of the first step of a kind at a place.
pub fn logged(run: &mut Run, place: usize, step: fn(&Step) -> bool) -> (Vec<u8>, Vec<u8>) {
    let found = run.at(place).log.as_ref().unwrap().iter().find(|x| step(&x.0)).unwrap().clone();
    (found.1, found.2)
}

pub fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
