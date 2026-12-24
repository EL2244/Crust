use crate::{Case, Env};
use sylvanite_core::params::HW;
use sylvanite_core::{keccak, merkle, sponge, wire, xof::*};

fn permutation(e: &mut Env) {
    let mut a = e.words();
    e.run(|| keccak::f1600(&mut a));
    e.show(&a)
}

fn four(e: &mut Env) {
    let mut a = e.words::<100>().as_chunks().0.try_into().unwrap();
    e.run(|| keccak::f1600x4(&mut a));
    e.show(&a)
}

fn leaves(e: &mut Env) {
    let m = e.words::<80>();
    e.shown(|| sponge::hash4([1, 2, 3, 4], m.as_chunks().0))
}

fn shake(e: &mut Env) {
    let (m, mut out) = (e.bytes::<300>(), [0u8; 300]);
    e.run(|| shake256(&m, &mut out));
    e.show(&out)
}

fn words(e: &mut Env) {
    let w = e.words::<50>();
    e.shown(|| hash(1, &w))
}

fn stream(e: &mut Env) {
    let (s, mut out) = (e.words(), [0u64; 200]);
    e.run(|| Stream::new(1, &s, 2).fill(&mut out));
    e.show(&out)
}

fn tree(e: &mut Env) {
    let (mut t, mut out) = (e.words::<{ 64 * HW }>().as_chunks().0.to_vec(), Vec::new());
    e.run(|| {
        merkle::build(1, &mut t);
        merkle::open(&t, 5, &[1, 2, 3, 20], &mut out)
    });
    e.show(&out)
}

/// Seed 0: the digests agree on every byte but the last.
fn near(e: &mut Env) {
    let a = e.bytes::<{ 8 * HW }>();
    let [a, b] = [&a[..], &e.near(&a)].map(|x| wire::digest_at(&sylvanite_core::pack::bytes_to_words(x).unwrap()));
    e.shown(|| [wire::differ(&a, &b) as u8])
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: true };
    vec![
        c("keccak", permutation as fn(&mut Env)),
        c("keccak_four", four),
        c("hash_four", leaves),
        c("hash_words", words),
        c("hash_near", near),
        c("shake", shake),
        c("stream", stream),
        c("merkle", tree),
    ]
}
