//! Streams of layer keys, the oracle G and weights.
use crate::profile::Holders;
use crate::profile::Profile;
use crate::rule;
use crate::view::Name;
use mldsa::Stream;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroizing;

/// The vectors that streams name: wires and products modulo P and in K.
pub const WIRES: [u8; 2] = [0, 1];
/// See WIRES.
pub const PRODUCTS: [u8; 2] = [2, 3];
/// Residues modulo q: y of an attempt, or s_1 of an enrolment.
pub const LONG: u8 = 4;
/// The terms of w.
pub const NARROW: u8 = 5;
/// The token modulo P.
pub const TOKEN: u8 = 6;
/// The reject and the accept token.
pub const TOKENS: [u8; 2] = [7, 8];
/// The slices of wraps.
pub const WRAP: u8 = 9;
/// The seed of a coin.
pub const SEED: u8 = 10;

/// What a stream of helper a and signer j serves.
#[derive(Clone, Copy)]
pub enum Label {
    /// An attempt, a bundle of kits or a coin.
    Hand(Name),
    /// The enrolment of a set of signers under a key.
    Enrol(Digest, Holders),
}

/// The stream r_aj for a vector.
pub fn stream(key: &Key, label: &Label, vector: u8, a: usize, j: usize) -> Stream {
    let tail = [vector, a as u8, j as u8];
    match label {
        Label::Hand(name) => hash::prf(key, "frazil-outside/hand", &[&name.bytes(), &tail]),
        Label::Enrol(kid, signers) => {
            hash::prf(key, "frazil-outside/enrol", &[kid, &signers.to_le_bytes(), &tail])
        }
    }
}

/// Adds the values of a stream modulo P, or takes them off.
pub fn mix_p(s: &mut Stream, x: &mut [u64], add: bool) {
    for i in 0..x.len() {
        let r = large::draw(s);
        x[i] = if add { large::add(x[i], r) } else { large::sub(x[i], r) };
    }
}

/// The same in K.
pub fn mix_k(s: &mut Stream, x: &mut [K]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&K::draw(s));
    }
}

/// The same modulo q.
pub fn mix_q(s: &mut Stream, x: &mut [u32], add: bool) {
    let mut r = Zeroizing::new(vec![0; x.len()]);
    hash::residues(s, &mut r);
    for i in 0..x.len() {
        x[i] = if add { ring::add(x[i], r[i]) } else { ring::sub(x[i], r[i]) };
    }
}

/// The part that helper a and signer j have of the tokens of an attempt, added to p and k.
pub fn tokens(key: &Key, name: &Name, ends: (usize, usize), without: u64, p: &mut [u64], k: &mut [K]) {
    let index = if rule::holds(without, rule::TOKEN_ATTEMPT) { name.index } else { 0 };
    let label = Label::Hand(Name { index, ..*name });
    mix_p(&mut stream(key, &label, TOKEN, ends.0, ends.1), p, true);
    for b in 0..2 {
        let mark = TOKENS[if rule::holds(without, rule::TOKEN_MARK) { b } else { 0 }];
        mix_k(&mut stream(key, &label, mark, ends.0, ends.1), &mut k[b..b + 1]);
    }
}

/// A MAC of helper a toward holder j.
pub fn mac(key: &Key, label: &str, about: &[u8], digest: &Digest, a: usize, j: usize) -> Key {
    hash::short(key, label, &[about, digest, &[a as u8, j as u8]])
}

fn bytes(p: &[u64], k: &[K]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(128));
    wire::put_wide(&mut out, p, 49);
    for i in 0..k.len() {
        k[i].encode(&mut out);
    }
    out
}

fn oracle(label: &str, kid: &Digest, name: &Name, keeper: usize, input: &[u8]) -> Stream {
    hash::oracle(label, &[kid, &name.bytes(), &[keeper as u8], input])
}

/// The commitment to the token for b.
pub fn show(kid: &Digest, name: &Name, keeper: usize, b: usize, token: &K) -> Key {
    let (mut out, label) = ([0; 32], ["frazil-outside/show-0", "frazil-outside/show-1"][b]);
    oracle(label, kid, name, keeper, &bytes(&[], &[*token])).squeeze(&mut out);
    out
}

/// The commitment to a seed.
pub fn commit(kid: &Digest, name: &Name, keeper: usize, seed: &[u8]) -> Digest {
    let mut out = [0; 64];
    oracle("frazil-outside/commit", kid, name, keeper, seed).squeeze(&mut out);
    out
}

/// The stream of the wrap, with slice (i, b) at place 2i + b.
pub fn wrap(kid: &Digest, name: &Name, keeper: usize, token: &[u64]) -> Stream {
    oracle("frazil-outside/wrap", kid, name, keeper, &bytes(token, &[]))
}

/// The stream that covers y.
pub fn cover(kid: &Digest, name: &Name, keeper: usize, tokens: (&[u64], &K), without: u64) -> Stream {
    let accept = if rule::holds(without, rule::BOTH_TOKENS) { *tokens.1 } else { K::ZERO };
    oracle("frazil-outside/cover", kid, name, keeper, &bytes(tokens.0, &[accept]))
}

/// phi_U modulo P at helper j, with the value 1 at the point -s.
pub fn phi(set: Set, j: usize, s: usize) -> u64 {
    let (list, mut above, mut below) = (members(set), 1, 1);
    for i in 0..list.len() {
        above = large::mul(above, large::sub(list[i] as u64, j as u64));
        below = large::mul(below, (list[i] + 1 + s) as u64);
    }
    large::mul(above, large::inverse(below))
}

/// The weight of sender a at slot s, modulo P and in K.
pub fn weight(p: &Profile, senders: Set, a: usize, s: usize) -> (u64, K) {
    let e = p.inner.small();
    (large::inverse(phi(senders & !(1 << a), a, s)), K::embed(e, e.lagrange_at(senders, a, p.inner.slot(s))))
}

/// I_s at the point of helper a, modulo P and in K.
pub fn indicator(p: &Profile, s: usize, a: usize) -> (u64, K) {
    let (e, mut x, mut y) = (p.inner.small(), [1, 1], [1, 1]);
    for t in 0..p.slots() {
        if t != s {
            x = [large::mul(x[0], (a + 1 + t) as u64), large::mul(x[1], large::sub(t as u64, s as u64))];
            y = [
                e.mul(y[0], (a as u8 + 1) ^ p.inner.slot(t)),
                e.mul(y[1], p.inner.slot(s) ^ p.inner.slot(t)),
            ];
        }
    }
    (large::mul(x[0], large::inverse(x[1])), K::embed(e, e.mul(y[0], e.inverse(y[1]))))
}
