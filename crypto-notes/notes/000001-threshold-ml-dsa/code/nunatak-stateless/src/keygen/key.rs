//! Part B of key generation at four parties: the key circuit on the engine under kd_0 (proofs/stateless-keygen.md,
//! steps 7 to 10), the robust openings, the pieces of the key, and the key tags that givers send.
//!
//! For 5,635 values a = Rand, two masked rounds of products give a^2 = l1 + o1 and a^3 = l2 + o2. After the check,
//! the cubes open with 20 values v = Rand, and rho = sum v_i q^i mod 2^256. A nonzero cube u^3 gives the trit
//! (a/u - a^2/u^2)/1898495, uniform in {-1, 0, 1}, where u is the cube root that one fixed power gives, and two trits
//! give a coefficient 3 tau + tau' of s, uniform on [-4, 4]. So s = alpha a + beta a^2 for public alpha and beta, and
//! piece j of s is alpha a_j + beta l1_j for the streams a_j and l1_j of seed j, with beta o1 added to piece 0. Then
//! t = A s1 + s2 opens, kd = G(kd_0, last view), and each party signs kd with G(rho, t).
use super::seeds::FAULTS;
use super::wire::{Given, Tags};
use crate::Abort;
use crate::bytes::Code;
use crate::code::same;
use crate::engine::{self, Product, interpolate, point, rand_share};
pub use crate::keys::givers;
use crate::oracle::{Key, RULES, View, derive, mac, prf, view};
use crate::params::{COMMIT_LEN, NONCE_LEN, PARTIES, Q};
use crate::pieces::times_a;
use crate::tags::{self, LASTING, TAG_BYTES, Tag};
use mldsa::Set;
use mldsa::ring::{add, mul, sub};
use mldsa::sample::try_expand_a;
use nunatak::params::TAG_ROWS;
use zeroize::Zeroize;

/// Values a = Rand of the key circuit.
pub const VALUES: usize = 5635;
/// Trits of the key: two for each of its 2816 coefficients.
pub const TRITS: usize = 5632;
/// Coefficients of s: s1, then s2.
pub const COEFFS: usize = TRITS / 2;
/// Values v that give rho.
pub const RHO_VALUES: usize = 20;
/// The power that gives a cube root of a cube: the inverse of 3 modulo (q - 1) / 3.
const ROOT_POWER: u32 = 1_862_315;
/// zeta - zeta^2 for a primitive cube root of unity zeta, by which a trit is scaled.
pub const SPREAD: u32 = 1_898_495;
/// The label of the robust opening of the cubes and v.
pub const STEP_CUBES: u8 = 3;
/// The label of the robust opening of t.
pub const STEP_KEY: u8 = 4;

/// x^e mod q.
fn power(x: u32, mut e: u32) -> u32 {
    let (mut base, mut out) = (x, 1u32);
    while e > 0 {
        if e & 1 == 1 {
            out = mul(out, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    out
}

/// The inverse of a nonzero value mod q.
pub fn inverse(x: u32) -> u32 {
    power(x, Q - 2)
}

/// The first view of the key circuit, G'(kd_0, index) under the label of the circuit.
pub fn first_view(kd0: &View, index: u32) -> View {
    view(b"key-start", &Code::new().fixed(kd0).number(index).bytes)
}

/// The view after a reply of opened values: G'(V, values).
pub fn next_view(v: &View, opened: &[u32]) -> View {
    let mut code = Code::new().fixed(v).number(opened.len() as u32);
    for i in 0..opened.len() {
        code = code.number(opened[i]);
    }
    view(b"key-view", &code.bytes)
}

/// The label of a draw under a view, in the engine's code of labels.
pub fn label(v: &View, name: &[u8]) -> Vec<u8> {
    engine::label(name, v, 0)
}

/// The products of the first round at one party: a times a, with their mask and zero, all under V_0.
pub fn squares(seeds: &[Key; 4], me: usize, v0: &View) -> Product {
    let a = rand_share(seeds, me, &label(v0, b"trit"), VALUES);
    let mask = rand_share(seeds, me, &label(v0, b"square-mask"), VALUES);
    let zero = rand_share(seeds, me, &label(v0, b"square-zero"), VALUES);
    Product { x: a.clone(), y: a, mask, zero }
}

/// The products of the second round at one party: a^2 = l1 + o1 times a, with a mask and zero under V_1.
pub fn cubes(seeds: &[Key; 4], me: usize, v1: &View, first: &Product, opened: &[u32]) -> Product {
    let mut square = vec![0u32; VALUES];
    for i in 0..VALUES {
        square[i] = add(first.mask[i], opened[i]);
    }
    let mask = rand_share(seeds, me, &label(v1, b"cube-mask"), VALUES);
    let zero = rand_share(seeds, me, &label(v1, b"cube-zero"), VALUES);
    Product { x: square, y: first.x.clone(), mask, zero }
}

/// The vector that a party opens in step 9: its points of the cubes, l2 + o2, then of the values v.
pub fn cube_vector(seeds: &[Key; 4], me: usize, v0: &View, second: &Product, opened: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(VALUES + RHO_VALUES);
    for i in 0..VALUES {
        out.push(add(second.mask[i], opened[i]));
    }
    out.extend_from_slice(&rand_share(seeds, me, &label(v0, b"rho"), RHO_VALUES));
    out
}

/// The public factors of the trits: the places of the first 5,632 nonzero cubes, and alpha and beta at each.
pub struct Factors {
    /// Places of the trits among the values.
    pub places: Vec<usize>,
    /// 1/(u 1898495) for each trit.
    pub alpha: Vec<u32>,
    /// -1/(u^2 1898495) for each trit.
    pub beta: Vec<u32>,
}

/// The factors from the opened cubes, or Abort::Claim if four cubes are zero, which voids the index, or if
/// one of the first 5,632 nonzero values is not a cube, which no true opening gives. The cubes are public.
pub fn factors(cubes: &[u32]) -> Result<Factors, Abort> {
    if cubes.len() != VALUES {
        return Err(Abort::Malformed);
    }
    let scale = inverse(SPREAD);
    let mut f = Factors {
        places: Vec::with_capacity(TRITS),
        alpha: Vec::with_capacity(TRITS),
        beta: Vec::with_capacity(TRITS),
    };
    let mut fine = true;
    for i in 0..VALUES {
        let c = cubes[i];
        if c != 0 && f.places.len() < TRITS {
            fine = fine && power(c, (Q - 1) / 3) == 1;
            let u = inverse(power(c, ROOT_POWER));
            f.places.push(i);
            f.alpha.push(mul(u, scale));
            f.beta.push(sub(0, mul(mul(u, u), scale)));
        }
    }
    if !fine || f.places.len() < TRITS {
        return Err(Abort::Claim);
    }
    Ok(f)
}

/// s = alpha a + beta a^2, two trits a coefficient: coefficient c is 3 times trit c plus trit 2816 + c. It is linear,
/// so it maps shares to shares and streams to pieces.
pub fn key_from(f: &Factors, a: &[u32], square: &[u32]) -> Vec<u32> {
    let mut s = vec![0u32; COEFFS];
    for c in 0..COEFFS {
        let (k1, k2) = (f.places[c], f.places[COEFFS + c]);
        let t1 = add(mul(f.alpha[c], a[k1]), mul(f.beta[c], square[k1]));
        let t2 = add(mul(f.alpha[COEFFS + c], a[k2]), mul(f.beta[COEFFS + c], square[k2]));
        s[c] = add(mul(3, t1), t2);
    }
    s
}

/// rho = sum of v_i q^i mod 2^256, as 32 bytes, little endian.
pub fn rho_of(v: &[u32]) -> [u8; 32] {
    let mut limbs = [0u64; 8];
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        let mut carry = v[i] as u64;
        for k in 0..8 {
            let x = limbs[k] * Q as u64 + carry;
            limbs[k] = x & 0xffff_ffff;
            carry = x >> 32;
        }
    }
    let mut out = [0u8; 32];
    for k in 0..8 {
        out[4 * k..4 * k + 4].copy_from_slice(&(limbs[k] as u32).to_le_bytes());
    }
    out
}

/// t = A s1 + s2 on a share or a piece of s, or Abort::Key if ExpandA passes its bound on rho.
pub fn t_of(rho: &[u8; 32], s: &[u32]) -> Result<Vec<u32>, Abort> {
    let (a, good) = try_expand_a(Set::MlDsa65, rho);
    if !good {
        return Err(Abort::Key);
    }
    let mut t = times_a(&a, &s[..NONCE_LEN]);
    for i in 0..COMMIT_LEN {
        t[i] = add(t[i], s[NONCE_LEN + i]);
    }
    Ok(t)
}

/// The pieces of s that a party holds: piece j, for each j other than me, from seed j's streams of a and l1, with
/// beta o1 in piece 0.
pub fn pieces(seeds: &[Key; 4], me: usize, v0: &View, opened: &[u32], f: &Factors) -> [Vec<u32>; 4] {
    let mut out = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for j in 0..PARTIES {
        if j != me {
            let mut a = vec![0u32; VALUES];
            let mut l = vec![0u32; VALUES];
            engine::stream(&seeds[j], &label(v0, b"trit"), &mut a);
            engine::stream(&seeds[j], &label(v0, b"square-mask"), &mut l);
            if j == 0 {
                for i in 0..VALUES {
                    l[i] = add(l[i], opened[i]);
                }
            }
            out[j] = key_from(f, &a, &l);
            a.zeroize();
            l.zeroize();
        }
    }
    out
}

/// kd = G(kd_0, the last view).
pub fn final_digest(kd0: &View, last: &View) -> View {
    view(b"kd", &Code::new().fixed(kd0).fixed(last).bytes)
}

/// What a final signature covers: kd, then G' of rho and t, so that final signatures show the public key to a reader
/// who holds neither the list nor the replies.
pub fn final_body(kd: &View, rho: &[u8; 32], t: &[u32]) -> Vec<u8> {
    let mut code = Code::new().fixed(rho).number(t.len() as u32);
    for i in 0..t.len() {
        code = code.number(t[i]);
    }
    Code::new().fixed(kd).fixed(&view(b"public-key", &code.bytes)).bytes
}

/// G' of a vector of values, which MACs cover.
pub fn values_digest(v: &[u32]) -> View {
    let mut code = Code::new().number(v.len() as u32);
    for i in 0..v.len() {
        code = code.number(v[i]);
    }
    view(b"values", &code.bytes)
}

/// The MAC of a party's vector of an opening for another party.
pub fn open_tag(
    pair: &Key,
    kd0: &View,
    step: u8,
    v: &View,
    from: usize,
    to: usize,
    values: &[u32],
) -> [u8; 32] {
    let code = Code::new().fixed(kd0).number(step as u32).fixed(v).number(from as u32).number(to as u32);
    mac(pair, b"open", &code.fixed(&values_digest(values)).bytes)
}

/// MACs of a party's vector for each other party, under their pair keys; zeros where it holds no pair key, since a
/// MAC under a key that others can compute would prove nothing.
pub fn open_tags(pair: &[Option<Key>; 4], me: usize, kd0: &View, step: u8, v: &View, values: &[u32]) -> Tags {
    let mut t = [[0u8; 32]; 4];
    for j in 0..PARTIES {
        if let Some(k) = &pair[j]
            && j != me
        {
            t[j] = open_tag(k, kd0, step, v, me, j, values);
        }
    }
    t
}

/// The context of an opening, as a party checks it.
pub struct Opening<'a> {
    /// The party.
    pub me: usize,
    /// Its pair keys; none where it lacks one.
    pub pair: &'a [Option<Key>; 4],
    /// kd_0.
    pub kd0: &'a View,
    /// The step.
    pub step: u8,
    /// The view at the step.
    pub view: &'a View,
}

/// A robust opening at one party: the line through its own vector and f = 1 other, and the value at 0, if the MACs
/// of at least 2 f other parties hold on the line's values at their points. A MAC from a party with which it holds no
/// pair key counts as absent. Abort::Tag otherwise.
pub fn accept_opening(
    o: &Opening,
    own: &[u32],
    other: &(usize, Vec<u32>),
    tags: &Tags,
) -> Result<Vec<u32>, Abort> {
    let b = other.0;
    if b == o.me || b >= PARTIES || other.1.len() != own.len() {
        return Err(Abort::Malformed);
    }
    if tags_on_line(o.me, o.pair, o.kd0, o.step, o.view, own, other, tags) < 2 * FAULTS {
        return Err(Abort::Tag);
    }
    Ok(interpolate(&[o.me, b], &[own, &other.1], 0))
}

/// How many other parties' MACs hold on the line through the two vectors.
fn tags_on_line(
    me: usize,
    pair: &[Option<Key>; 4],
    kd0: &View,
    step: u8,
    view: &View,
    own: &[u32],
    other: &(usize, Vec<u32>),
    tags: &Tags,
) -> usize {
    let mut good = 0;
    for i in 0..PARTIES {
        if tag_on_line(&Opening { me, pair, kd0, step, view }, own, other, i, &tags[i]) {
            good += 1;
        }
    }
    good
}

/// Whether the MAC of another party i holds on the line's values at its point.
fn tag_on_line(o: &Opening, own: &[u32], other: &(usize, Vec<u32>), i: usize, tag: &[u8; 32]) -> bool {
    if i == o.me {
        return false;
    }
    match &o.pair[i] {
        Some(k) => {
            let at = interpolate(&[o.me, other.0], &[own, &other.1], point(i));
            same(&open_tag(k, o.kd0, o.step, o.view, i, o.me, &at), tag)
        }
        None => false,
    }
}

/// A key of the signer from a key of key generation: Key(k; "signing-seed", kd) for a seed, and
/// Key(k; "signing-pair", kd) for a pair key.
pub fn signing_key(k: &Key, kd: &View, purpose: &[u8]) -> Key {
    derive(k, purpose, kd)
}

/// The giver that sends the key tags for W to P in full, in calm: the lower of the two if P < W, and the higher
/// otherwise, so that each party sends three sets in full and three hashes.
pub fn full_giver(p: usize, w: usize) -> usize {
    let g = givers(p, w);
    if p < w { g[0] } else { g[1] }
}

/// The code of a set of given tags: kd, a kind (1 in full, 0 a hash), the giver, P and W.
fn given_code(kd: &View, full: bool, g: usize, p: usize, w: usize) -> Code {
    Code::new().fixed(kd).number(full as u32).number(g as u32).number(p as u32).number(w as u32)
}

/// The pad of one polynomial of given tags under the pair key of the giver and P, which reads kd, the kind, g, P,
/// W and the polynomial.
fn given_pad(
    pair: &Key,
    kd: &View,
    full: bool,
    g: usize,
    p: usize,
    w: usize,
    poly: usize,
    n: usize,
) -> Vec<u8> {
    let mut out = vec![0u8; n];
    prf(pair, b"key-tags", &given_code(kd, full, g, p, w).number(poly as u32).bytes).squeeze(&mut out);
    out
}

/// The MAC on the masked bytes of given tags.
fn given_mac(pair: &Key, code: Code, masked: &[u8]) -> [u8; 32] {
    mac(pair, b"key-tags", &code.string(masked).bytes)
}

/// G' of key tags for W held by P, which the second giver sends in calm.
pub fn tags_digest(kd: &View, p: usize, w: usize, bytes: &[u8]) -> View {
    let mut code = Code::with_room(72 + bytes.len()).fixed(kd).number(p as u32).number(w as u32).fixed(bytes);
    let out = view(b"key-tags", &code.bytes);
    code.bytes.zeroize();
    out
}

/// The key tags U for P about W, as a giver makes them: from P's signing seed and piece W.
pub fn make_key_tags(seed_p: &Key, kd: &View, w: usize, piece_w: &[u32]) -> Vec<Tag> {
    let (chi, mut masks) = tags::lasting(seed_p, kd, RULES, w);
    let out = tags::key_tags(&chi, &masks, piece_w);
    masks.zeroize();
    out
}

/// The tags as bytes, 27 each.
pub fn tag_bytes(t: &[Tag]) -> Vec<u8> {
    let mut out = Vec::with_capacity(TAG_BYTES * t.len());
    for k in 0..t.len() {
        tags::encode(&t[k], &mut out);
    }
    out
}

/// One set of key tags given by g to P about W, in full or as a hash, under the pad and a MAC.
pub fn give_one(pair: &Key, kd: &View, g: usize, p: usize, w: usize, full: bool, tags_pw: &[Tag]) -> Given {
    let mut bytes = tag_bytes(tags_pw);
    let mut body = Vec::with_capacity(bytes.len() + 32);
    if full {
        body.extend_from_slice(&bytes);
    } else {
        body.extend_from_slice(&tags_digest(kd, p, w, &bytes));
    }
    bytes.zeroize();
    let block = if full { 256 * TAG_BYTES } else { body.len() };
    let mut at = 0;
    let mut poly = 0;
    while at < body.len() {
        let mut pad = given_pad(pair, kd, full, g, p, w, poly, block);
        for i in 0..block {
            body[at + i] ^= pad[i];
        }
        pad.zeroize();
        at += block;
        poly += 1;
    }
    let tag = given_mac(pair, given_code(kd, full, g, p, w), &body);
    body.extend_from_slice(&tag);
    Given { from: g, to: p, about: w, full, body }
}

/// Bytes of given tags before their MAC: a set in full, or a hash.
pub fn given_len(full: bool) -> usize {
    if full { LASTING * TAG_BYTES } else { 64 }
}

/// Bytes under one pad: the tags of one polynomial, or a hash.
fn block_len(full: bool) -> usize {
    if full { 256 * TAG_BYTES } else { 64 }
}

/// Given tags in the clear, if the MAC holds and the length fits their kind; the receiver P checks them.
pub fn open_given(pair: &Key, kd: &View, me: usize, given: &Given) -> Option<Vec<u8>> {
    let (g, w, full) = (given.from, given.about, given.full);
    let want = given_len(full);
    if given.to != me || g == me || w == me || g == w || given.body.len() != want + 32 {
        return None;
    }
    let mut body = given.body[..want].to_vec();
    let tag = given_mac(pair, given_code(kd, full, g, me, w), &body);
    if !same(&tag, &given.body[want..]) {
        return None;
    }
    let block = block_len(full);
    let mut at = 0;
    let mut poly = 0;
    while at < want {
        let mut pad = given_pad(pair, kd, full, g, me, w, poly, block);
        for i in 0..block {
            body[at + i] ^= pad[i];
        }
        pad.zeroize();
        at += block;
        poly += 1;
    }
    Some(body)
}

/// Key tags from their bytes, or None if a value is q or more. The tags are secret, so only the verdict on the whole
/// set is public.
pub fn read_key_tags(bytes: &[u8]) -> Option<Vec<Tag>> {
    if bytes.len() != LASTING * TAG_BYTES {
        return None;
    }
    let mut out = Vec::with_capacity(LASTING);
    let mut high = 0u32;
    for k in 0..LASTING {
        let mut t: Tag = [0; TAG_ROWS];
        for r in 0..TAG_ROWS {
            let at = TAG_BYTES * k + 3 * r;
            t[r] = bytes[at] as u32 | (bytes[at + 1] as u32) << 8 | (bytes[at + 2] as u32) << 16;
            high |= (Q - 1).wrapping_sub(t[r]) >> 31;
        }
        out.push(t);
    }
    if ct::open(high) == 0 {
        Some(out)
    } else {
        out.zeroize();
        None
    }
}
