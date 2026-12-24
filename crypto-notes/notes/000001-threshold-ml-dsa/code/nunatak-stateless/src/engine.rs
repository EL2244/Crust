//! The arithmetic engine at four parties on which key generation computes the key (proofs/stateless.md, section 2:
//! product rounds, the check and robust openings).
//!
//! Parties 0 to 3 hold the points 1 to 4 of F_q. Seed j is held by all parties but j. Rand(label) is a sharing of
//! degree 1: party h's share is the sum over j other than h of stream j times phi_j(h), with phi_j(x) = (x_j - x) /
//! x_j, so its value at 0 is the sum of all four streams. A product x y is opened from a window of three parties:
//! party h sends x(h) y(h) - l(h) + x_h z(h) for a mask l and a zero z, both Rand, and the value at 0 of the three
//! points is o = x y - l, so that the product is held as l + o.
//!
//! One check covers all products of some rounds. Claim s has the weight gamma^s, for gamma read from the view and
//! the windows. Each party h of a window proves nu_h, the weighted sum of its points, by a sumcheck that halves
//! the claims, with each value published under a mask from Rand. Every party computes its points of three ends of
//! each proof, which are sharings of degree 1 that satisfy F G = S at the prover's point if nu_h is true. The check
//! passes if three parties' ends lie on one line, each prover's ends meet, and the sums nu_h add up to the weighted
//! sum of the opened values. Tags on proofs and ends are the caller's.
use crate::Abort;
use crate::bytes::Code;
use crate::bytes::Reader;
use crate::extension::{DEGREE, Fq16};
use crate::oracle::{Key, View, coin_stream, prf, view};
use crate::params::{PARTIES, Q};
use mldsa::ring::{add, mul, sub};
use zeroize::Zeroize;

/// Values of F_q in the three ends of one proof.
pub const END_VALUES: usize = 3 * DEGREE;
/// Bytes of an encoded window: the segment, its two bounds and three parties.
const WINDOW_BYTES: usize = 12;
/// The inverse of 2 mod q.
const HALF: u32 = Q.div_ceil(2);

/// The point of a party.
pub fn point(party: usize) -> u32 {
    (party as u32).wrapping_add(1)
}

/// The inverse of a public value mod q, as its power q - 2; zero for zero.
fn inverse(x: u32) -> u32 {
    let mut result = 1;
    let mut base = x;
    let mut e = Q - 2;
    while e > 0 {
        if e & 1 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    result
}

/// phi_set at a party's point: the line that is 1 at 0 and 0 at the point of the party that lacks the seed.
pub fn weight(set: usize, party: usize) -> u32 {
    mul(sub(point(set), point(party)), inverse(point(set)))
}

/// The label of a sharing: a kind, a view and a number, in an injective code.
pub fn label(kind: &[u8], at: &View, number: u32) -> Vec<u8> {
    Code::new().string(kind).fixed(at).number(number).bytes
}

/// The values that one seed gives under a label: its summand of Rand(label) at 0.
pub fn stream(seed: &Key, label: &[u8], out: &mut [u32]) {
    nunatak::draw::uniform(&mut prf(seed, b"rand", label), out);
}

/// Adds the stream of seed set, times its weight at party me.
fn add_stream(seeds: &[Key; 4], set: usize, me: usize, label: &[u8], share: &mut [u32]) {
    let mut values = vec![0; share.len()];
    stream(&seeds[set], label, &mut values);
    let w = weight(set, me);
    for i in 0..share.len() {
        share[i] = add(share[i], mul(w, values[i]));
    }
    values.zeroize();
}

/// Party me's share of n values of Rand(label).
pub fn rand_share(seeds: &[Key; 4], me: usize, label: &[u8], n: usize) -> Vec<u32> {
    let mut share = vec![0; n];
    for set in 0..PARTIES {
        if set != me {
            add_stream(seeds, set, me, label, &mut share);
        }
    }
    share
}

/// Party me's share of n lines that vanish at the point of party at, from the one seed that this party lacks.
pub fn vanishing_share(seeds: &[Key; 4], me: usize, at: usize, label: &[u8], n: usize) -> Vec<u32> {
    let mut share = vec![0; n];
    if at != me && at < PARTIES {
        add_stream(seeds, at, me, label, &mut share);
    }
    share
}

/// The Lagrange weight of party of among the points of the listed parties, at the point at.
pub fn lagrange(parties: &[usize], of: usize, at: u32) -> u32 {
    let mut top = 1;
    let mut bottom = 1;
    for k in 0..parties.len() {
        if parties[k] != of {
            top = mul(top, sub(at, point(parties[k])));
            bottom = mul(bottom, sub(point(of), point(parties[k])));
        }
    }
    mul(top, inverse(bottom))
}

/// The values at the point at of the polynomials through the values of two or three listed parties, as far as all
/// vectors reach. Empty for another number of parties or vectors.
pub fn interpolate(parties: &[usize], values: &[&[u32]], at: u32) -> Vec<u32> {
    let k = parties.len();
    if k < 2 || k > 3 || k != values.len() {
        return Vec::new();
    }
    let n = least(least(values[0].len(), values[1].len()), values[k - 1].len());
    let mut out = vec![0; n];
    add_scaled(&mut out, lagrange(parties, parties[0], at), values[0]);
    add_scaled(&mut out, lagrange(parties, parties[1], at), values[1]);
    if k == 3 {
        add_scaled(&mut out, lagrange(parties, parties[2], at), values[2]);
    }
    out
}

/// The smaller of two numbers.
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Adds w times the first values to out.
fn add_scaled(out: &mut [u32], w: u32, values: &[u32]) {
    for i in 0..out.len() {
        out[i] = add(out[i], mul(w, values[i]));
    }
}

/// The claims lo to hi - 1 of a segment, and the three parties whose points open them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    /// The segment: one vector of products of one round.
    pub segment: usize,
    /// The first claim.
    pub lo: usize,
    /// The end of the claims.
    pub hi: usize,
    /// The parties.
    pub parties: [usize; 3],
}

impl Window {
    /// Whether a party sends points for this window.
    pub fn has(&self, party: usize) -> bool {
        self.parties[0] == party || self.parties[1] == party || self.parties[2] == party
    }

    /// Three distinct parties, without which the points would not fix a polynomial of degree 2.
    fn distinct(&self) -> bool {
        let p = self.parties;
        p[0] < PARTIES && p[1] < PARTIES && p[2] < PARTIES && p[0] != p[1] && p[0] != p[2] && p[1] != p[2]
    }
}

/// The first segment from this one on that has a claim.
fn next_segment(sizes: &[usize], from: usize) -> usize {
    let mut segment = from;
    while segment < sizes.len() && sizes[segment] == 0 {
        segment += 1;
    }
    segment
}

/// Whether the windows take each claim of each segment once, in order, by three distinct parties. A claim outside
/// all windows would pass the check unproved.
pub fn covers(windows: &[Window], sizes: &[usize]) -> bool {
    let mut segment = next_segment(sizes, 0);
    let mut at = 0;
    let mut ok = true;
    for k in 0..windows.len() {
        let w = windows[k];
        ok = ok && segment < sizes.len() && w.segment == segment && w.lo == at && w.lo < w.hi && w.distinct();
        at = w.hi;
        if ok && at == sizes[segment] {
            segment = next_segment(sizes, segment + 1);
            at = 0;
        }
    }
    ok && segment == sizes.len()
}

/// The coordinator's cut among three or four active parties: as many chunks of each segment as parties, chunk c
/// taken by parties c, c + 1 and c + 2 in a circle, so that the load is even. Empty for another number of parties.
pub fn windows_for(active: &[usize], sizes: &[usize]) -> Vec<Window> {
    let mut out = Vec::new();
    let k = active.len();
    if k < 3 || k > PARTIES {
        return out;
    }
    for segment in 0..sizes.len() {
        for c in 0..k {
            let (lo, hi) = (sizes[segment] * c / k, sizes[segment] * (c + 1) / k);
            if lo < hi {
                let parties = [active[c], active[(c + 1) % k], active[(c + 2) % k]];
                out.push(Window { segment, lo, hi, parties });
            }
        }
    }
    out
}

/// Appends a list of windows: its length, then 12 bytes a window.
pub fn put_windows(w: &[Window], out: &mut Vec<u8>) {
    out.extend_from_slice(&(w.len() as u32).to_le_bytes());
    for k in 0..w.len() {
        out.push(w[k].segment as u8);
        out.extend_from_slice(&(w[k].lo as u32).to_le_bytes());
        out.extend_from_slice(&(w[k].hi as u32).to_le_bytes());
        for i in 0..3 {
            out.push(w[k].parties[i] as u8);
        }
    }
}

/// The number of four bytes at a place, little endian.
fn number_at(b: &[u8], at: usize) -> usize {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]) as usize
}

/// Reads at most cap windows, each with three distinct parties and at least one claim; [covers] tests the list.
pub fn read_windows(r: &mut Reader, cap: usize) -> Result<Vec<Window>, Abort> {
    let count = r.number()? as usize;
    if count > cap || count > usize::MAX / WINDOW_BYTES {
        return Err(Abort::Malformed);
    }
    let b = r.take(WINDOW_BYTES * count)?;
    let mut out = Vec::with_capacity(count);
    let mut ok = true;
    for k in 0..count {
        let at = WINDOW_BYTES * k;
        let parties = [b[at + 9] as usize, b[at + 10] as usize, b[at + 11] as usize];
        let w =
            Window { segment: b[at] as usize, lo: number_at(b, at + 1), hi: number_at(b, at + 5), parties };
        ok = ok && w.distinct() && w.lo < w.hi;
        out.push(w);
    }
    if ok { Ok(out) } else { Err(Abort::Malformed) }
}

/// One party's shares of one segment: the factors, the mask and the zero, all of one length.
pub struct Product {
    /// The first factors.
    pub x: Vec<u32>,
    /// The second factors.
    pub y: Vec<u32>,
    /// The mask l, under which each product opens.
    pub mask: Vec<u32>,
    /// The sharing z, whose multiple by the point hides all of the product's polynomial but its value at 0.
    pub zero: Vec<u32>,
}

impl Drop for Product {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.mask.zeroize();
        self.zero.zeroize();
    }
}

impl Product {
    /// The claims of the segment: the length of the shortest vector, so that no index leaves its vector.
    pub fn size(&self) -> usize {
        let a = if self.x.len() < self.y.len() { self.x.len() } else { self.y.len() };
        let b = if self.mask.len() < self.zero.len() { self.mask.len() } else { self.zero.len() };
        if a < b { a } else { b }
    }

    /// This party's point of the part of claim i that is linear in shares, for the prover at the given point.
    fn linear(&self, at: u32, i: usize) -> u32 {
        sub(mul(at, self.zero[i]), self.mask[i])
    }
}

/// The points that party me sends for claims lo to hi - 1, or none if they leave the segment.
pub fn points(p: &Product, me: usize, lo: usize, hi: usize) -> Vec<u32> {
    let mut out = Vec::new();
    if hi <= p.size() {
        for i in lo..hi {
            out.push(add(mul(p.x[i], p.y[i]), p.linear(point(me), i)));
        }
    }
    ct::open_slice(&out);
    out
}

/// The values at 0 of the points of a window's three parties, in the window's order.
pub fn open_window(w: &Window, points: &[&[u32]; 3]) -> Vec<u32> {
    interpolate(&w.parties, points, 0)
}

/// The element of K that a view gives.
fn coin(at: &View) -> Fq16 {
    Fq16::draw(&mut coin_stream(at))
}

/// The context of a check and its weight gamma, which follow the opened values and the windows, so that neither
/// can be chosen to fit gamma.
pub fn gamma(at: &View, windows: &[Window]) -> (View, Fq16) {
    let mut code = Code::new().fixed(at);
    put_windows(windows, &mut code.bytes);
    let ctx = view(b"check", &code.bytes);
    (ctx, coin(&ctx))
}

/// A prover's sum nu and its masked values: two for each of the c levels of halving, and two for the last level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The weighted sum of the prover's points.
    pub nu: Fq16,
    /// The values at 0 and at 2 of each level's polynomial, less the prover's points of their masks.
    pub rounds: Vec<Fq16>,
}

impl Proof {
    /// Appends nu, the number of values (one byte) and the values.
    pub fn put(&self, out: &mut Vec<u8>) {
        self.nu.put(out);
        out.push(self.rounds.len() as u8);
        for k in 0..self.rounds.len() {
            self.rounds[k].put(out);
        }
    }

    /// Reads a proof of at most cap levels of halving; [ends] tests its exact length.
    pub fn read(r: &mut Reader, cap: usize) -> Result<Proof, Abort> {
        let nu = Fq16::read(r)?;
        let count = r.byte()? as usize;
        if count > 2 && (count - 1) / 2 > cap {
            return Err(Abort::Malformed);
        }
        let mut rounds = Vec::with_capacity(count);
        for _ in 0..count {
            rounds.push(Fq16::read(r)?);
        }
        Ok(Proof { nu, rounds })
    }
}

/// The claims in a prover's windows.
fn claims_of(windows: &[Window], prover: usize) -> usize {
    let mut n = 0usize;
    for k in 0..windows.len() {
        if windows[k].has(prover) && windows[k].lo < windows[k].hi {
            n = n.saturating_add(windows[k].hi - windows[k].lo);
        }
    }
    n
}

/// The levels of halving of a prover's proof: the least c of at least 1 with 2^c at least its number of claims.
pub fn levels(windows: &[Window], prover: usize) -> usize {
    let n = claims_of(windows, prover);
    let mut c = 1;
    while c < 40 && (1usize << c) < n {
        c += 1;
    }
    c
}

/// The sizes of a party's segments.
fn sizes_of(products: &[Product]) -> Vec<usize> {
    let mut sizes = Vec::with_capacity(products.len());
    for s in 0..products.len() {
        sizes.push(products[s].size());
    }
    sizes
}

/// One party's points of a prover's claims: the weighted first factors and the second factors, padded with zeros
/// to 2^c, and the weighted sum of the linear parts.
struct Claims {
    x: Vec<Fq16>,
    y: Vec<Fq16>,
    linear: Fq16,
}

impl Drop for Claims {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.linear.zeroize();
    }
}

impl Claims {
    /// Gathers the claims of the prover's windows from this party's shares, on windows that cover the products.
    fn gather(prover: usize, gamma: &Fq16, windows: &[Window], products: &[Product]) -> Claims {
        let size = 1usize << levels(windows, prover);
        let mut c = Claims { x: Vec::with_capacity(size), y: Vec::with_capacity(size), linear: Fq16::ZERO };
        let mut power = Fq16::ONE;
        for k in 0..windows.len() {
            power = c.window(prover, gamma, power, &windows[k], &products[windows[k].segment]);
        }
        while c.x.len() < size {
            c.x.push(Fq16::ZERO);
            c.y.push(Fq16::ZERO);
        }
        c
    }

    /// Takes one window's claims if the prover is in it, and gives the power of gamma after its last claim.
    fn window(&mut self, prover: usize, gamma: &Fq16, before: Fq16, w: &Window, p: &Product) -> Fq16 {
        let mine = w.has(prover);
        let lagrange = lagrange(&w.parties, prover, 0);
        let mut power = before;
        for i in w.lo..w.hi {
            power = power.mul(gamma);
            if mine {
                let weight = power.scale(lagrange);
                self.x.push(weight.scale(p.x[i]));
                self.y.push(Fq16::base(p.y[i]));
                self.linear = self.linear.add(&weight.scale(p.linear(point(prover), i)));
            }
        }
        power
    }

    /// The weighted sum of the points: the inner product of the factors and the linear part.
    fn sum(&self) -> Fq16 {
        let mut s = self.linear;
        for i in 0..self.x.len() {
            s = s.add(&self.x[i].scale(self.y[i].0[0]));
        }
        s
    }

    /// The values at 0 and at 2 of the inner product of the lines from the first half to the second.
    fn level(&self) -> (Fq16, Fq16) {
        let half = self.x.len() / 2;
        let mut at0 = Fq16::ZERO;
        let mut at2 = Fq16::ZERO;
        for i in 0..half {
            at0 = at0.add(&self.x[i].mul(&self.y[i]));
            at2 = at2.add(&at_two(&self.x[i], &self.x[half + i]).mul(&at_two(&self.y[i], &self.y[half + i])));
        }
        (at0, at2)
    }

    /// Halves both vectors at a challenge.
    fn fold(&mut self, r: &Fq16) {
        fold(&mut self.x, r);
        fold(&mut self.y, r);
    }
}

/// The value at 2 of the line with value a at 0 and b at 1.
fn at_two(a: &Fq16, b: &Fq16) -> Fq16 {
    b.add(b).sub(a)
}

/// The value at r of the line with value a at 0 and b at 1.
fn line(a: &Fq16, b: &Fq16, r: &Fq16) -> Fq16 {
    a.add(&r.mul(&b.sub(a)))
}

/// Replaces a vector by the lines from its first half to its second, at r, and wipes the second half.
fn fold(v: &mut Vec<Fq16>, r: &Fq16) {
    let half = v.len() / 2;
    for i in 0..half {
        v[i] = line(&v[i], &v[half + i], r);
        v[half + i] = Fq16::ZERO;
    }
    v.truncate(half);
}

/// The value at r of the polynomial of degree 2 with the values g0, g1 and g2 at 0, 1 and 2.
fn quad(g0: &Fq16, g1: &Fq16, g2: &Fq16, r: &Fq16) -> Fq16 {
    let r1 = r.sub(&Fq16::ONE);
    let r2 = r.sub(&Fq16::base(2));
    let outer = r1.mul(&r2).mul(g0).add(&r.mul(&r1).mul(g2)).scale(HALF);
    outer.sub(&r.mul(&r2).mul(g1))
}

/// Values of F_q as elements of K, 16 at a time; the values are wiped.
fn elements(mut values: Vec<u32>) -> Vec<Fq16> {
    let mut out = Vec::with_capacity(values.len() / DEGREE);
    for k in 0..values.len() / DEGREE {
        out.push(Fq16::from_values(&values[DEGREE * k..DEGREE * k + DEGREE]));
    }
    values.zeroize();
    out
}

/// Party me's points of the masks of a prover's proof: two for each of c + 1 levels, then alpha and beta.
fn masks(seeds: &[Key; 4], me: usize, prover: usize, ctx: &View, c: usize) -> Vec<Fq16> {
    elements(rand_share(seeds, me, &label(b"proof", ctx, prover as u32), DEGREE * (2 * c + 4)))
}

/// The first link of a proof's chain of challenges, which binds the context, the prover and its sum.
fn chain_start(ctx: &View, prover: usize, nu: &Fq16) -> View {
    let mut code = Code::new().fixed(ctx).number(prover as u32);
    nu.put(&mut code.bytes);
    view(b"proof-start", &code.bytes)
}

/// The next link, which binds a level's two values before its challenge is read.
fn chain_next(chain: &View, at0: &Fq16, at2: &Fq16) -> View {
    let mut code = Code::new().fixed(chain);
    at0.put(&mut code.bytes);
    at2.put(&mut code.bytes);
    view(b"proof-level", &code.bytes)
}

/// The challenge of each level of a proof.
fn challenges(ctx: &View, prover: usize, proof: &Proof) -> Vec<Fq16> {
    let mut chain = chain_start(ctx, prover, &proof.nu);
    let mut out = Vec::with_capacity(proof.rounds.len() / 2);
    for k in 0..proof.rounds.len() / 2 {
        chain = chain_next(&chain, &proof.rounds[2 * k], &proof.rounds[2 * k + 1]);
        out.push(coin(&chain));
    }
    out
}

/// The proof of party me that its points in the windows have the weighted sum nu. On windows that do not cover
/// the products it is empty, and no party accepts it.
pub fn prove(
    seeds: &[Key; 4],
    me: usize,
    ctx: &View,
    gamma: &Fq16,
    windows: &[Window],
    products: &[Product],
) -> Proof {
    if !covers(windows, &sizes_of(products)) {
        return Proof { nu: Fq16::ZERO, rounds: Vec::new() };
    }
    let claims = Claims::gather(me, gamma, windows, products);
    let nu = ct::open(claims.sum());
    sumcheck(seeds, me, ctx, claims, nu)
}

/// The proof that a party would send for another sum than its own, for tests of a prover whose points were false.
#[cfg(test)]
fn prove_sum(
    seeds: &[Key; 4],
    me: usize,
    ctx: &View,
    gamma: &Fq16,
    windows: &[Window],
    products: &[Product],
    nu: &Fq16,
) -> Proof {
    if !covers(windows, &sizes_of(products)) {
        return Proof { nu: *nu, rounds: Vec::new() };
    }
    sumcheck(seeds, me, ctx, Claims::gather(me, gamma, windows, products), *nu)
}

/// The levels of halving, then the last level, which mixes the two factors with the masks alpha and beta.
fn sumcheck(seeds: &[Key; 4], me: usize, ctx: &View, mut claims: Claims, nu: Fq16) -> Proof {
    let c = (claims.x.len() as u64).trailing_zeros() as usize;
    let mut mask = masks(seeds, me, me, ctx, c);
    let mut chain = chain_start(ctx, me, &nu);
    let mut rounds = Vec::with_capacity(2 * c + 2);
    for k in 0..c {
        let (at0, at2) = claims.level();
        rounds.push(ct::open(at0.sub(&mask[2 * k])));
        rounds.push(ct::open(at2.sub(&mask[2 * k + 1])));
        chain = chain_next(&chain, &rounds[2 * k], &rounds[2 * k + 1]);
        claims.fold(&coin(&chain));
    }
    let (alpha, beta) = (mask[2 * c + 2], mask[2 * c + 3]);
    let at2 = at_two(&alpha, &claims.x[0]).mul(&at_two(&beta, &claims.y[0]));
    rounds.push(ct::open(alpha.mul(&beta).sub(&mask[2 * c])));
    rounds.push(ct::open(at2.sub(&mask[2 * c + 1])));
    mask.zeroize();
    Proof { nu, rounds }
}

/// The weighted sum of values from place lo on, and the power of gamma after count claims. A missing value counts
/// as zero.
fn weighted(gamma: &Fq16, before: Fq16, values: &[u32], lo: usize, count: usize) -> (Fq16, Fq16) {
    let mut power = before;
    let mut sum = Fq16::ZERO;
    for i in 0..count {
        power = power.mul(gamma);
        if lo + i < values.len() {
            sum = sum.add(&power.scale(values[lo + i]));
        }
    }
    (sum, power)
}

/// The sum that a prover must claim for the points that it sent, which the coordinator holds: sent[k] is its
/// points for window k. The windows cover the segments.
pub fn nu_of(prover: usize, gamma: &Fq16, windows: &[Window], sent: &[Vec<u32>]) -> Fq16 {
    let mut nu = Fq16::ZERO;
    let mut power = Fq16::ONE;
    for k in 0..windows.len() {
        let w = windows[k];
        let count = w.hi.saturating_sub(w.lo);
        if w.has(prover) && k < sent.len() {
            let (sum, after) = weighted(gamma, power, &sent[k], 0, count);
            nu = nu.add(&sum.scale(lagrange(&w.parties, prover, 0)));
            power = after;
        } else {
            power = weighted(gamma, power, &[], 0, count).1;
        }
    }
    nu
}

/// The digest of one proof under its prover's name, which labels the lines that hide its ends.
fn proof_digest(ctx: &View, prover: usize, proof: &Proof) -> View {
    let mut code = Code::new().fixed(ctx).number(prover as u32);
    proof.put(&mut code.bytes);
    view(b"proof", &code.bytes)
}

/// The digest of all proofs of a check, one for each prover in order, for the tags on ends: ends count only beside
/// the proofs that they read.
pub fn digest(ctx: &View, provers: &[usize], proofs: &[Proof]) -> View {
    let mut code = Code::new().fixed(ctx);
    for k in 0..provers.len() {
        let mut bytes = Vec::new();
        proofs[k].put(&mut bytes);
        code = code.number(provers[k] as u32).string(&bytes);
    }
    view(b"proofs", &code.bytes)
}

/// This party's points of the ends F, G and S before they are hidden, at the given challenges. A last challenge
/// of 1 would leave the folded factors unmasked.
fn bare_ends(mut claims: Claims, mask: &[Fq16], proof: &Proof, r: &[Fq16]) -> Result<[Fq16; 3], Abort> {
    let c = r.len() - 1;
    if r[c] == Fq16::ONE {
        return Err(Abort::Proof);
    }
    let mut sum = proof.nu.sub(&claims.linear);
    for k in 0..c {
        let at0 = mask[2 * k].add(&proof.rounds[2 * k]);
        let at2 = mask[2 * k + 1].add(&proof.rounds[2 * k + 1]);
        sum = quad(&at0, &sum.sub(&at0), &at2, &r[k]);
        claims.fold(&r[k]);
    }
    let at0 = mask[2 * c].add(&proof.rounds[2 * c]);
    let at2 = mask[2 * c + 1].add(&proof.rounds[2 * c + 1]);
    let f = line(&mask[2 * c + 2], &claims.x[0], &r[c]);
    let g = line(&mask[2 * c + 3], &claims.y[0], &r[c]);
    Ok([f, g, quad(&at0, &sum, &at2, &r[c])])
}

/// Party me's points of the three ends of a prover's proof, each plus a line that vanishes at the prover's point
/// and is fresh for each proof, so that a prover who changes its proof learns nothing of other parties' shares.
/// Abort::Malformed on windows that do not cover the products or lack the prover.
pub fn ends(
    seeds: &[Key; 4],
    me: usize,
    prover: usize,
    ctx: &View,
    gamma: &Fq16,
    windows: &[Window],
    products: &[Product],
    proof: &Proof,
) -> Result<[Fq16; 3], Abort> {
    if !covers(windows, &sizes_of(products)) || claims_of(windows, prover) == 0 {
        return Err(Abort::Malformed);
    }
    let c = levels(windows, prover);
    if proof.rounds.len() != 2 * c + 2 {
        return Err(Abort::Proof);
    }
    let mut mask = masks(seeds, me, prover, ctx, c);
    let claims = Claims::gather(prover, gamma, windows, products);
    let bare = bare_ends(claims, &mask, proof, &challenges(ctx, prover, proof));
    mask.zeroize();
    let mut out = bare?;
    let name = label(b"vanish", &proof_digest(ctx, prover, proof), prover as u32);
    let mut hide = elements(vanishing_share(seeds, me, prover, &name, END_VALUES));
    for e in 0..3 {
        out[e] = ct::open(out[e].add(&hide[e]));
    }
    hide.zeroize();
    Ok(out)
}

/// Whether the line through the vectors of parties a and b meets the vector of party i.
fn on_line(a: usize, va: &[u32], b: usize, vb: &[u32], i: usize, vi: &[u32]) -> bool {
    va.len() == vb.len() && va.len() == vi.len() && interpolate(&[a, b], &[va, vb], point(i))[..] == *vi
}

/// The vectors that the line through parties a and b meets.
fn met(vectors: &[Option<Vec<u32>>; 4], a: usize, b: usize) -> [bool; 4] {
    let mut on = [false; 4];
    for i in 0..PARTIES {
        on[i] = match (&vectors[a], &vectors[b], &vectors[i]) {
            (Some(va), Some(vb), Some(vi)) => on_line(a, va, b, vb, i, vi),
            _ => false,
        };
    }
    on
}

/// Two parties whose line meets at least three of the given vectors, and the vectors that it meets. Three vectors
/// hold two honest ones, so the line is the true one.
pub fn fit(vectors: &[Option<Vec<u32>>; 4]) -> Option<([usize; 2], [bool; 4])> {
    let mut found = None;
    for a in 0..PARTIES {
        for b in a + 1..PARTIES {
            if found.is_none() {
                let on = met(vectors, a, b);
                if on[0] as usize + on[1] as usize + on[2] as usize + on[3] as usize >= 3 {
                    found = Some(([a, b], on));
                }
            }
        }
    }
    found
}

/// Whether the ends at place k of the line through two vectors satisfy F G = S at the prover's point.
fn meets(pair: &[usize; 2], va: &[u32], vb: &[u32], k: usize, prover: usize) -> bool {
    let (lo, hi) = (END_VALUES * k, END_VALUES * k + END_VALUES);
    let e = elements(interpolate(pair, &[&va[lo..hi], &vb[lo..hi]], point(prover)));
    e[0].mul(&e[1]) == e[2]
}

/// The provers whose ends on the line through two vectors do not meet, or None on vectors of another length.
fn failed_on(provers: &[usize], pair: &[usize; 2], va: &[u32], vb: &[u32]) -> Option<Vec<usize>> {
    if provers.len() > PARTIES || va.len() != END_VALUES * provers.len() || vb.len() != va.len() {
        return None;
    }
    let mut out = Vec::new();
    for k in 0..provers.len() {
        if !meets(pair, va, vb, k, provers[k]) {
            out.push(provers[k]);
        }
    }
    Some(out)
}

/// The provers whose proofs fail, or None if no line fits three parties' ends. ends[i] holds party i's ends for
/// all provers in order.
pub fn failed(provers: &[usize], ends: &[Option<Vec<u32>>; 4]) -> Option<Vec<usize>> {
    match fit(ends) {
        Some((pair, _)) => match (&ends[pair[0]], &ends[pair[1]]) {
            (Some(va), Some(vb)) => failed_on(provers, &pair, va, vb),
            _ => None,
        },
        None => None,
    }
}

/// Whether the provers are the parties of the windows, each once and in order. With a prover left out or counted
/// twice, the sums would meet false values.
fn all_provers(provers: &[usize], windows: &[Window]) -> bool {
    let mut expected = Vec::new();
    for party in 0..PARTIES {
        if claims_of(windows, party) > 0 {
            expected.push(party);
        }
    }
    provers == &expected[..]
}

/// Whether the provers' sums add up to the weighted sum of the opened values, on windows that cover them.
fn sums_meet(proofs: &[Proof], gamma: &Fq16, windows: &[Window], opened: &[Vec<u32>]) -> bool {
    let mut claimed = Fq16::ZERO;
    for k in 0..proofs.len() {
        claimed = claimed.add(&proofs[k].nu);
    }
    let mut power = Fq16::ONE;
    let mut shown = Fq16::ZERO;
    for k in 0..windows.len() {
        let w = windows[k];
        let (sum, after) = weighted(gamma, power, &opened[w.segment], w.lo, w.hi - w.lo);
        shown = shown.add(&sum);
        power = after;
    }
    claimed == shown
}

/// The check at party me, or Abort::Proof. ends[me] holds its own ends, ends[i] those of party i whose tag on these
/// proofs held, and opened[s] the values that the coordinator showed for segment s. The line must meet the party's
/// own ends, which it computed on the proofs whose sums it adds.
pub fn check(
    me: usize,
    provers: &[usize],
    proofs: &[Proof],
    ends: &[Option<Vec<u32>>; 4],
    gamma: &Fq16,
    windows: &[Window],
    opened: &[Vec<u32>],
) -> Result<(), Abort> {
    let mut sizes = Vec::with_capacity(opened.len());
    for s in 0..opened.len() {
        sizes.push(opened[s].len());
    }
    if !covers(windows, &sizes) || !all_provers(provers, windows) || proofs.len() != provers.len() {
        return Err(Abort::Proof);
    }
    let own = match fit(ends) {
        Some((_, on)) => me < PARTIES && on[me],
        None => false,
    };
    let proved = match failed(provers, ends) {
        Some(list) => list.is_empty(),
        None => false,
    };
    if own && proved && sums_meet(proofs, gamma, windows, opened) { Ok(()) } else { Err(Abort::Proof) }
}

#[cfg(test)]
mod tests;
