//! The distributed proof of the specification's section 5, for relations of degree two between two verifiers.
//!
//! A relation j of a lane says sum_t u_{j,t} v_{j,t} + l1_j + l2_j = 0 over the small field, where the first
//! verifier V1 knows the factors u and the value l1, the second verifier V2 knows v and l2, and the prover P knows
//! all four. Relations come in LANES lanes of one [Shape]. The tables are lane-major: u and v hold LANES times
//! slots values (lane x, then its slots, those of relation 0 first), and l1 and l2 hold LANES times relations. This
//! module never sees what the relations mean.
//!
//! **Levels.** Level 1 interpolates over the lanes, lane x at node x + 1. With weights omega_j, Psi(Z) = sum over
//! slots of omega u(Z) v(Z) has degree 30; V_i takes z_{i,x} = -sum_j omega_j l_{i,x,j} as its share of Psi at node
//! x + 1, and P shares Psi at nodes 17 to 31. Each of levels 2 to LEVELS - 1 cuts U and V into L blocks at nodes 1
//! to L, padded with zeros; P shares G(Z) = <U(Z), V(Z)> at nodes 1 to 2L - 1 but L, and the verifiers derive node L
//! from the sum of G over nodes 1 to L. At the last level the blocks are single elements, node 0 holds a fresh u_0
//! and v_0, and P shares G at nodes 0 to 2L but L. [plan] gives each L.
//!
//! **Coins.** Level 1 takes Coin::Weights(seed), and the weights omega_0 to omega_{R-1} are F::draw of
//! hash::weights(seed); or, under Fiat-Shamir, Coin::Oracle(sid, g_0), and the weights are F::draw of the oracle's
//! own stream hash::coin(sid, g_0), with no generator between. Level i >= 2 takes Coin::Point(rho_{i-1}), which first
//! folds level i - 1. The verifiers' finish takes rho_LEVELS. A point that is a node is refused.
//!
//! **Draws**, in this order:
//! - from the stream of P and V1: at level 1, V1's shares of Psi at nodes 17 to 31; at a middle level, its shares of
//!   G at nodes 1 to L - 1 and then L + 1 to 2L - 1; at the last level, u_0, and then its shares at nodes 0 to L - 1
//!   and L + 1 to 2L;
//! - from the stream of P and V2: v_0 at the last level, and nothing else.
//!
//! P's share for V2 is each value less V1's share, and a level's message is these shares' bytes in node order.
//!
//! **Schedules.** With hidden coins, V1 runs every level and finish at once and sends (u', z1'); V2 runs its levels
//! on P's messages, then finish, and [accept] on V1's pair. Under Fiat-Shamir the caller hashes each message into the
//! next coin; both verifiers finish, swap their pairs, and both call [accept].
//!
//! **The caller's duties.** The proof is sound only if P cannot foresee a coin and both verifiers use the same coins,
//! and this module sees neither. With hidden coins, P takes each coin only under its tag and only after its previous
//! message. Under Fiat-Shamir, V2 computes the digests from P's messages itself, the verifiers compare the last coin
//! before they test, and they also compare all six digests under a MAC that P cannot form, since two chains can end in
//! one last coin. The streams of P with V1 and with V2 are new for each proof. A role that returns an error takes no
//! further call (each later call gives Order), and the caller ends the batch there.
//!
//! **Cost.** P never multiplies two field elements per slot at level 1: it sums the weights into C_{x,y} =
//! sum_j omega_j sum_t u_{x,j,t} v_{y,j,t}, and Psi(Z) = sum L_x(Z) L_y(Z) C_{x,y}. At a middle level it takes the
//! inner products of blocks and of sums of two blocks, about (L + 1) / 2 products an entry. At level 2 it keeps V in
//! lane form, as the table and the lanes' basis at rho_1, so that those products become scalings by the small field,
//! LANES to a product; V2 keeps the same form until level 3. None of this changes a message or a draw.
use crate::Abort;
use crate::field::{Field, Scalar};
#[cfg(test)]
use crate::hash;
use crate::params::{LANES, LEVELS};
use mldsa::Stream;
use zeroize::Zeroize;

/// The nodes at which the verifiers hold shares of Psi: the lanes' and LANES - 1 more, for degree 2 (LANES - 1).
const PSI_NODES: usize = 2 * LANES - 1;
/// The levels done of a role that has refused a call: past the last, so that every later call gives Order.
const ENDED: usize = LEVELS + 1;

/// The shape of one lane: the number of products of each relation, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Products of each relation.
    pub products: Vec<u32>,
}

impl Shape {
    /// The slots of a lane: all products of all relations.
    pub fn slots(&self) -> usize {
        let mut n = 0;
        for j in 0..self.products.len() {
            n += self.products[j] as usize;
        }
        n
    }

    /// The relations of a lane.
    pub fn relations(&self) -> usize {
        self.products.len()
    }
}

/// A coin of the proof: the source of the weights before level 1, and a point of the field after each level.
#[derive(Clone, Copy)]
pub enum Coin<F> {
    /// The seed whose stream gives the weights.
    Weights([u8; 32]),
    /// Under Fiat-Shamir: the batch's name and the first digest, whose oracle stream H'(sid, g_0) gives the weights.
    Oracle([u8; 64], [u8; 64]),
    /// A point at which a level is folded.
    Point(F),
}

/// Whether l^r reaches m.
fn reaches(l: usize, r: usize, m: usize) -> bool {
    let mut p = 1usize;
    for _ in 0..r {
        if p < m {
            p *= l;
        }
    }
    p >= m
}

/// The L of levels 2 to LEVELS for a lane of this many slots: at each level the least L whose power by the number of
/// levels left reaches the length, so that the lengths shrink evenly and the last level has single elements. Even
/// blocks keep the bytes least, since a level of L blocks costs about 2L values.
pub fn plan(slots: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(LEVELS - 1);
    let mut m = if slots == 0 { 1 } else { slots };
    for i in 0..LEVELS - 1 {
        let left = LEVELS - 1 - i;
        let mut l = 1;
        while !reaches(l, left, m) {
            l += 1;
        }
        out.push(l);
        m = m.div_ceil(l);
    }
    out
}

/// The number of field values that P sends at each of the LEVELS levels: LANES - 1, then 2L - 2 at each middle level
/// and 2L at the last. A message has F::BYTES bytes a value.
pub fn sent(slots: usize) -> Vec<usize> {
    let plan = plan(slots);
    let mut out = Vec::with_capacity(LEVELS);
    out.push(LANES - 1);
    for i in 0..LEVELS - 2 {
        out.push(2 * plan[i] - 2);
    }
    out.push(2 * plan[LEVELS - 2]);
    out
}

/// V2's test with hidden coins, and both verifiers' test under Fiat-Shamir: u' v' = z1' + z2'.
pub fn accept<F: Field>(u: F, v: F, z1: F, z2: F) -> Result<(), Abort> {
    if ct::open(u.mul(v).sub(z1).sub(z2).is_zero()) { Ok(()) } else { Err(Abort::Proof) }
}

/// One weight for each relation, if the coin is a first coin.
fn weights_of<F: Field>(coin: Coin<F>, relations: usize) -> Result<Vec<F>, Abort> {
    match coin {
        Coin::Weights(seed) => Ok(F::weights(&seed, relations)),
        Coin::Oracle(sid, first) => Ok(F::oracle_weights(&sid, &first, relations)),
        Coin::Point(_) => Err(Abort::Order),
    }
}

/// The point, if the coin is one and is no node: at a node, a verifier's pair would show a block with no pad.
fn point_of<F: Field>(coin: Coin<F>) -> Result<F, Abort> {
    match coin {
        Coin::Weights(_) | Coin::Oracle(_, _) => Err(Abort::Order),
        Coin::Point(rho) => checked(rho),
    }
}

/// rho, if it is no node.
fn checked<F: Field>(rho: F) -> Result<F, Abort> {
    if ct::open(rho.is_node()) { Err(Abort::Malformed) } else { Ok(rho) }
}

/// n zeros.
fn zeros<F: Field>(n: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(F::zero());
    }
    out
}

/// The length to which a level of L blocks pads a vector: whole blocks, and one block at least, as [plan] counts.
fn padded(len: usize, l: usize) -> usize {
    let len = if len == 0 { 1 } else { len };
    l * len.div_ceil(l)
}

/// Appends zeros up to length n.
fn pad<F: Field>(v: &mut Vec<F>, n: usize) {
    let mut out = Vec::with_capacity(n);
    out.extend_from_slice(v);
    while out.len() < n {
        out.push(F::zero());
    }
    v.zeroize();
    *v = out;
}

/// Replaces each entry by its inverse, with one inversion (Montgomery's trick). The entries are public and nonzero.
fn invert_all<F: Field>(v: &mut [F]) {
    let n = v.len();
    let mut before = Vec::with_capacity(n);
    let mut acc = F::one();
    for k in 0..n {
        before.push(acc);
        acc = acc.mul(v[k]);
    }
    let mut inv = acc.inv();
    for i in 0..n {
        let k = n - 1 - i;
        let t = inv.mul(before[k]);
        inv = inv.mul(v[k]);
        v[k] = t;
    }
}

/// The Lagrange basis at z for the nodes lo to hi: entry k is the product over the other nodes m of
/// (z - m) / (lo + k - m). Only the nodes are inverted, so z may be a hidden coin.
fn basis<F: Field>(lo: u32, hi: u32, z: F) -> Vec<F> {
    let n = (hi - lo + 1) as usize;
    let mut den = Vec::with_capacity(n);
    for k in 0..n {
        let mut d = F::one();
        for m in 0..n {
            if m != k {
                d = d.mul(F::node(lo + k as u32).sub(F::node(lo + m as u32)));
            }
        }
        den.push(d);
    }
    invert_all(&mut den);
    let mut after = zeros::<F>(n);
    let mut acc = F::one();
    for i in 0..n {
        let k = n - 1 - i;
        after[k] = acc;
        acc = acc.mul(z.sub(F::node(lo + k as u32)));
    }
    let mut out = Vec::with_capacity(n);
    acc = F::one();
    for k in 0..n {
        out.push(acc.mul(after[k]).mul(den[k]));
        acc = acc.mul(z.sub(F::node(lo + k as u32)));
    }
    after.zeroize();
    out
}

/// sum_k lag_k values_k.
fn dot<F: Field>(lag: &[F], values: &[F]) -> F {
    let mut s = F::zero();
    for k in 0..values.len() {
        s = s.add(lag[k].mul(values[k]));
    }
    s
}

/// The value at z of the polynomial of least degree through values at the nodes from lo on.
fn evaluate<F: Field>(lo: u32, values: &[F], z: F) -> F {
    let mut lag = basis(lo, lo + values.len() as u32 - 1, z);
    let value = dot(&lag, values);
    lag.zeroize();
    value
}

/// A lane-major table of LANES rows of n values, copied into rows of stride values with zeros after, so that the
/// vectors of level 2 come out whole blocks long.
fn widen<B: Scalar>(table: &[B], n: usize, stride: usize) -> Vec<B> {
    let mut out = Vec::with_capacity(LANES * stride);
    for x in 0..LANES {
        for s in 0..n {
            out.push(table[x * n + s]);
        }
        for _ in n..stride {
            out.push(B::zero());
        }
    }
    out
}

/// A verifier's shares of Psi at the lanes' nodes: z_x = -sum_j omega_j l_{x,j}.
fn lane_sums<F: Field>(linear: &[F::Base], omega: &[F]) -> Vec<F> {
    let r = omega.len();
    let mut out = Vec::with_capacity(LANES);
    for x in 0..LANES {
        let mut s = F::zero();
        for j in 0..r {
            s = s.add(omega[j].scale(linear[x * r + j]));
        }
        out.push(s.neg());
    }
    out
}

/// Adds the products u_{x,slot} v_{y,slot} of all pairs of lanes to m, at x LANES + y, for rows of stride values.
fn add_outer<B: Scalar>(m: &mut [B], u: &[B], v: &[B], stride: usize, slot: usize) {
    let mut us = [B::zero(); LANES];
    let mut vs = [B::zero(); LANES];
    for x in 0..LANES {
        us[x] = u[x * stride + slot];
        vs[x] = v[x * stride + slot];
    }
    for x in 0..LANES {
        for y in 0..LANES {
            m[x * LANES + y] = m[x * LANES + y].add(us[x].mul(vs[y]));
        }
    }
    us.zeroize();
    vs.zeroize();
}

/// m = the sum of the outer products of count slots from slot on.
fn relation_outer<B: Scalar>(m: &mut [B], u: &[B], v: &[B], stride: usize, slot: usize, count: usize) {
    for k in 0..LANES * LANES {
        m[k] = B::zero();
    }
    for t in 0..count {
        add_outer(m, u, v, stride, slot + t);
    }
}

/// C_{x,y} = sum_j omega_j sum_t u_{x,j,t} v_{y,j,t}, at x LANES + y. The inner sums are in the small field, so a
/// relation costs LANES^2 scalings and no product of two field elements.
fn cross<F: Field>(products: &[u32], u: &[F::Base], v: &[F::Base], omega: &[F]) -> Vec<F> {
    let stride = u.len() / LANES;
    let mut c = zeros::<F>(LANES * LANES);
    let mut m = [<F::Base as Scalar>::zero(); LANES * LANES];
    let mut slot = 0;
    for j in 0..products.len() {
        relation_outer(&mut m, u, v, stride, slot, products[j] as usize);
        slot += products[j] as usize;
        for k in 0..LANES * LANES {
            c[k] = c[k].add(omega[j].scale(m[k]));
        }
    }
    m.zeroize();
    c
}

/// Psi(Z) = sum_{x,y} L_x(Z) L_y(Z) C_{x,y}, for the basis lag of the lanes at Z.
fn psi_at<F: Field>(c: &[F], lag: &[F]) -> F {
    let mut s = F::zero();
    for x in 0..LANES {
        let mut row = F::zero();
        for y in 0..LANES {
            row = row.add(lag[y].mul(c[x * LANES + y]));
        }
        s = s.add(lag[x].mul(row));
    }
    s
}

/// Psi at nodes LANES + 1 to PSI_NODES, the values that P shares at level 1.
fn psi_values<F: Field>(c: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(LANES - 1);
    for z in LANES + 1..PSI_NODES + 1 {
        out.push(psi_at(c, &basis(1, LANES as u32, F::node(z as u32))));
    }
    out
}

/// sum_x L_x(rho) table_x, slot by slot: one side's vector at the coin of level 1.
fn at_lanes<F: Field>(table: &[F::Base], lag: &[F]) -> Vec<F> {
    let n = table.len() / LANES;
    let mut out = Vec::with_capacity(n);
    for slot in 0..n {
        let mut s = F::zero();
        for x in 0..LANES {
            s = s.add(lag[x].scale(table[x * n + slot]));
        }
        out.push(s);
    }
    out
}

/// Multiplies each slot by the weight of its relation.
fn weigh<F: Field>(vector: &mut [F], products: &[u32], omega: &[F]) {
    let mut slot = 0;
    for j in 0..products.len() {
        for _ in 0..products[j] {
            vector[slot] = vector[slot].mul(omega[j]);
            slot += 1;
        }
    }
}

/// sum_k L_k(rho) block_k for the L blocks at nodes 1 to L, with lag the basis at rho: the vector of the next level.
fn fold<F: Field>(vector: &[F], lag: &[F]) -> Vec<F> {
    let l = lag.len();
    let b = vector.len() / l;
    let mut out = zeros::<F>(b);
    for k in 0..l {
        for i in 0..b {
            out[i] = out[i].add(lag[k].mul(vector[k * b + i]));
        }
    }
    out
}

/// The inner product of the entries from at1 and from at2, len of each.
fn inner<F: Field>(a: &[F], b: &[F], at1: usize, at2: usize, len: usize) -> F {
    let mut s = F::zero();
    for i in 0..len {
        s = s.add(a[at1 + i].mul(b[at2 + i]));
    }
    s
}

/// The inner product of the sums of two blocks: <a_1 + a_2, b_1 + b_2>.
fn inner_of_sums<F: Field>(a: &[F], b: &[F], at1: usize, at2: usize, len: usize) -> F {
    let mut s = F::zero();
    for i in 0..len {
        s = s.add(a[at1 + i].add(a[at2 + i]).mul(b[at1 + i].add(b[at2 + i])));
    }
    s
}

/// G(Z) = sum_k c_k^2 D_kk + sum_{k < k'} c_k c_k' S_kk', with c the basis at Z, D the diagonal and S the pairs.
fn combine<F: Field>(d: &[F], s: &[F], c: &[F]) -> F {
    let l = d.len();
    let mut g = F::zero();
    for k in 0..l {
        g = g.add(c[k].mul(c[k]).mul(d[k]));
        let mut row = F::zero();
        for k2 in k + 1..l {
            row = row.add(c[k2].mul(s[k * l + k2]));
        }
        g = g.add(c[k].mul(row));
    }
    g
}

/// G at nodes 1 to 2L - 1 for vectors of L blocks. D_kk = <U_k, V_k>, and S_kk' = <U_k + U_k', V_k + V_k'> - D_kk -
/// D_k'k' = <U_k, V_k'> + <U_k', V_k>, so G costs about (L + 1) / 2 products an entry.
fn middle_values<F: Field>(us: &[F], vs: &[F], l: usize) -> Vec<F> {
    let b = us.len() / l;
    let mut d = Vec::with_capacity(l);
    for k in 0..l {
        d.push(inner(us, vs, k * b, k * b, b));
    }
    let mut s = zeros::<F>(l * l);
    for k in 0..l {
        for k2 in k + 1..l {
            s[k * l + k2] = inner_of_sums(us, vs, k * b, k2 * b, b).sub(d[k]).sub(d[k2]);
        }
    }
    let out = node_values(&d, &s);
    d.zeroize();
    s.zeroize();
    out
}

/// <U_k, V_k> for V in lane form, V = sum_y a_y v_y with v_y the rows of the table: sum_y a_y sum_i U_{k,i} v_{y,k,i}.
/// The inner sums scale field elements by values of the small field.
fn diagonal_lanes<F: Field>(us: &[F], v: &[F::Base], lanes: &[F], at: usize, len: usize) -> F {
    let stride = us.len();
    let mut total = F::zero();
    for y in 0..LANES {
        let row = y * stride;
        let mut acc = F::zero();
        for i in 0..len {
            acc = acc.add(us[at + i].scale(v[row + at + i]));
        }
        total = total.add(lanes[y].mul(acc));
    }
    total
}

/// <U_k + U_k', V_k + V_k'> for V in lane form, as [diagonal_lanes].
fn pair_lanes<F: Field>(us: &[F], v: &[F::Base], lanes: &[F], at1: usize, at2: usize, len: usize) -> F {
    let stride = us.len();
    let mut total = F::zero();
    for y in 0..LANES {
        let row = y * stride;
        let mut acc = F::zero();
        for i in 0..len {
            acc = acc.add(us[at1 + i].add(us[at2 + i]).scale(v[row + at1 + i].add(v[row + at2 + i])));
        }
        total = total.add(lanes[y].mul(acc));
    }
    total
}

/// G at nodes 1 to 2L - 1 at level 2, where V is still the lanes' table at the coin: as [middle_values], with a
/// scaling in place of each product, LANES times over. In GF(2^256) a scaling is a mask, far cheaper than a product.
fn middle_lanes<F: Field>(us: &[F], v: &[F::Base], lanes: &[F], l: usize) -> Vec<F> {
    let b = us.len() / l;
    let mut d = Vec::with_capacity(l);
    for k in 0..l {
        d.push(diagonal_lanes(us, v, lanes, k * b, b));
    }
    let mut s = zeros::<F>(l * l);
    for k in 0..l {
        for k2 in k + 1..l {
            s[k * l + k2] = pair_lanes(us, v, lanes, k * b, k2 * b, b).sub(d[k]).sub(d[k2]);
        }
    }
    let out = node_values(&d, &s);
    d.zeroize();
    s.zeroize();
    out
}

/// G at nodes 1 to 2L - 1 from the diagonal d and the pairs s: d itself at nodes 1 to L, and [combine] past L.
fn node_values<F: Field>(d: &[F], s: &[F]) -> Vec<F> {
    let l = d.len();
    let mut out = Vec::with_capacity(2 * l - 1);
    for j in 1..2 * l {
        if j <= l {
            out.push(d[j - 1]);
        } else {
            out.push(combine(d, s, &basis(1, l as u32, F::node(j as u32))));
        }
    }
    out
}

/// The fold at the basis c of V in lane form: V'_i = sum_y a_y sum_k c_k v_{y,k,i}, by scalings and LANES products
/// an entry. The inner sums run along each row.
fn fold_lanes<F: Field>(v: &[F::Base], lanes: &[F], c: &[F]) -> Vec<F> {
    let stride = v.len() / LANES;
    let l = c.len();
    let b = stride / l;
    let mut out = zeros::<F>(b);
    let mut w = zeros::<F>(b);
    for y in 0..LANES {
        for i in 0..b {
            w[i] = F::zero();
        }
        for k in 0..l {
            let at = y * stride + k * b;
            for i in 0..b {
                w[i] = w[i].add(c[k].scale(v[at + i]));
            }
        }
        for i in 0..b {
            out[i] = out[i].add(lanes[y].mul(w[i]));
        }
    }
    w.zeroize();
    out
}

/// G = U V at nodes 0 to 2L, for U through us at nodes 0 to L (u_0 first) and V likewise.
fn last_values<F: Field>(us: &[F], vs: &[F]) -> Vec<F> {
    let l = us.len() - 1;
    let mut out = Vec::with_capacity(2 * l + 1);
    for j in 0..2 * l + 1 {
        if j <= l {
            out.push(us[j].mul(vs[j]));
        } else {
            let lag = basis(0, l as u32, F::node(j as u32));
            out.push(dot(&lag, us).mul(dot(&lag, vs)));
        }
    }
    out
}

/// P's shares for V2 of all values but the one at place skip, in order: each value less the next draw of the stream
/// of P and V1, which is V1's share.
fn share<F: Field>(values: &[F], skip: usize, with_v1: &mut Stream) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * F::BYTES);
    let mut buf = vec![0u8; F::BYTES];
    for k in 0..values.len() {
        if k != skip {
            values[k].sub(F::draw(with_v1)).to_bytes(&mut buf);
            out.extend_from_slice(&buf);
        }
    }
    buf.zeroize();
    out
}

/// V1's shares: count draws of the stream of P and V1.
fn drawn<F: Field>(count: usize, with_p: &mut Stream) -> Vec<F> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(F::draw(with_p));
    }
    out
}

/// V2's shares: count values of F::BYTES bytes each, or Malformed.
fn read<F: Field>(sent: &[u8], count: usize) -> Result<Vec<F>, Abort> {
    if sent.len() != count * F::BYTES {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(count);
    let mut bad = false;
    for k in 0..count {
        match F::from_bytes(&sent[k * F::BYTES..(k + 1) * F::BYTES]) {
            Some(x) => out.push(x),
            None => bad = true,
        }
    }
    if bad {
        out.zeroize();
        return Err(Abort::Malformed);
    }
    Ok(out)
}

/// The shares of a level with the derived one put in: at place at, eta less the shares at places first to at - 1,
/// which hold nodes 1 to L - 1.
fn complete<F: Field>(received: &[F], at: usize, first: usize, eta: F) -> Vec<F> {
    let mut derived = eta;
    for k in first..at {
        derived = derived.sub(received[k]);
    }
    let mut out = Vec::with_capacity(received.len() + 1);
    for k in 0..at {
        out.push(received[k]);
    }
    out.push(derived);
    for k in at..received.len() {
        out.push(received[k]);
    }
    out
}

/// The prover P, which knows both sides of every relation.
pub struct Prover<F: Field> {
    products: Vec<u32>,
    /// u until level 2 opens, in rows of whole blocks of level 2.
    u: Vec<F::Base>,
    /// v until level 3 opens, likewise: V stays in lane form through level 2.
    v: Vec<F::Base>,
    omega: Vec<F>,
    /// The lanes' basis at the coin of level 1.
    lanes: Vec<F>,
    /// U and V of the current level, padded; at the last level u_0 and v_0 come first. vs is empty at level 2.
    us: Vec<F>,
    vs: Vec<F>,
    blocks: Vec<usize>,
    /// The levels done.
    done: usize,
}

impl<F: Field> Prover<F> {
    /// P for the relations of this shape, with the tables of both factors, or Malformed if their lengths are wrong.
    pub fn new(shape: &Shape, u: &[F::Base], v: &[F::Base]) -> Result<Prover<F>, Abort> {
        let n = shape.slots();
        if u.len() != LANES * n || v.len() != LANES * n {
            return Err(Abort::Malformed);
        }
        let (products, plan) = (shape.products.to_vec(), plan(n));
        let stride = padded(n, plan[0]);
        let (u, v) = (widen(u, n, stride), widen(v, n, stride));
        let (omega, lanes, us, vs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Ok(Prover { products, u, v, omega, lanes, us, vs, blocks: plan, done: 0 })
    }

    /// The next level's message to V2. with_v1 gives V1's shares and u_0; with_v2 gives v_0 at the last level.
    pub fn level(
        &mut self,
        coin: Coin<F>,
        with_v1: &mut Stream,
        with_v2: &mut Stream,
    ) -> Result<Vec<u8>, Abort> {
        if self.done >= LEVELS {
            return Err(Abort::Order);
        }
        match self.message(coin, with_v1, with_v2) {
            Ok(message) => {
                self.done += 1;
                Ok(message)
            }
            Err(e) => {
                self.done = ENDED;
                Err(e)
            }
        }
    }

    /// The message of the level that opens at this coin.
    fn message(
        &mut self,
        coin: Coin<F>,
        with_v1: &mut Stream,
        with_v2: &mut Stream,
    ) -> Result<Vec<u8>, Abort> {
        if self.done == 0 {
            self.omega = weights_of(coin, self.products.len())?;
            let mut c = cross(&self.products, &self.u, &self.v, &self.omega);
            let mut psi = psi_values(&c);
            let message = share(&psi, LANES, with_v1);
            psi.zeroize();
            c.zeroize();
            return Ok(message);
        }
        let rho = point_of(coin)?;
        self.fold(rho);
        Ok(self.later(with_v1, with_v2))
    }

    /// Folds the level done at rho: U from the lanes after level 1, and V from the lanes after level 2.
    fn fold(&mut self, rho: F) {
        if self.done == 1 {
            self.lanes = basis(1, LANES as u32, rho);
            self.us = at_lanes(&self.u, &self.lanes);
            weigh(&mut self.us, &self.products, &self.omega);
            self.u.zeroize();
            return;
        }
        let mut c = basis(1, self.blocks[self.done - 2] as u32, rho);
        let us = fold(&self.us, &c);
        self.us.zeroize();
        self.us = us;
        let vs = self.folded_v(&c);
        c.zeroize();
        self.v.zeroize();
        self.vs.zeroize();
        self.vs = vs;
    }

    /// V folded at the basis c: from the lanes after level 2, and else from the blocks.
    fn folded_v(&self, c: &[F]) -> Vec<F> {
        if self.done == 2 {
            return fold_lanes(&self.v, &self.lanes, c);
        }
        fold(&self.vs, c)
    }

    /// A level after the first, on the folded vectors.
    fn later(&mut self, with_v1: &mut Stream, with_v2: &mut Stream) -> Vec<u8> {
        let l = self.blocks[self.done - 1];
        if self.done == 1 {
            let mut values = middle_lanes(&self.us, &self.v, &self.lanes, l);
            let message = share(&values, l - 1, with_v1);
            values.zeroize();
            return message;
        }
        if self.done + 1 < LEVELS {
            let len = padded(self.us.len(), l);
            pad(&mut self.us, len);
            pad(&mut self.vs, len);
            let mut values = middle_values(&self.us, &self.vs, l);
            let message = share(&values, l - 1, with_v1);
            values.zeroize();
            return message;
        }
        pad(&mut self.us, l);
        pad(&mut self.vs, l);
        let (us, vs) = (prepend(F::draw(with_v1), &self.us), prepend(F::draw(with_v2), &self.vs));
        self.us.zeroize();
        self.vs.zeroize();
        self.us = us;
        self.vs = vs;
        let mut values = last_values(&self.us, &self.vs);
        let message = share(&values, l, with_v1);
        values.zeroize();
        message
    }
}

impl<F: Field> Drop for Prover<F> {
    fn drop(&mut self) {
        self.u.zeroize();
        self.v.zeroize();
        self.omega.zeroize();
        self.lanes.zeroize();
        self.us.zeroize();
        self.vs.zeroize();
    }
}

/// first, then the entries of rest.
fn prepend<F: Field>(first: F, rest: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(rest.len() + 1);
    out.push(first);
    out.extend_from_slice(rest);
    out
}

/// A fresh value for node 0 from the stream at the last level, and else zero with no draw.
fn fresh<F: Field>(last: bool, stream: &mut Stream) -> F {
    if last {
        return F::draw(stream);
    }
    F::zero()
}

/// What a verifier keeps: its side of the relations, its vector, and its shares of the current polynomial.
struct Side<F: Field> {
    products: Vec<u32>,
    slots: usize,
    /// u for V1 until level 2 opens, and v for V2 until level 3 opens, in rows of whole blocks of level 2.
    table: Vec<F::Base>,
    /// l1 for V1, l2 for V2, until level 1 opens.
    linear: Vec<F::Base>,
    /// V1's vector carries the weights, V2's does not.
    weighted: bool,
    omega: Vec<F>,
    /// The lanes' basis at the coin of level 1.
    lanes: Vec<F>,
    /// Its lane sums while level 1 is open, and then its vector of the current level, padded: V1's from
    /// level 2 on, V2's from level 3 on. At the last level its value at node 0 comes first.
    vector: Vec<F>,
    /// Its shares of Psi or G at the nodes of the last closed level.
    shares: Vec<F>,
    /// Its share of the claim of the level that is open.
    eta: F,
    blocks: Vec<usize>,
    /// The levels closed.
    done: usize,
}

impl<F: Field> Side<F> {
    /// A verifier's side, or Malformed if the tables' lengths are wrong.
    fn new(shape: &Shape, table: &[F::Base], linear: &[F::Base], weighted: bool) -> Result<Side<F>, Abort> {
        let slots = shape.slots();
        if table.len() != LANES * slots || linear.len() != LANES * shape.relations() {
            return Err(Abort::Malformed);
        }
        let (products, plan) = (shape.products.to_vec(), plan(slots));
        let (table, linear) = (widen(table, slots, padded(slots, plan[0])), linear.to_vec());
        let (omega, lanes, vector, shares, eta) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), F::zero());
        Ok(Side {
            products,
            slots,
            table,
            linear,
            weighted,
            omega,
            lanes,
            vector,
            shares,
            eta,
            blocks: plan,
            done: 0,
        })
    }

    /// Opens the next level at its coin, and gives the number of values that P shares there.
    fn open(&mut self, coin: Coin<F>) -> Result<usize, Abort> {
        if self.done >= LEVELS {
            return Err(Abort::Order);
        }
        if self.done == 0 {
            self.omega = weights_of(coin, self.products.len())?;
            self.vector = lane_sums(&self.linear, &self.omega);
            self.linear.zeroize();
        } else {
            let rho = point_of(coin)?;
            self.eta = self.claim(rho);
            self.advance(rho);
        }
        Ok(sent(self.slots)[self.done])
    }

    /// Its share of the value at rho of the polynomial of the last closed level.
    fn claim(&self, rho: F) -> F {
        let lo = if self.done == LEVELS { 0 } else { 1 };
        evaluate(lo, &self.shares, rho)
    }

    /// Folds its vector at rho and pads it for the level that opens. After level 1, V1 takes its weighted vector from
    /// the lanes, and V2 keeps its table as the lane form of V, as P does.
    fn advance(&mut self, rho: F) {
        if self.done == 1 {
            self.lanes = basis(1, LANES as u32, rho);
            if self.weighted {
                self.vector = at_lanes(&self.table, &self.lanes);
                weigh(&mut self.vector, &self.products, &self.omega);
                self.table.zeroize();
            }
            return;
        }
        let next = self.folded(rho);
        self.vector.zeroize();
        self.vector = next;
        let len = padded(self.vector.len(), self.blocks[self.done - 1]);
        pad(&mut self.vector, len);
    }

    /// Its vector folded at rho: V2's from the lanes after level 2, and else from the blocks.
    fn folded(&mut self, rho: F) -> Vec<F> {
        let mut c = basis(1, self.blocks[self.done - 2] as u32, rho);
        if self.done == 2 && !self.weighted {
            let v = fold_lanes(&self.table, &self.lanes, &c);
            self.table.zeroize();
            c.zeroize();
            return v;
        }
        let v = fold(&self.vector, &c);
        c.zeroize();
        v
    }

    /// Closes the open level with the shares of P's values, and its value at node 0 at the last level.
    fn close(&mut self, received: &[F], zero: F) {
        let next = self.completed(received, zero);
        // The claim serves this level alone; open sets the next one.
        self.eta.zeroize();
        self.shares.zeroize();
        self.shares = next;
        self.done += 1;
    }

    /// The shares of the level that closes: the lane sums and P's values at level 1, and else P's values with the
    /// derived one put in.
    fn completed(&mut self, received: &[F], zero: F) -> Vec<F> {
        if self.done == 0 {
            let mut s = Vec::with_capacity(PSI_NODES);
            s.extend_from_slice(&self.vector);
            s.extend_from_slice(received);
            self.vector.zeroize();
            return s;
        }
        let l = self.blocks[self.done - 1];
        if self.done + 1 < LEVELS {
            return complete(received, l - 1, 0, self.eta);
        }
        let v = prepend(zero, &self.vector);
        self.vector.zeroize();
        self.vector = v;
        complete(received, l, 1, self.eta)
    }

    /// Its value and its share of G at the last coin rho.
    fn finish(&self, rho: F) -> Result<(F, F), Abort> {
        if self.done != LEVELS {
            return Err(Abort::Order);
        }
        let rho = checked(rho)?;
        Ok((evaluate(0, &self.vector, rho), self.claim(rho)))
    }
}

impl<F: Field> Drop for Side<F> {
    fn drop(&mut self) {
        self.table.zeroize();
        self.linear.zeroize();
        self.omega.zeroize();
        self.lanes.zeroize();
        self.vector.zeroize();
        self.shares.zeroize();
        self.eta.zeroize();
    }
}

/// The first verifier V1, which knows u and l1 and shares a stream with P.
pub struct First<F: Field> {
    side: Side<F>,
}

impl<F: Field> First<F> {
    /// V1 for the relations of this shape, or Malformed if the tables' lengths are wrong.
    pub fn new(shape: &Shape, u: &[F::Base], l1: &[F::Base]) -> Result<First<F>, Abort> {
        Ok(First { side: Side::new(shape, u, l1, true)? })
    }

    /// The next level at its coin: V1 draws u_0 at the last level and then its shares, from the stream of P and V1.
    pub fn level(&mut self, coin: Coin<F>, with_p: &mut Stream) -> Result<(), Abort> {
        match self.step(coin, with_p) {
            Ok(()) => Ok(()),
            Err(e) => {
                self.side.done = ENDED;
                Err(e)
            }
        }
    }

    /// A level, on no error.
    fn step(&mut self, coin: Coin<F>, with_p: &mut Stream) -> Result<(), Abort> {
        let count = self.side.open(coin)?;
        let zero = fresh::<F>(self.side.done + 1 == LEVELS, with_p);
        let mut received = drawn::<F>(count, with_p);
        self.side.close(&received, zero);
        received.zeroize();
        Ok(())
    }

    /// (u', z1') at the last coin: U(rho) and V1's share of G(rho). It consumes V1, so that no second point is opened.
    pub fn finish(self, rho: F) -> Result<(F, F), Abort> {
        self.side.finish(rho)
    }
}

/// The second verifier V2, which knows v and l2, gets P's messages, and shares a stream with P for v_0.
pub struct Second<F: Field> {
    side: Side<F>,
}

impl<F: Field> Second<F> {
    /// V2 for the relations of this shape, or Malformed if the tables' lengths are wrong.
    pub fn new(shape: &Shape, v: &[F::Base], l2: &[F::Base]) -> Result<Second<F>, Abort> {
        Ok(Second { side: Side::new(shape, v, l2, false)? })
    }

    /// The next level at its coin, with P's message: Malformed if it has the wrong length or a value out of range.
    /// At the last level V2 draws v_0 from the stream of P and V2.
    pub fn level(&mut self, coin: Coin<F>, message: &[u8], with_p: &mut Stream) -> Result<(), Abort> {
        match self.step(coin, message, with_p) {
            Ok(()) => Ok(()),
            Err(e) => {
                self.side.done = ENDED;
                Err(e)
            }
        }
    }

    /// A level, on no error. The message is read before any state changes.
    fn step(&mut self, coin: Coin<F>, message: &[u8], with_p: &mut Stream) -> Result<(), Abort> {
        if self.side.done >= LEVELS {
            return Err(Abort::Order);
        }
        let mut received = read::<F>(message, sent(self.side.slots)[self.side.done])?;
        let result = self.take(coin, &received, with_p);
        received.zeroize();
        result
    }

    /// Opens and closes the level on shares that were read whole.
    fn take(&mut self, coin: Coin<F>, received: &[F], with_p: &mut Stream) -> Result<(), Abort> {
        self.side.open(coin)?;
        let zero = fresh::<F>(self.side.done + 1 == LEVELS, with_p);
        self.side.close(received, zero);
        Ok(())
    }

    /// (v', z2') at the last coin: V(rho) and V2's share of G(rho). It consumes V2, so that no second point is opened.
    pub fn finish(self, rho: F) -> Result<(F, F), Abort> {
        self.side.finish(rho)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::below_q;
    use crate::field::{Fq11, Gf256};
    use crate::params::Q;
    use mldsa::Xof;

    fn stream(label: &str, index: u64) -> Stream {
        Xof::labelled(b"nunatak/test").with(&harness::seed::fixed::<32>(label, index)).finish()
    }

    /// Values of the small field for tests, and a way to change one.
    trait Sample: Scalar + PartialEq + core::fmt::Debug {
        fn sample(s: &mut Stream) -> Self;
        fn bump(self) -> Self;
        fn unbump(self) -> Self;
    }

    impl Sample for u8 {
        fn sample(s: &mut Stream) -> u8 {
            s.byte() & 1
        }
        fn bump(self) -> u8 {
            self ^ 1
        }
        fn unbump(self) -> u8 {
            self ^ 1
        }
    }

    impl Sample for u32 {
        fn sample(s: &mut Stream) -> u32 {
            below_q(s)
        }
        fn bump(self) -> u32 {
            self.add(1)
        }
        fn unbump(self) -> u32 {
            self.sub(1)
        }
    }

    /// The verifiers' pairs (u', z1') and (v', z2').
    type Pairs<F> = ((F, F), (F, F));

    /// The tables of one statement.
    #[derive(Clone)]
    struct Tables<B> {
        u: Vec<B>,
        v: Vec<B>,
        l1: Vec<B>,
        l2: Vec<B>,
    }

    /// Random factors and l1, with l2 set so that every relation holds.
    fn true_tables<B: Sample>(shape: &Shape, label: &str) -> Tables<B> {
        let (n, r) = (shape.slots(), shape.relations());
        let mut s = stream(label, 1);
        let mut t = Tables { u: Vec::new(), v: Vec::new(), l1: Vec::new(), l2: Vec::new() };
        for _ in 0..LANES * n {
            t.u.push(B::sample(&mut s));
            t.v.push(B::sample(&mut s));
        }
        for x in 0..LANES {
            let mut slot = 0;
            for j in 0..r {
                let mut sum = B::zero();
                for _ in 0..shape.products[j] {
                    sum = sum.add(t.u[x * n + slot].mul(t.v[x * n + slot]));
                    slot += 1;
                }
                let l1 = B::sample(&mut s);
                t.l1.push(l1);
                t.l2.push(B::zero().sub(sum.add(l1)));
            }
        }
        t
    }

    /// The coins of a run with hidden coins: a seed and LEVELS points.
    fn coins<F: Field>(label: &str) -> ([u8; 32], Vec<F>) {
        let mut s = stream(label, 2);
        let mut seed = [0u8; 32];
        s.squeeze(&mut seed);
        let mut points = Vec::new();
        for _ in 0..LEVELS {
            points.push(F::coin(&mut s));
        }
        (seed, points)
    }

    fn coin_at<F: Field>(seed: [u8; 32], points: &[F], level: usize) -> Coin<F> {
        if level == 0 { Coin::Weights(seed) } else { Coin::Point(points[level - 1]) }
    }

    /// P's messages at all levels, on the given coins.
    fn prove<F: Field>(shape: &Shape, t: &Tables<F::Base>, seed: [u8; 32], points: &[F]) -> Vec<Vec<u8>> {
        let mut p = Prover::<F>::new(shape, &t.u, &t.v).unwrap();
        let (mut with_v1, mut with_v2) = (stream("v1", 3), stream("v2", 3));
        let mut out = Vec::new();
        for i in 0..LEVELS {
            out.push(p.level(coin_at(seed, points, i), &mut with_v1, &mut with_v2).unwrap());
        }
        assert!(p.level(Coin::Point(points[0]), &mut with_v1, &mut with_v2) == Err(Abort::Order));
        out
    }

    /// The verifiers' pairs (u', z1') and (v', z2') on P's messages, with points[LEVELS - 1] as the last coin.
    fn verify<F: Field>(
        shape: &Shape,
        t: &Tables<F::Base>,
        seed: [u8; 32],
        points: &[F],
        messages: &[Vec<u8>],
    ) -> Result<Pairs<F>, Abort> {
        let mut v1 = First::<F>::new(shape, &t.u, &t.l1)?;
        let mut v2 = Second::<F>::new(shape, &t.v, &t.l2)?;
        let (mut with_p1, mut with_p2) = (stream("v1", 3), stream("v2", 3));
        for i in 0..LEVELS {
            v1.level(coin_at(seed, points, i), &mut with_p1)?;
            v2.level(coin_at(seed, points, i), &messages[i], &mut with_p2)?;
        }
        let last = points[LEVELS - 1];
        Ok((v1.finish(last)?, v2.finish(last)?))
    }

    /// A run with hidden coins, with P on tables p and the verifiers on tables t: V2's verdict.
    fn run<F: Field>(
        shape: &Shape,
        p: &Tables<F::Base>,
        t: &Tables<F::Base>,
        label: &str,
    ) -> Result<(), Abort> {
        let (seed, points) = coins::<F>(label);
        let messages = prove::<F>(shape, p, seed, &points);
        let ((u, z1), (v, z2)) = verify(shape, t, seed, &points, &messages)?;
        accept(u, v, z1, z2)
    }

    fn shapes() -> Vec<Shape> {
        let mut mixed = Vec::new();
        for j in 0..400u32 {
            mixed.push([2, 2, 7, 0, 1, 3][(j % 6) as usize]);
        }
        vec![
            Shape { products: vec![1] },
            Shape { products: vec![0, 0] },
            Shape { products: vec![2, 1, 3] },
            Shape { products: mixed },
        ]
    }

    #[test]
    fn plan_ends_at_single_elements() {
        assert_eq!(plan(120_000), vec![19, 19, 19, 18]);
        assert_eq!(sent(120_000), vec![15, 36, 36, 36, 36]);
        assert_eq!(plan(0), vec![1, 1, 1, 1]);
        assert_eq!(sent(1), vec![15, 0, 0, 0, 2]);
        let mut n = 0;
        while n < 3_000_000 {
            let p = plan(n);
            let mut m = if n == 0 { 1 } else { n };
            for i in 0..LEVELS - 1 {
                m = m.div_ceil(p[i]);
            }
            assert_eq!(m, 1);
            assert!(p[LEVELS - 2] >= 1 && p[0] * p[0] * p[0] * p[0] < 16 * n.max(1));
            n = n * 3 / 2 + 1;
        }
    }

    fn honest<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        for shape in shapes() {
            let t = true_tables::<F::Base>(&shape, label);
            assert_eq!(run::<F>(&shape, &t, &t, label), Ok(()));
            let (seed, points) = coins::<F>(label);
            let messages = prove::<F>(&shape, &t, seed, &points);
            let counts = sent(shape.slots());
            for i in 0..LEVELS {
                assert_eq!(messages[i].len(), counts[i] * F::BYTES);
            }
        }
    }

    #[test]
    fn honest_runs_accept() {
        honest::<Gf256>("honest gf256");
        honest::<Fq11>("honest fq11");
    }

    /// One relation made false by a change to one value in one lane, for each table and several places, with P
    /// honest on the false statement: V2 refuses each. The control (no change) is accepted.
    fn flips<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        let shape = Shape { products: vec![2, 1, 3, 2] };
        let (n, r) = (shape.slots(), shape.relations());
        let t = true_tables::<F::Base>(&shape, label);
        assert_eq!(run::<F>(&shape, &t, &t, label), Ok(()));
        for lane in [0, 7, 15] {
            for j in [0, 2, 3] {
                let mut f = t.clone();
                f.l1[lane * r + j] = f.l1[lane * r + j].bump();
                assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof));
                let mut f = t.clone();
                f.l2[lane * r + j] = f.l2[lane * r + j].bump();
                assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof));
            }
            for slot in [0, 3, n - 1] {
                let at = lane * n + slot;
                let mut f = t.clone();
                // A factor whose partner is zero leaves its relation true, so the partner is made nonzero first.
                f.v[at] = F::Base::one();
                f = retrue(&shape, &f);
                assert_eq!(run::<F>(&shape, &f, &f, label), Ok(()));
                let mut g = f.clone();
                g.u[at] = g.u[at].bump();
                assert_eq!(run::<F>(&shape, &g, &g, label), Err(Abort::Proof));
                let mut g = f.clone();
                g.u[at] = F::Base::one();
                g = retrue(&shape, &g);
                g.v[at] = g.v[at].bump();
                assert_eq!(run::<F>(&shape, &g, &g, label), Err(Abort::Proof));
            }
        }
    }

    /// The tables with l2 set again so that every relation holds.
    fn retrue<B: Sample>(shape: &Shape, t: &Tables<B>) -> Tables<B> {
        let (n, r) = (shape.slots(), shape.relations());
        let mut f = t.clone();
        for x in 0..LANES {
            let mut slot = 0;
            for j in 0..r {
                let mut sum = B::zero();
                for _ in 0..shape.products[j] {
                    sum = sum.add(f.u[x * n + slot].mul(f.v[x * n + slot]));
                    slot += 1;
                }
                f.l2[x * r + j] = B::zero().sub(sum.add(f.l1[x * r + j]));
            }
        }
        f
    }

    #[test]
    fn false_relations_are_refused() {
        flips::<Gf256>("flips gf256");
        flips::<Fq11>("flips fq11");
    }

    /// Two errors that cancel in a plain sum are refused: in two relations of one lane, which the weights keep
    /// apart, and in one relation of two lanes, which the lanes' nodes keep apart.
    fn cancelling<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        let shape = Shape { products: vec![2, 1, 3, 2] };
        let r = shape.relations();
        let t = true_tables::<F::Base>(&shape, label);
        let mut f = t.clone();
        f.l1[3 * r] = f.l1[3 * r].bump();
        f.l1[3 * r + 2] = f.l1[3 * r + 2].unbump();
        assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof));
        let mut f = t.clone();
        f.l2[r + 1] = f.l2[r + 1].bump();
        f.l2[9 * r + 1] = f.l2[9 * r + 1].unbump();
        assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof));
    }

    #[test]
    fn cancelling_errors_are_refused() {
        cancelling::<Gf256>("cancel gf256");
        cancelling::<Fq11>("cancel fq11");
    }

    /// u' carries u_0 from the stream of P and V1, and v' carries v_0: another stream moves both, and the run still
    /// accepts. Without the fresh values, u' and v' would be fixed by the statement and the coins.
    #[test]
    fn the_opened_pair_is_padded() {
        let shape = Shape { products: vec![2, 1, 3] };
        let t = true_tables::<u8>(&shape, "padded");
        let (seed, points) = coins::<Gf256>("padded");
        let mut pairs = Vec::new();
        for k in 0..2u64 {
            let mut p = Prover::<Gf256>::new(&shape, &t.u, &t.v).unwrap();
            let mut v1 = First::<Gf256>::new(&shape, &t.u, &t.l1).unwrap();
            let mut v2 = Second::<Gf256>::new(&shape, &t.v, &t.l2).unwrap();
            let (mut p1, mut p2, mut q1, mut q2) =
                (stream("a", k), stream("b", k), stream("a", k), stream("b", k));
            for i in 0..LEVELS {
                let m = p.level(coin_at(seed, &points, i), &mut p1, &mut p2).unwrap();
                v1.level(coin_at(seed, &points, i), &mut q1).unwrap();
                v2.level(coin_at(seed, &points, i), &m, &mut q2).unwrap();
            }
            let ((u, z1), (v, z2)) =
                (v1.finish(points[LEVELS - 1]).unwrap(), v2.finish(points[LEVELS - 1]).unwrap());
            assert_eq!(accept(u, v, z1, z2), Ok(()));
            pairs.push((u, v));
        }
        assert!(pairs[0].0 != pairs[1].0 && pairs[0].1 != pairs[1].1);
    }

    /// The lane form at level 2 gives what the field form gives: the values of G and the fold.
    fn lane_form<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        let mut s = stream(label, 4);
        let (l, b) = (5, 7);
        let mut v = Vec::new();
        let mut us = Vec::new();
        for _ in 0..LANES * l * b {
            v.push(F::Base::sample(&mut s));
        }
        for _ in 0..l * b {
            us.push(F::draw(&mut s));
        }
        let lanes = basis(1, LANES as u32, F::coin(&mut s));
        let vs = at_lanes(&v, &lanes);
        let (one, two) = (middle_lanes(&us, &v, &lanes, l), middle_values(&us, &vs, l));
        assert!(one == two && one.len() == 2 * l - 1);
        let c = basis(1, l as u32, F::coin(&mut s));
        assert!(fold_lanes(&v, &lanes, &c) == fold(&vs, &c));
        // Control: another table gives other values.
        v[3] = v[3].bump();
        assert!(middle_lanes(&us, &v, &lanes, l) != two);
    }

    #[test]
    fn lane_form_matches_field_form() {
        lane_form::<Gf256>("lanes gf256");
        lane_form::<Fq11>("lanes fq11");
    }

    /// The values that middle_values gives are G at nodes 1 to 2L - 1: the sum over nodes 1 to L is <U, V>,
    /// and the values lie on one polynomial of degree 2L - 2.
    #[test]
    fn middle_values_lie_on_g() {
        let mut s = stream("g", 5);
        let (l, b) = (4, 3);
        let mut us = Vec::new();
        let mut vs = Vec::new();
        for _ in 0..l * b {
            us.push(Gf256::draw(&mut s));
            vs.push(Gf256::draw(&mut s));
        }
        let g = middle_values(&us, &vs, l);
        let mut sum = Gf256::zero();
        for k in 0..l {
            sum = sum.add(g[k]);
        }
        assert!(sum == inner(&us, &vs, 0, 0, l * b));
        let z = Gf256::coin(&mut s);
        let (uz, vz) = (fold(&us, &basis(1, l as u32, z)), fold(&vs, &basis(1, l as u32, z)));
        assert!(evaluate(1, &g, z) == inner(&uz, &vz, 0, 0, b));
    }

    /// Each changed byte of each level's message is refused: Malformed at its level, or Proof at the end.
    fn changed_bytes<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        let shape = Shape { products: vec![2, 1, 3] };
        let t = true_tables::<F::Base>(&shape, label);
        let (seed, points) = coins::<F>(label);
        let messages = prove::<F>(&shape, &t, seed, &points);
        let verdict = |m: &[Vec<u8>]| -> Result<(), Abort> {
            let ((u, z1), (v, z2)) = verify(&shape, &t, seed, &points, m)?;
            accept(u, v, z1, z2)
        };
        assert_eq!(verdict(&messages), Ok(()));
        for i in 0..LEVELS {
            for at in 0..messages[i].len() {
                let mut m = messages.to_vec();
                m[i][at] ^= 1 << (at % 8);
                assert!(verdict(&m).is_err(), "level {i} byte {at}");
            }
            let mut m = messages.to_vec();
            m[i].push(0);
            assert_eq!(verdict(&m), Err(Abort::Malformed));
            if !messages[i].is_empty() {
                let mut m = messages.to_vec();
                m[i].pop();
                assert_eq!(verdict(&m), Err(Abort::Malformed));
            }
        }
    }

    #[test]
    fn changed_bytes_are_refused() {
        changed_bytes::<Gf256>("bytes gf256");
        changed_bytes::<Fq11>("bytes fq11");
    }

    #[test]
    fn false_pairs_are_refused() {
        let shape = Shape { products: vec![2, 1, 3] };
        let t = true_tables::<u8>(&shape, "pairs");
        let (seed, points) = coins::<Gf256>("pairs");
        let messages = prove::<Gf256>(&shape, &t, seed, &points);
        let ((u, z1), (v, z2)) = verify(&shape, &t, seed, &points, &messages).unwrap();
        assert_eq!(accept(u, v, z1, z2), Ok(()));
        let one = Gf256::one();
        assert_eq!(accept(u.add(one), v, z1, z2), Err(Abort::Proof));
        assert_eq!(accept(u, v, z1.add(one), z2), Err(Abort::Proof));
        assert_eq!(accept(u, v.add(one), z1, z2), Err(Abort::Proof));
        assert_eq!(accept(u, v, z1, z2.add(one)), Err(Abort::Proof));
    }

    /// A prover that knows the last coin ahead passes with a false relation: it moves its share of G at node 0 by
    /// delta / L_0(rho), where delta is what the test would miss by at rho. This control shows the test is live. The
    /// same messages fail when the last coin is another point.
    fn guessed<F: Field>(label: &str)
    where
        F::Base: Sample,
    {
        let shape = Shape { products: vec![2, 1, 3] };
        let mut f = true_tables::<F::Base>(&shape, label);
        f.l1[5] = f.l1[5].bump();
        let (seed, points) = coins::<F>(label);
        let mut messages = prove::<F>(&shape, &f, seed, &points);
        let ((u, z1), (v, z2)) = verify(&shape, &f, seed, &points, &messages).unwrap();
        assert_eq!(accept(u, v, z1, z2), Err(Abort::Proof));
        let guess = points[LEVELS - 1];
        let delta = u.mul(v).sub(z1).sub(z2);
        let l = plan(shape.slots())[LEVELS - 2];
        let move_by = delta.mul(basis(0, 2 * l as u32, guess)[0].inv());
        let last = &mut messages[LEVELS - 1];
        let share = F::from_bytes(&last[..F::BYTES]).unwrap().add(move_by);
        share.to_bytes(&mut last[..F::BYTES]);
        let ((u, z1), (v, z2)) = verify(&shape, &f, seed, &points, &messages).unwrap();
        assert_eq!(accept(u, v, z1, z2), Ok(()));
        let mut other = points.to_vec();
        other[LEVELS - 1] = F::coin(&mut stream(label, 9));
        let ((u, z1), (v, z2)) = verify(&shape, &f, seed, &other, &messages).unwrap();
        assert_eq!(accept(u, v, z1, z2), Err(Abort::Proof));
    }

    #[test]
    fn a_guessed_coin_does_not_help() {
        guessed::<Gf256>("guess gf256");
        guessed::<Fq11>("guess fq11");
    }

    /// The Fiat-Shamir schedule: P runs all levels, each coin hashed from the digests so far; both verifiers finish
    /// and swap their pairs. Both then test the same four values, so one verdict stands for both.
    fn fiat_shamir<F: Field>(shape: &Shape, t: &Tables<F::Base>) -> Result<(), Abort> {
        let (sid, salt) = ([7u8; 64], [9u8; 32]);
        let first = hash::digest(&salt, b"dealt");
        let mut chain = first.to_vec();
        let mut p = Prover::<F>::new(shape, &t.u, &t.v).unwrap();
        let (mut with_v1, mut with_v2) = (stream("fs v1", 0), stream("fs v2", 0));
        let mut coins = vec![Coin::Oracle(sid, first)];
        let mut messages = Vec::new();
        for i in 0..LEVELS {
            messages.push(p.level(coins[i], &mut with_v1, &mut with_v2).unwrap());
            chain.extend_from_slice(&hash::digest(&salt, &messages[i]));
            coins.push(Coin::Point(F::coin(&mut hash::coin(&sid, &chain))));
        }
        let mut v1 = First::<F>::new(shape, &t.u, &t.l1).unwrap();
        let mut v2 = Second::<F>::new(shape, &t.v, &t.l2).unwrap();
        let (mut with_p1, mut with_p2) = (stream("fs v1", 0), stream("fs v2", 0));
        for i in 0..LEVELS {
            v1.level(coins[i], &mut with_p1).unwrap();
            v2.level(coins[i], &messages[i], &mut with_p2).unwrap();
        }
        let Coin::Point(last) = coins[LEVELS] else { panic!("the last coin is a point") };
        let ((u, z1), (v, z2)) = (v1.finish(last).unwrap(), v2.finish(last).unwrap());
        accept(u, v, z1, z2)
    }

    #[test]
    fn fiat_shamir_runs() {
        for shape in shapes() {
            let t = true_tables::<u8>(&shape, "fs");
            assert_eq!(fiat_shamir::<Gf256>(&shape, &t), Ok(()));
            let t = true_tables::<u32>(&shape, "fs");
            assert_eq!(fiat_shamir::<Fq11>(&shape, &t), Ok(()));
        }
        let shape = Shape { products: vec![2, 1, 3] };
        let mut f = true_tables::<u8>(&shape, "fs false");
        f.l2[17] = f.l2[17].bump();
        assert_eq!(fiat_shamir::<Gf256>(&shape, &f), Err(Abort::Proof));
    }

    /// The oracle's own stream gives the weights. A verifier on another g_0 or another name fails, beside a twin, and
    /// the oracle is no coin of a later level.
    #[test]
    fn the_oracle_gives_the_weights_and_another_first_digest_fails() {
        let (sid, first) = ([7u8; 64], [9u8; 64]);
        let drawn: Vec<Gf256> = weights_of(Coin::<Gf256>::Oracle(sid, first), 3).unwrap();
        let mut oracle = hash::coin(&sid, &first);
        for w in drawn {
            assert!(w == Gf256::draw(&mut oracle));
        }
        let shape = Shape { products: vec![2, 1, 3] };
        let t = true_tables::<u8>(&shape, "oracle");
        let (_, points) = coins::<Gf256>("oracle");
        let at = |first: Coin<Gf256>, i: usize| if i == 0 { first } else { Coin::Point(points[i - 1]) };
        let mut other = first;
        other[63] ^= 1;
        let (good, false_g0, false_sid) =
            (Coin::Oracle(sid, first), Coin::Oracle(sid, other), Coin::Oracle(other, first));
        for (c1, c2, pass) in
            [(good, good, true), (false_g0, good, false), (good, false_g0, false), (false_sid, good, false)]
        {
            let mut p = Prover::<Gf256>::new(&shape, &t.u, &t.v).unwrap();
            let mut v1 = First::<Gf256>::new(&shape, &t.u, &t.l1).unwrap();
            let mut v2 = Second::<Gf256>::new(&shape, &t.v, &t.l2).unwrap();
            let (mut a, mut b, mut c, mut d) =
                (stream("a", 0), stream("b", 0), stream("a", 0), stream("b", 0));
            for i in 0..LEVELS {
                let message = p.level(at(good, i), &mut a, &mut b).unwrap();
                v1.level(at(c1, i), &mut c).unwrap();
                v2.level(at(c2, i), &message, &mut d).unwrap();
            }
            let last = points[LEVELS - 1];
            let ((u, z1), (v, z2)) = (v1.finish(last).unwrap(), v2.finish(last).unwrap());
            assert_eq!(accept(u, v, z1, z2), if pass { Ok(()) } else { Err(Abort::Proof) });
        }
        let mut p = Prover::<Gf256>::new(&shape, &t.u, &t.v).unwrap();
        let (mut a, mut b) = (stream("a", 0), stream("b", 0));
        assert!(p.level(good, &mut a, &mut b).is_ok());
        assert!(p.level(good, &mut a, &mut b) == Err(Abort::Order));
    }

    /// Calls out of turn are refused, and a role that refused a call takes no further one.
    #[test]
    fn calls_out_of_turn_are_refused() {
        let shape = Shape { products: vec![2, 1] };
        let t = true_tables::<u8>(&shape, "order");
        assert!(Prover::<Gf256>::new(&shape, &t.u[1..], &t.v).is_err());
        assert!(First::<Gf256>::new(&shape, &t.u, &t.l1[1..]).is_err());
        assert!(Second::<Gf256>::new(&shape, &t.v[1..], &t.l2).is_err());
        let (mut a, mut b) = (stream("order", 0), stream("order", 1));
        let rho = Gf256::coin(&mut a);
        let mut p = Prover::<Gf256>::new(&shape, &t.u, &t.v).unwrap();
        assert!(p.level(Coin::Point(rho), &mut a, &mut b) == Err(Abort::Order));
        assert!(p.level(Coin::Weights([1; 32]), &mut a, &mut b) == Err(Abort::Order));
        let mut p = Prover::<Gf256>::new(&shape, &t.u, &t.v).unwrap();
        assert!(p.level(Coin::Weights([1; 32]), &mut a, &mut b).is_ok());
        assert!(p.level(Coin::Point(Gf256::node(40)), &mut a, &mut b) == Err(Abort::Malformed));
        assert!(p.level(Coin::Point(rho), &mut a, &mut b) == Err(Abort::Order));
        let mut v1 = First::<Gf256>::new(&shape, &t.u, &t.l1).unwrap();
        v1.level(Coin::Weights([1; 32]), &mut a).unwrap();
        assert!(v1.level(Coin::Weights([1; 32]), &mut a) == Err(Abort::Order));
        assert!(v1.level(Coin::Point(rho), &mut a) == Err(Abort::Order));
        let v1 = First::<Gf256>::new(&shape, &t.u, &t.l1).unwrap();
        assert!(v1.finish(rho) == Err(Abort::Order));
        let mut v2 = Second::<Gf256>::new(&shape, &t.v, &t.l2).unwrap();
        assert!(v2.level(Coin::Point(rho), &[0; 15 * 32], &mut b) == Err(Abort::Order));
        assert!(v2.level(Coin::Weights([1; 32]), &[0; 15 * 32], &mut b) == Err(Abort::Order));
    }

    /// A verifier takes no sixth level, and V2 refuses a value of Fq11 with a coefficient of q or more.
    #[test]
    fn a_sixth_level_and_a_value_out_of_range_are_refused() {
        let shape = Shape { products: vec![2, 1, 3] };
        let t = true_tables::<u32>(&shape, "range");
        let (seed, points) = coins::<Fq11>("range");
        let messages = prove::<Fq11>(&shape, &t, seed, &points);
        let mut v1 = First::<Fq11>::new(&shape, &t.u, &t.l1).unwrap();
        let mut v2 = Second::<Fq11>::new(&shape, &t.v, &t.l2).unwrap();
        let (mut p1, mut p2) = (stream("v1", 3), stream("v2", 3));
        for i in 0..LEVELS {
            v1.level(coin_at(seed, &points, i), &mut p1).unwrap();
            v2.level(coin_at(seed, &points, i), &messages[i], &mut p2).unwrap();
        }
        assert!(v1.level(Coin::Point(points[0]), &mut p1) == Err(Abort::Order));
        assert!(v2.level(Coin::Point(points[0]), &messages[0], &mut p2) == Err(Abort::Order));
        let mut m = messages[0].to_vec();
        m[30..33].copy_from_slice(&[Q as u8, (Q >> 8) as u8, (Q >> 16) as u8]);
        let mut v2 = Second::<Fq11>::new(&shape, &t.v, &t.l2).unwrap();
        let mut p2 = stream("v2", 3);
        assert!(v2.level(Coin::Weights(seed), &m, &mut p2) == Err(Abort::Malformed));
        // Control: the true message is taken.
        let mut v2 = Second::<Fq11>::new(&shape, &t.v, &t.l2).unwrap();
        let mut p2 = stream("v2", 3);
        assert!(v2.level(Coin::Weights(seed), &messages[0], &mut p2).is_ok());
    }

    /// Tests against a slow reference of section 5, sweeps, and the retry.
    mod reference_tests {
        use super::*;

        fn lags<F: Field>(nodes: &[u32], z: F) -> Vec<F> {
            (0..nodes.len())
                .map(|k| {
                    let (mut num, mut den) = (F::one(), F::one());
                    for m in 0..nodes.len() {
                        if m != k {
                            num = num.mul(z.sub(F::node(nodes[m])));
                            den = den.mul(F::node(nodes[k]).sub(F::node(nodes[m])));
                        }
                    }
                    num.mul(den.inv())
                })
                .collect()
        }
        fn at<F: Field>(blocks: &[Vec<F>], nodes: &[u32], z: F) -> Vec<F> {
            let c = lags(nodes, z);
            (0..blocks[0].len())
                .map(|i| (0..blocks.len()).fold(F::zero(), |s, k| s.add(c[k].mul(blocks[k][i]))))
                .collect()
        }
        fn ip<F: Field>(a: &[F], b: &[F]) -> F {
            assert_eq!(a.len(), b.len());
            (0..a.len()).fold(F::zero(), |s, i| s.add(a[i].mul(b[i])))
        }
        fn one_at<F: Field>(vals: &[F], nodes: &[u32], z: F) -> F {
            ip(&lags(nodes, z), vals)
        }
        fn least(m: usize, r: u32) -> usize {
            let mut l = 1usize;
            while (l as u128).pow(r) < m as u128 {
                l += 1;
            }
            l
        }
        fn bytes<F: Field>(v: &[F]) -> Vec<u8> {
            let mut out = vec![0u8; v.len() * F::BYTES];
            for k in 0..v.len() {
                v[k].to_bytes(&mut out[k * F::BYTES..(k + 1) * F::BYTES]);
            }
            out
        }
        fn cut<F: Field>(v: &[F], l: usize) -> Vec<Vec<F>> {
            let b = v.len().div_ceil(l);
            let mut w = v.to_vec();
            w.resize(l * b, F::zero());
            w.chunks(b).map(|c| c.to_vec()).collect()
        }

        /// Section 5, step by step with no speed-up: messages and both pairs.
        fn reference<F: Field>(
            shape: &Shape,
            t: &Tables<F::Base>,
            seed: [u8; 32],
            rho: &[F],
        ) -> (Vec<Vec<u8>>, Pairs<F>) {
            let (n, r) = (shape.slots(), shape.relations());
            let (mut s1, mut s2) = (stream("v1", 3), stream("v2", 3));
            let mut w = hash::weights(&seed);
            let omega: Vec<F> = (0..r).map(|_| F::draw(&mut w)).collect();
            let mut of = Vec::new();
            for j in 0..r {
                for _ in 0..shape.products[j] {
                    of.push(j);
                }
            }
            let width = n.max(1);
            let mut ul = vec![vec![F::zero(); width]; 16];
            let mut vl = vec![vec![F::zero(); width]; 16];
            let (mut e1, mut e2) = (Vec::new(), Vec::new());
            for x in 0..16 {
                for s in 0..n {
                    ul[x][s] = omega[of[s]].mul(F::embed(t.u[x * n + s]));
                    vl[x][s] = F::embed(t.v[x * n + s]);
                }
                let (mut a, mut b) = (F::zero(), F::zero());
                for j in 0..r {
                    a = a.sub(omega[j].mul(F::embed(t.l1[x * r + j])));
                    b = b.sub(omega[j].mul(F::embed(t.l2[x * r + j])));
                }
                e1.push(a);
                e2.push(b);
            }
            let lanes: Vec<u32> = (1..=16).collect();
            let mut msgs = Vec::new();
            let mut m = Vec::new();
            for z in 17..=31u32 {
                let psi = ip(&at(&ul, &lanes, F::node(z)), &at(&vl, &lanes, F::node(z)));
                let pad = F::draw(&mut s1);
                e1.push(pad);
                e2.push(psi.sub(pad));
                m.push(psi.sub(pad));
            }
            msgs.push(bytes(&m));
            let all: Vec<u32> = (1..=31).collect();
            let (mut eta1, mut eta2) = (one_at(&e1, &all, rho[0]), one_at(&e2, &all, rho[0]));
            let (mut u, mut v) = (at(&ul, &lanes, rho[0]), at(&vl, &lanes, rho[0]));
            for level in 2..=5u32 {
                let l = least(u.len(), 6 - level);
                let (mut ub, mut vb) = (cut(&u, l), cut(&v, l));
                let last = level == 5;
                let lo = if last { 0u32 } else { 1 };
                if last {
                    assert_eq!(ub[0].len(), 1);
                    ub.insert(0, vec![F::draw(&mut s1)]);
                    vb.insert(0, vec![F::draw(&mut s2)]);
                }
                let nodes: Vec<u32> = (lo..=l as u32).collect();
                let hi = if last { 2 * l as u32 } else { 2 * l as u32 - 1 };
                let g_nodes: Vec<u32> = (lo..=hi).collect();
                let (mut a, mut b, mut m) = (Vec::new(), Vec::new(), Vec::new());
                for &z in &g_nodes {
                    if z == l as u32 {
                        let (mut x, mut y) = (eta1, eta2);
                        for k in 0..a.len() {
                            if g_nodes[k] >= 1 {
                                x = x.sub(a[k]);
                                y = y.sub(b[k]);
                            }
                        }
                        a.push(x);
                        b.push(y);
                        continue;
                    }
                    let g = ip(&at(&ub, &nodes, F::node(z)), &at(&vb, &nodes, F::node(z)));
                    let pad = F::draw(&mut s1);
                    a.push(pad);
                    b.push(g.sub(pad));
                    m.push(g.sub(pad));
                }
                msgs.push(bytes(&m));
                let p = rho[level as usize - 1];
                eta1 = one_at(&a, &g_nodes, p);
                eta2 = one_at(&b, &g_nodes, p);
                u = at(&ub, &nodes, p);
                v = at(&vb, &nodes, p);
            }
            assert!(u.len() == 1 && v.len() == 1);
            (msgs, ((u[0], eta1), (v[0], eta2)))
        }

        fn shape_of(n: usize, k: usize) -> Shape {
            let mut products = Vec::new();
            let (mut left, mut i) = (n, k);
            while left > 0 {
                let p = [2usize, 0, 7, 1, 3][i % 5].min(left);
                products.push(p as u32);
                left -= p;
                i += 1;
            }
            products.push(0);
            Shape { products }
        }

        fn against_reference<F: Field>(label: &str)
        where
            F::Base: Sample,
        {
            let mut sizes: Vec<usize> = (0..40).collect();
            sizes.extend([63, 64, 65, 80, 81, 82, 100, 255, 256, 257, 624, 625, 626]);
            for n in sizes {
                let shape = shape_of(n, n);
                for falsify in [false, true] {
                    let mut t = true_tables::<F::Base>(&shape, label);
                    if falsify {
                        let k = (n * 7) % t.l1.len();
                        t.l1[k] = t.l1[k].bump();
                    }
                    let (seed, points) = coins::<F>(&format!("{label} {n}"));
                    let m = prove::<F>(&shape, &t, seed, &points);
                    let (rm, rp) = reference::<F>(&shape, &t, seed, &points);
                    assert!(m == rm, "messages differ at {n}");
                    let got = verify(&shape, &t, seed, &points, &m).unwrap();
                    assert!(got == rp, "pairs differ at {n}");
                    let ((u, z1), (v, z2)) = got;
                    assert_eq!(accept(u, v, z1, z2).is_ok(), !falsify, "verdict at {n}");
                }
            }
            let empty = Shape { products: vec![] };
            let t = true_tables::<F::Base>(&empty, label);
            assert_eq!(run::<F>(&empty, &t, &t, label), Ok(()));
        }

        #[test]
        fn messages_pairs_and_verdicts_match_the_slow_reference() {
            against_reference::<Gf256>("ref gf");
            against_reference::<Fq11>("ref fq");
        }

        fn sweep<F: Field>(label: &str)
        where
            F::Base: Sample,
        {
            for n in [0usize, 1, 5, 17, 83] {
                let shape = shape_of(n, 0);
                let r = shape.relations();
                let t = true_tables::<F::Base>(&shape, label);
                let (seed, points) = coins::<F>(label);
                let m = prove::<F>(&shape, &t, seed, &points);
                let ((u, z1), (v, z2)) = verify(&shape, &t, seed, &points, &m).unwrap();
                assert_eq!(accept(u, v, z1, z2), Ok(()), "{n}");
                for (k, first) in (0..LANES * r).flat_map(|k| [(k, true), (k, false)]) {
                    let mut f = t.clone();
                    let part = if first { &mut f.l1 } else { &mut f.l2 };
                    part[k] = part[k].bump();
                    let ((u, z1), (v, z2)) = verify(&shape, &f, seed, &points, &m).unwrap();
                    assert!(accept(u, v, z1, z2).is_err(), "{n} {k} {first}");
                }
                for (k, first) in (0..LANES * n).flat_map(|k| [(k, true), (k, false)]) {
                    let mut f = t.clone();
                    (if first { &mut f.v } else { &mut f.u })[k] = F::Base::one();
                    let mut f = retrue(&shape, &f);
                    assert_eq!(run::<F>(&shape, &f, &f, label), Ok(()), "{n} {k} {first}");
                    let factor = if first { &mut f.u } else { &mut f.v };
                    factor[k] = factor[k].bump();
                    assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof), "{n} {k} {first}");
                }
            }
        }

        #[test]
        fn each_false_linear_part_and_factor_is_refused() {
            sweep::<Gf256>("sweep gf");
            sweep::<Fq11>("sweep fq");
        }

        #[test]
        fn the_plan_takes_the_least_blocks_at_each_level() {
            for n in 0..200_000usize {
                let p = plan(n);
                let mut m = n.max(1);
                for i in 0..4 {
                    assert_eq!(p[i], least(m, 4 - i as u32));
                    if i == 3 {
                        assert_eq!(p[i], m);
                    }
                    m = m.div_ceil(p[i]);
                }
                assert_eq!(m, 1);
            }
        }

        /// A prover that knows coin i ahead repairs a false statement at level i, and fails at another coin.
        fn known_coin<F: Field>(label: &str)
        where
            F::Base: Sample,
        {
            let shape = shape_of(200, 0);
            let mut f = true_tables::<F::Base>(&shape, label);
            f.l1[5] = f.l1[5].bump();
            let (seed, points) = coins::<F>(label);
            let honest = prove::<F>(&shape, &f, seed, &points);
            let miss = |m: &[Vec<u8>], p: &[F]| {
                let ((u, z1), (v, z2)) = verify(&shape, &f, seed, p, m).unwrap();
                u.mul(v).sub(z1).sub(z2)
            };
            for i in 0..LEVELS {
                // The miss is affine in the last value of message i.
                let mut m = honest.clone();
                let at = m[i].len() - F::BYTES;
                let x = F::from_bytes(&m[i][at..]).unwrap();
                let d0 = miss(&m, &points);
                x.add(F::one()).to_bytes(&mut m[i][at..]);
                let slope = miss(&m, &points).sub(d0);
                x.sub(d0.mul(slope.inv())).to_bytes(&mut m[i][at..]);
                assert!(miss(&m, &points).is_zero());
                // The repaired message with another coin i (P honest after it) fails.
                let mut other = points.clone();
                other[i] = F::coin(&mut stream(label, 77));
                let mut again = prove::<F>(&shape, &f, seed, &other);
                again[i] = m[i].clone();
                assert!(!miss(&again, &other).is_zero(), "level {i}");
            }
        }

        #[test]
        fn a_prover_that_knows_a_coin_repairs_a_false_statement_and_fails_at_another() {
            known_coin::<Gf256>("known gf");
            known_coin::<Fq11>("known fq");
        }

        #[test]
        fn a_last_point_that_is_a_node_is_refused() {
            let shape = Shape { products: vec![2, 1, 3] };
            let t = true_tables::<u8>(&shape, "node");
            let (seed, mut points) = coins::<Gf256>("node");
            let m = prove::<Gf256>(&shape, &t, seed, &points);
            assert!(verify(&shape, &t, seed, &points, &m).is_ok(), "the twin with its drawn last point");
            points[LEVELS - 1] = Gf256::node(1);
            assert!(verify(&shape, &t, seed, &points, &m).err() == Some(Abort::Malformed));
        }

        #[test]
        fn is_zero_reads_every_word_and_draw_reads_the_stream_in_order() {
            for i in 0..4 {
                let mut a = [0u64; 4];
                a[i] = 1;
                assert!(!Gf256(a).is_zero());
            }
            for i in 0..11 {
                let mut a = [0u32; 11];
                a[i] = 1;
                assert!(!Fq11(a).is_zero());
            }
            let mut b = [0u8; 32];
            stream("d", 0).squeeze(&mut b);
            assert!(Gf256::draw(&mut stream("d", 0)) == Gf256::from_bytes(&b).unwrap());
            let mut s = stream("d", 1);
            let c: Vec<u32> = (0..11).map(|_| below_q(&mut s)).collect();
            assert!(Fq11::draw(&mut stream("d", 1)).0.to_vec() == c);
        }

        /// A false statement, a short message at level 3, then the same level again: the result of the run.
        fn retry<F: Field>(label: &str, n: usize) -> Result<(), Abort>
        where
            F::Base: Sample,
        {
            let shape = shape_of(n, 0);
            let mut f = true_tables::<F::Base>(&shape, label);
            let truth = f.l2.clone();
            for k in 0..f.l2.len() {
                f.l2[k] = F::Base::zero().sub(f.l1[k]);
            }
            let wrong = (0..truth.len()).filter(|&k| truth[k] != f.l2[k]).count();
            assert!(wrong > 0);
            assert_eq!(run::<F>(&shape, &f, &f, label), Err(Abort::Proof));
            let mut cheat = f.clone();
            for x in cheat.v.iter_mut() {
                *x = F::Base::zero();
            }
            let (seed, points) = coins::<F>(label);
            let m = prove::<F>(&shape, &cheat, seed, &points);
            let ((u, z1), (v, z2)) = verify(&shape, &f, seed, &points, &m).unwrap();
            assert_eq!(accept(u, v, z1, z2), Err(Abort::Proof));
            let mut v1 = First::<F>::new(&shape, &f.u, &f.l1)?;
            let mut v2 = Second::<F>::new(&shape, &f.v, &f.l2)?;
            let (mut p1, mut p2) = (stream("v1", 3), stream("v2", 3));
            for i in 0..LEVELS {
                v1.level(coin_at(seed, &points, i), &mut p1)?;
                if i == 2 {
                    assert!(v2.level(coin_at(seed, &points, i), &[0], &mut p2) == Err(Abort::Malformed));
                }
                v2.level(coin_at(seed, &points, i), &m[i], &mut p2)?;
            }
            let ((u, z1), (v, z2)) = (v1.finish(points[4])?, v2.finish(points[4])?);
            accept(u, v, z1, z2)
        }

        /// After a refused message V2 takes no further call, so the wiped state cannot be folded again.
        #[test]
        fn a_retry_after_an_error_is_refused() {
            for n in [6, 1000] {
                assert_eq!(retry::<Gf256>("retry gf", n), Err(Abort::Order));
                assert_eq!(retry::<Fq11>("retry fq", n), Err(Abort::Order));
            }
        }

        #[test]
        fn a_retry_at_level_1_is_refused() {
            let shape = Shape { products: vec![2, 1, 3] };
            let t = true_tables::<u8>(&shape, "retry1");
            let (seed, points) = coins::<Gf256>("retry1");
            let m = prove::<Gf256>(&shape, &t, seed, &points);
            let mut v2 = Second::<Gf256>::new(&shape, &t.v, &t.l2).unwrap();
            let mut p2 = stream("v2", 3);
            assert!(v2.level(Coin::Weights(seed), &[], &mut p2) == Err(Abort::Malformed));
            assert!(v2.level(Coin::Weights(seed), &m[0], &mut p2) == Err(Abort::Order));
        }

        /// The caller's duty to compare coins is real. Under Fiat-Shamir with no comparison, V1's coins are fixed first
        /// (false digests from P) and V2 hashes P's messages; with l2 = 0 and each lane of v of even weight, a prover
        /// that has seen (u', z1') passes though about half the relations are false.
        #[test]
        fn unequal_coins_need_the_comparison() {
            type F = Gf256;
            let shape = Shape { products: vec![2; 500] };
            let (n, pl) = (shape.slots(), plan(shape.slots()));
            let mut t = true_tables::<u8>(&shape, "unequal");
            for x in 0..LANES {
                let parity = t.v[x * n..(x + 1) * n].iter().fold(0, |a, b| a ^ b);
                t.v[x * n] ^= parity;
            }
            let truth = retrue(&shape, &t).l2;
            for k in 0..t.l2.len() {
                t.l2[k] = 0;
            }
            assert!(truth.iter().filter(|&&b| b == 1).count() > truth.len() / 4);
            // V1 on coins from digests that P made up.
            let (seed1, pts1) = coins::<F>("made up");
            let mut v1 = First::<F>::new(&shape, &t.u, &t.l1).unwrap();
            let mut p1 = stream("v1", 3);
            for i in 0..LEVELS {
                v1.level(coin_at(seed1, &pts1, i), &mut p1).unwrap();
            }
            let (a, c) = v1.finish(pts1[4]).unwrap();
            // P's messages to V2: H(Z) = a * (sum of V(Z)) - (product of later L) c.
            let times = |k: usize| if k % 2 == 1 { c } else { F::zero() };
            let sum = |v: &[F]| v.iter().fold(F::zero(), |s, x| s.add(*x));
            let (sid, salt) = ([7u8; 64], [9u8; 32]);
            let mut chain = hash::digest(&salt, b"dealt").to_vec();
            let mut seed = [0u8; 32];
            hash::coin(&sid, &chain).squeeze(&mut seed);
            let mut v2 = Second::<F>::new(&shape, &t.v, &t.l2).unwrap();
            let mut p2 = stream("v2", 3);
            let vl: Vec<Vec<F>> =
                (0..16).map(|x| (0..n).map(|s| F::embed(t.v[x * n + s])).collect()).collect();
            let lanes: Vec<u32> = (1..=16).collect();
            let later: usize = pl.iter().product();
            let m: Vec<F> =
                (17..=31).map(|z| a.mul(sum(&at(&vl, &lanes, F::node(z)))).sub(times(later))).collect();
            let mut msg = bytes(&m);
            v2.level(Coin::Weights(seed), &msg, &mut p2).unwrap();
            chain.extend_from_slice(&hash::digest(&salt, &msg));
            let mut rho = F::coin(&mut hash::coin(&sid, &chain));
            let mut v = at(&vl, &lanes, rho);
            for i in 0..4 {
                let l = pl[i];
                let mut vb = cut(&v, l);
                let lo = if i == 3 { 0 } else { 1 };
                if i == 3 {
                    vb.insert(0, vec![F::draw(&mut stream("v2", 3))]);
                }
                let nodes: Vec<u32> = (lo..=l as u32).collect();
                let hi = 2 * l as u32 - lo;
                let later: usize = pl[i + 1..].iter().product();
                let m: Vec<F> = (lo..=hi)
                    .filter(|&z| z != l as u32)
                    .map(|z| a.mul(sum(&at(&vb, &nodes, F::node(z)))).sub(times(later)))
                    .collect();
                msg = bytes(&m);
                v2.level(Coin::Point(rho), &msg, &mut p2).unwrap();
                chain.extend_from_slice(&hash::digest(&salt, &msg));
                rho = F::coin(&mut hash::coin(&sid, &chain));
                v = at(&vb, &nodes, rho);
            }
            let (vv, z2) = v2.finish(rho).unwrap();
            assert!(accept(a, vv, c, z2) == Ok(()) && rho != pts1[4]);
        }
    }
}
