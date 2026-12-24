//! Keccak by layers (shared tools, section 7.1): the calls and ANDs of the witness, reduced to 64 claims on its bits.
use crate::Refusal;
use crate::constants::System;
use crate::field::{E2, Field, eq_at, eq_table};
use crate::inner_hash::{RC, RHO};
use crate::outer_hash::{Rounds, ceil_log2};

/// pi(x + 5 y) = y + 5 ((2 x + 3 y) mod 5): where lane x + 5 y goes.
fn pi(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    y + 5 * ((2 * x + 3 * y) % 5)
}

/// lf = ceil(log2(nb + na)): the coordinates of a bank of calls or ANDs.
pub fn lf(sys: &System) -> usize {
    ceil_log2((sys.nb + sys.na) as u64) as usize
}

/// The degree n of the top layer's round k: 3 on y, j and bk, and 2 on z and u.
pub fn top_degree(k: usize, lf: usize) -> usize {
    let on_y = k >= 6 && k < 9;
    let on_j_or_bk = k >= 12 && k < 13 + lf;
    if on_y || on_j_or_bk { 3 } else { 2 }
}

/// A word outside the state of the layer below: a column of an instance, or a round constant.
enum Word {
    /// A column of a call.
    Call(usize),
    /// A column of an AND.
    And(usize),
    /// A round constant of a call.
    Constant(u64),
}

/// A word that is carried down to the linear check, in half j, with its coefficient and the layer it comes from.
struct Carried {
    word: Word,
    j: usize,
    coef: E2,
    origin: usize,
}

/// What a layer leaves to the next: the point on z, the weights pl on y, the point on the front row, and eta.
struct Layer {
    rz: Vec<E2>,
    pl: Vec<E2>,
    rt: Vec<E2>,
    eta: E2,
}

impl Layer {
    /// g_(x + 5 y) = eta^(x + 1) pl_y: the weight of each lane in the claim that Close left.
    fn lane_weights(&self) -> [E2; 25] {
        let mut g = [E2::ZERO; 25];
        let mut power = self.eta;
        for x in 0..5 {
            for y in 0..5 {
                g[x + 5 * y] = power * self.pl[y];
            }
            power *= self.eta;
        }
        g
    }
}

/// Eq_n(o): one round of degree n under the factor eq(o, .), which binds one coordinate.
fn eq_n(t: &mut Rounds, claim: &mut E2, o: E2, n: usize) -> Result<E2, Refusal> {
    let h = t.reads(n)?;
    t.pow(n as u64)?;
    let r = t.chal();
    let mut power = r;
    for i in 0..n {
        *claim += (o + power) * h[i];
        power *= r;
    }
    Ok(r)
}

/// Cubic: one plain round of degree 3.
fn cubic(t: &mut Rounds, claim: &mut E2) -> Result<E2, Refusal> {
    let c = t.reads(3)?;
    t.pow(3)?;
    let r = t.chal();
    let r1 = r + E2::ONE;
    *claim = c[0] + r * (*claim + r1 * (c[1] + r1 * c[2]));
    Ok(r)
}

/// Close(w): takes off chi of the five lanes B of a row, and batches them into a claim on the state below.
fn close(t: &mut Rounds, claim: &mut E2, w: &[E2; 5]) -> Result<E2, Refusal> {
    let b = t.reads(5)?;
    t.pow(5)?;
    let eta = t.chal();
    let mut power = eta;
    for x in 0..5 {
        *claim += w[x] * (b[x] + b[(x + 2) % 5] + b[(x + 1) % 5] * b[(x + 2) % 5]) + power * b[x];
        power *= eta;
    }
    Ok(eta)
}

/// The sum of a table's entries.
fn sum(a: &[E2]) -> E2 {
    let mut s = E2::ZERO;
    for i in 0..a.len() {
        s += a[i];
    }
    s
}

/// sum_(first <= bk < end) a[bk] b[bk]: a sum over a range of banks.
fn over_banks(a: &[E2], b: &[E2], first: usize, end: usize) -> E2 {
    let mut s = E2::ZERO;
    for bk in first..end {
        s += a[bk] * b[bk];
    }
    s
}

/// sum_z a[z + d] b[z], with z + d modulo 64: a rotation by d between two tables on z.
fn rotated(a: &[E2], b: &[E2], d: usize) -> E2 {
    let mut s = E2::ZERO;
    for z in 0..64 {
        s += a[(z + d) % 64] * b[z];
    }
    s
}

/// The top layer: a zerocheck of the last chi of each half against the committed outputs.
fn top_layer(
    t: &mut Rounds,
    sys: &System,
    claim: &mut E2,
    carried: &mut Vec<Carried>,
) -> Result<Layer, Refusal> {
    let lf = lf(sys);
    let fv = 7 + lf;
    t.pow(13 + fv as u64)?;
    let zeta = t.chal();
    let r0 = t.chals(9 + fv);
    let mut r = Vec::with_capacity(9 + fv);
    for k in 0..9 + fv {
        r.push(eq_n(t, claim, r0[k], top_degree(k, lf))?);
    }
    let pl = eq_table(&r[6..9]);
    let rt = r[9..].to_vec();
    let rj = rt[3];
    let ca = sum(&eq_table(&rt[4..4 + lf])[..sys.nb]);
    // The mask: after twelve rounds (j = 1), a call commits lanes 0 to 6 and 17 to 24 alone.
    let mut w = [E2::ZERO; 5];
    let mut power = E2::ONE;
    for x in 0..5 {
        let off = if x < 2 {
            pl[2] + pl[3] + pl[4] + ca * pl[4]
        } else {
            pl[1] + pl[2] + pl[3] + pl[4] + ca * (pl[3] + pl[4])
        };
        w[x] = power * (E2::ONE + rj * off);
        power *= zeta;
    }
    let eta = close(t, claim, &w)?;
    for l in 0..25 {
        let coef = w[l % 5] * pl[l / 5];
        carried.push(Carried { word: Word::Call(24 + l), j: 0, coef, origin: 5 });
        if l < 7 {
            carried.push(Carried { word: Word::Call(49 + l), j: 1, coef, origin: 5 });
        }
        if l >= 17 {
            carried.push(Carried { word: Word::Call(39 + l), j: 1, coef, origin: 5 });
        }
    }
    let eta2 = eta * eta;
    for y in 0..8 {
        carried.push(Carried { word: Word::And(y), j: 0, coef: (w[1] + w[4] + eta2) * pl[y], origin: 5 });
        carried.push(Carried {
            word: Word::And(8 + y),
            j: 0,
            coef: (w[0] + w[2] + eta2 * eta) * pl[y],
            origin: 5,
        });
        carried.push(Carried { word: Word::And(16 + y), j: 0, coef: w[0] * pl[y], origin: 5 });
    }
    for j in 0..2 {
        carried.push(Carried { word: Word::Constant(RC[12 + 6 * j + 5]), j, coef: w[0] * pl[0], origin: 5 });
    }
    Ok(Layer { rz: r[..6].to_vec(), pl, rt, eta })
}

/// Layer i < 5: pulls the claim back through theta, rho and pi of round i + 1 and chi of round i. Gives kf_i too.
fn lower_layer(
    t: &mut Rounds,
    i: usize,
    above: &Layer,
    claim: &mut E2,
    carried: &mut Vec<Carried>,
) -> Result<(Layer, E2), Refusal> {
    let g = above.lane_weights();
    let mut r = Vec::with_capacity(9);
    for _ in 0..9 {
        r.push(cubic(t, claim)?);
    }
    let pl = eq_table(&r[6..9]);
    let mut rt = Vec::with_capacity(above.rt.len());
    for k in 0..above.rt.len() {
        rt.push(eq_n(t, claim, above.rt[k], 2)?);
    }
    let (old_z, new_z) = (eq_table(&above.rz), eq_table(&r[..6]));
    let ps = sum(&pl[..5]);
    let mut w = [E2::ZERO; 5];
    for x in 0..5 {
        for y in 0..5 {
            let (l0, l1, l4) = (x + 5 * y, (x + 1) % 5 + 5 * y, (x + 4) % 5 + 5 * y);
            w[x] += pl[y] * g[pi(l0)] * rotated(&old_z, &new_z, RHO[l0])
                + ps * g[pi(l1)] * rotated(&old_z, &new_z, RHO[l1])
                + ps * g[pi(l4)] * rotated(&old_z, &new_z, RHO[l4] + 1);
        }
    }
    let eta = close(t, claim, &w)?;
    let kf = pl[0] * rotated(&old_z, &new_z, 0);
    for j in 0..2 {
        carried.push(Carried { word: Word::Constant(RC[12 + 6 * j + i]), j, coef: w[0] * pl[0], origin: i });
    }
    Ok((Layer { rz: r[..6].to_vec(), pl, rt, eta }, kf))
}

/// The linear check: the claim on the input states and the carried words becomes 64 claims s_z at the point rp.
fn linear_check(
    t: &mut Rounds,
    sys: &System,
    last: &Layer,
    mut claim: E2,
    carried: &[Carried],
) -> Result<(Vec<E2>, Vec<E2>), Refusal> {
    let lf = lf(sys);
    let g = last.lane_weights();
    // The round order is u_3, u_4, u_5, j, bk_0, ..., bk_(lf-1), u_0, u_1, u_2.
    let rt = &last.rt;
    let ru = [rt[4 + lf], rt[5 + lf], rt[6 + lf], rt[0], rt[1], rt[2]];
    let half = [E2::ONE + rt[3], rt[3]];
    let rb = eq_table(&rt[4..4 + lf]);
    let lz = eq_table(&last.rz);
    let calls = sum(&rb[..sys.nb]);
    for c in carried {
        if let Word::Constant(word) = c.word {
            let mut bits = E2::ZERO;
            for z in 0..64 {
                if (word >> z) & 1 == 1 {
                    bits += lz[z];
                }
            }
            claim += half[c.j] * calls * c.coef * bits;
        }
    }
    let mut r = Vec::with_capacity(6 + lf);
    for _ in 0..6 + lf {
        r.push(super::plain(t, &mut claim)?);
    }
    let (rc, sb) = (&r[..6], eq_table(&r[6..]));
    let s = t.read_list(64)?;
    // qb(kind, j) is half[j] times one of these.
    let (q_call, q_and) = (over_banks(&rb, &sb, 0, sys.nb), over_banks(&rb, &sb, sys.nb, sys.nb + sys.na));
    let (mut ga, mut gb) = ([E2::ZERO; 25], [E2::ZERO; 25]);
    for l in 0..25 {
        ga[l] = g[pi(l)] * rotated(&lz, &s, RHO[l]);
        gb[l] = g[pi(l)] * rotated(&lz, &s, RHO[l] + 1);
    }
    let mut total = E2::ZERO;
    for l in 0..25 {
        let x = l % 5;
        let mut wt = ga[l];
        for y in 0..5 {
            wt += ga[(x + 1) % 5 + 5 * y] + gb[(x + 4) % 5 + 5 * y];
        }
        // Half 1 starts from the state after six rounds; half 0 from the input, whose lane 16 is zero.
        let mut v = half[1] * q_call * eq_at(rc, 24 + l as u64);
        if l != 16 {
            v += half[0] * q_call * eq_at(rc, if l < 16 { l as u64 } else { l as u64 - 1 });
        }
        total += v * wt;
    }
    let mut columns = E2::ZERO;
    for c in carried {
        match c.word {
            Word::Call(column) => columns += half[c.j] * q_call * c.coef * eq_at(rc, column as u64),
            Word::And(column) => columns += half[c.j] * q_and * c.coef * eq_at(rc, column as u64),
            Word::Constant(_) => {}
        }
    }
    if total + rotated(&lz, &s, 0) * columns != claim {
        return Err(Refusal::Proof("lincheck"));
    }
    let mut rp = [&ru[..], &r[..]].concat();
    rp.resize(sys.mu, E2::ZERO);
    Ok((rp, s))
}

/// Keccak: gives the physical point rp and the claims s_0 to s_63 on the bits of W there.
pub fn keccak(t: &mut Rounds, sys: &System) -> Result<(Vec<E2>, Vec<E2>), Refusal> {
    let mut claim = E2::ZERO;
    let mut carried = Vec::new();
    let mut layer = top_layer(t, sys, &mut claim, &mut carried)?;
    let mut kf = [E2::ONE; 5];
    for i in (0..5).rev() {
        (layer, kf[i]) = lower_layer(t, i, &layer, &mut claim, &mut carried)?;
    }
    for c in carried.iter_mut() {
        for i in 0..c.origin {
            c.coef *= kf[i];
        }
    }
    linear_check(t, sys, &layer, claim, &carried)
}
