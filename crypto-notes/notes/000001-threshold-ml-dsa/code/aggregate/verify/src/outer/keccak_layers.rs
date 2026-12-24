//! Keccak by layers (outer proof, section 7.1): the six layers, over the field of either outer proof.

use crate::Check;
use crate::Error;
use crate::Layout;
use crate::check;
use crate::shake::RC;
use crate::shake::RHO;
use crate::subfield::Fe;
use alloc::vec::Vec;

/// What the layers need of a transcript.
pub trait FrontTx<F> {
    /// One element, absorbed.
    fn read(&mut self) -> Result<F, Error>;
    /// One challenge.
    fn chal(&mut self) -> Result<F, Error>;
    /// The nonce before a round of this degree.
    fn pow(&mut self, deg: u32) -> Result<(), Error>;
    /// A list of n elements, limb-major.
    fn read_list(&mut self, n: usize) -> Result<Vec<F>, Error>;
}

/// The source of a carried word: a column or a constant.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Src {
    Col(u32),
    Const(u64),
}

/// A carried word. Its kind is 4 j + class, for the half j and the class of banks.
#[derive(Clone, Copy, Debug)]
pub struct Carried<F> {
    pub kind: u8,
    pub src: Src,
    pub cc: F,
    pub origin: u8,
}

/// What the last layer hands to the linear check.
pub struct Form<F> {
    pub gam: [F; 25],
    pub rz: [F; 6],
    /// The point on the bits of a front row: instance, half and bank.
    pub rho: Vec<F>,
    /// The carried words, with their coefficients scaled.
    pub carried: Vec<Carried<F>>,
    pub claim: F,
}

/// eq(r, x) over the bits of x.
pub(crate) fn eq_bits<F: Fe>(r: &[F], x: usize) -> F {
    let mut e = F::ONE;
    for k in 0..r.len() {
        e = e * if x >> k & 1 == 1 { r[k] } else { F::ONE + r[k] }
    }
    e
}
/// eq(r, x) for each x.
pub(crate) fn eq_array<F: Fe, const N: usize>(r: &[F]) -> [F; N] {
    let mut t = [F::ZERO; N];
    t[0] = F::ONE;
    for k in 0..r.len() {
        let rk = r[k];
        for x in 0..1 << k {
            t[x + (1 << k)] = t[x] * rk;
            t[x] = t[x] + t[x + (1 << k)]
        }
    }
    t
}
/// The sum over a range of banks b of the product of `w[k][bit k of b]`, in time linear in the bits.
pub(crate) fn bank_sum<F: Fe>(banks: core::ops::Range<usize>, w: &[[F; 2]]) -> F {
    if banks.start >= banks.end {
        return F::ZERO;
    }
    below(banks.end, w) + below(banks.start, w)
}
/// The same over the banks below n.
fn below<F: Fe>(n: usize, w: &[[F; 2]]) -> F {
    let (mut part, mut all) = (F::ZERO, F::ONE);
    for k in 0..w.len() {
        let (zero, one) = (w[k][0], w[k][1]);
        part = if n >> k & 1 == 1 { zero * all + one * part } else { zero * part };
        all = all * (zero + one)
    }
    if n >> w.len() == 0 { part } else { all }
}
/// The factors of eq(r, .) for bank_sum.
pub(crate) fn eq_factors<F: Fe>(r: &[F]) -> Vec<[F; 2]> {
    let mut factors = Vec::with_capacity(r.len());
    for k in 0..r.len() {
        factors.push([F::ONE + r[k], r[k]])
    }
    factors
}
/// The weights of theta: each lane's own term, and the sum that a column takes from its two neighbours.
pub(crate) fn theta_terms<F: Fe>(gam: &[F; 25], rr: &[F; 64]) -> ([F; 25], [F; 5]) {
    let mut own = [F::ZERO; 25];
    for l in 0..25 {
        own[l] = gam[pi(l)] * rr[RHO[l] as usize % 64]
    }
    let mut column = [F::ZERO; 5];
    for x in 0..5 {
        let mut t = F::ZERO;
        for y in 0..5 {
            let l = (x + 4) % 5 + 5 * y;
            t = t + own[(x + 1) % 5 + 5 * y] + gam[pi(l)] * rr[(RHO[l] as usize + 1) % 64]
        }
        column[x] = t
    }
    (own, column)
}
pub(crate) fn pow_f<F: Fe>(a: F, n: usize) -> F {
    let mut p = F::ONE;
    for _ in 0..n {
        p = p * a
    }
    p
}
/// The map pi on lanes.
pub fn pi(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    y + 5 * ((2 * x + 3 * y) % 5)
}
/// The constant RC(j, i).
pub fn rc(j: usize, i: usize) -> u64 {
    RC[12 + 6 * j + i]
}
/// The ceiling of log2 n.
pub(crate) fn clog2(n: usize) -> usize {
    let mut k = 0;
    while (1usize << k) < n {
        k += 1
    }
    k
}
pub(crate) fn lam_table<F: Fe>(rz: &[F; 6]) -> [F; 64] {
    eq_array(rz)
}
/// The sum of lam_z over the set bits z of w.
pub(crate) fn lam_dot<F: Fe>(lam: &[F; 64], w: u64) -> F {
    let mut s = F::ZERO;
    for z in 0..64 {
        if w >> z & 1 == 1 {
            s += lam[z]
        }
    }
    s
}

/// The sizes of the front. Class 0 holds the first nn banks of calls, class 1 the other calls, class 2 ANDs
/// and class 3 free words. All pins have nn = 0, and the specification has no class 0.
pub(crate) struct Sizes {
    pub(crate) lu: usize,
    pub(crate) lf: usize,
    pub(crate) v: usize,
    pub(crate) lb: usize,
    pub(crate) nn: usize,
    pub(crate) nb: usize,
    pub(crate) na: usize,
}
pub(crate) fn kind_j(kind: u8) -> usize {
    (kind >> 2 & 1) as usize
}
pub(crate) fn kind_cls(kind: u8) -> usize {
    (kind & 3) as usize
}
impl Sizes {
    pub(crate) fn of(lay: &Layout) -> Result<Self, Error> {
        let (lu, nn, nb, na, mu) = (lay.lu, lay.nn, lay.nb, lay.na, lay.mu);
        check(lu >= 4 && nb + na >= 1 && nn <= nb && mu >= lu + 6, Check::Layout)?;
        let lf = clog2(nb + na);
        let lb = mu - 6 - lu;
        check(lf <= lb && lb < 32 && lu < 32, Check::Layout)?;
        Ok(Self { lu, lf, v: lu + 1 + lf, lb, nn, nb, na })
    }
    /// The banks of a class.
    pub(crate) fn class_banks(&self, cls: usize) -> core::ops::Range<usize> {
        match cls {
            0 => 0..self.nn,
            1 => self.nn..self.nb,
            2 => self.nb..self.nb + self.na,
            _ => self.nb + self.na..1 << self.lf,
        }
    }
    /// The places of the half, of bank bit k and of instance bit k in the round order.
    fn j_pos(&self) -> usize {
        self.lu - 3
    }
    fn b_pos(&self, k: usize) -> usize {
        self.lu - 2 + k
    }
    fn u_pos(&self, k: usize) -> usize {
        if k < 3 { self.lu - 2 + self.lf + k } else { k - 3 }
    }
    /// The degree of round k of the top layer on the front row.
    fn top_deg(&self, k: usize) -> u32 {
        if k >= self.lu - 3 && k < self.lu - 2 + self.lf { 3 } else { 2 }
    }
    fn bank_point<F: Fe>(&self, rt: &[F]) -> Vec<F> {
        let mut out = Vec::with_capacity(self.lf);
        for k in 0..self.lf {
            out.push(rt[self.b_pos(k)])
        }
        out
    }
    /// The point in the order instance, half, bank.
    fn bit_order<F: Fe>(&self, rt: &[F]) -> Vec<F> {
        let mut out = Vec::with_capacity(self.v);
        for k in 0..self.lu {
            out.push(rt[self.u_pos(k)])
        }
        out.push(rt[self.j_pos()]);
        for k in 0..self.lf {
            out.push(rt[self.b_pos(k)])
        }
        out
    }
}

/// n elements. The rest of the array is zero.
fn read_some<F: Fe, const N: usize>(tx: &mut impl FrontTx<F>, n: usize) -> Result<[F; N], Error> {
    let mut h = [F::ZERO; N];
    for i in 0..n {
        h[i] = tx.read()?
    }
    Ok(h)
}
/// The nonce and the challenge of a round.
pub(crate) fn round_chal<F: Fe>(tx: &mut impl FrontTx<F>, deg: u32) -> Result<F, Error> {
    tx.pow(deg)?;
    tx.chal()
}
/// Eq_n.
fn eq_round<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F, e: F, n: u32) -> Result<F, Error> {
    let h: [F; 3] = read_some(tx, n as usize)?;
    let x = round_chal(tx, n)?;
    let mut c = *claim;
    let mut xp = F::ONE;
    for i in 0..n as usize {
        c += e * h[i];
        xp = xp * x;
        c += xp * h[i]
    }
    *claim = c;
    Ok(x)
}
/// Cubic.
fn cubic<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F) -> Result<F, Error> {
    let (c0, c2, c3) = (tx.read()?, tx.read()?, tx.read()?);
    let x = round_chal(tx, 3)?;
    let x1 = x + F::ONE;
    *claim = c0 + x * (*claim + x1 * (c2 + x1 * c3));
    Ok(x)
}
/// Close.
fn close<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F, w: &[F; 5]) -> Result<F, Error> {
    let b: [F; 5] = read_some(tx, 5)?;
    let eta = round_chal(tx, 5)?;
    let mut c = *claim;
    let mut ep = F::ONE;
    for x in 0..5 {
        c += w[x] * (b[x] + b[(x + 2) % 5] + b[(x + 1) % 5] * b[(x + 2) % 5]);
        ep = ep * eta;
        c += ep * b[x];
    }
    *claim = c;
    Ok(eta)
}
/// pl_y = eq(ry, y).
pub(crate) fn e_table<F: Fe>(ry: &[F]) -> [F; 8] {
    eq_array(ry)
}
/// g_(x + 5 y) = eta^(x + 1) pl_y.
pub(crate) fn gam_table<F: Fe>(eta: F, e: &[F; 8]) -> [F; 25] {
    let mut ep = [F::ZERO; 5];
    let mut p = F::ONE;
    for x in 0..5 {
        p = p * eta;
        ep[x] = p
    }
    let mut gam = [F::ZERO; 25];
    for l in 0..25 {
        gam[l] = ep[l % 5] * e[l / 5]
    }
    gam
}
/// R(d), as the coefficients of a product of six factors modulo X^64 - 1.
fn shift_table<F: Fe>(rz: &[F; 6], rz2: &[F]) -> [F; 64] {
    let mut p = [F::ZERO; 64];
    p[0] = F::ONE;
    for k in 0..6 {
        let (a, b) = (rz[k], rz2[k]);
        let (c0, cp, cm) = (F::ONE + a + b, a * (F::ONE + b), b * (F::ONE + a));
        let s = 1usize << k;
        let mut next = [F::ZERO; 64];
        shift_run(&mut next, &p, [c0, cp, cm], s, 65 - s..64);
        shift_run(&mut next, &p, [c0, cp, cm], s, 0..s);
        p = next;
    }
    p
}
/// Adds the terms of (c0 + c1 X^s + c2 X^-s) p that come from the powers ds of p.
#[inline]
fn shift_run<F: Fe>(next: &mut [F; 64], p: &[F; 64], c: [F; 3], s: usize, ds: core::ops::Range<usize>) {
    for d in ds {
        next[d] += c[0] * p[d];
        next[(d + s) % 64] += c[1] * p[d];
        next[(d + 64 - s) % 64] += c[2] * p[d]
    }
}

/// The mask of the top layer at x = 0, x = 1 and x >= 2.
pub(crate) fn top_mask<F: Fe>(sz: &Sizes, rj: F, rb: &[F], e: &[F; 8]) -> [F; 3] {
    let factors = eq_factors(rb);
    let big_a = bank_sum(sz.class_banks(1), &factors);
    [
        F::ONE + rj * (e[2] + e[3] + e[4] + big_a * e[4]),
        F::ONE + rj * (e[2] + e[3] + e[4] + big_a * e[4]),
        F::ONE + rj * (e[1] + e[2] + e[3] + e[4] + big_a * (e[3] + e[4])),
    ]
}

fn chals<F: Fe>(tx: &mut impl FrontTx<F>, n: usize) -> Result<Vec<F>, Error> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(tx.chal()?)
    }
    Ok(out)
}
/// The nonce, zeta and r0.
fn top_point<F: Fe>(tx: &mut impl FrontTx<F>, v: usize) -> Result<(F, Vec<F>), Error> {
    tx.pow(13 + v as u32)?;
    let a = tx.chal()?;
    Ok((a, chals(tx, 9 + v)?))
}
fn top_rounds<F: Fe>(tx: &mut impl FrontTx<F>, sz: &Sizes, claim: &mut F, r0: &[F]) -> Result<Vec<F>, Error> {
    let mut r = Vec::with_capacity(9 + sz.v);
    for k in 0..9 + sz.v {
        let n = if k < 6 {
            2
        } else if k < 9 {
            3
        } else {
            sz.top_deg(k - 9)
        };
        r.push(eq_round(tx, claim, r0[k], n)?);
    }
    Ok(r)
}
fn first_six<F: Fe>(r: &[F]) -> [F; 6] {
    [r[0], r[1], r[2], r[3], r[4], r[5]]
}
/// The weights w_x.
fn top_weight<F: Fe>(sz: &Sizes, a: F, rt: &[F], e: &[F; 8]) -> [F; 5] {
    let m = top_mask(sz, rt[sz.j_pos()], &sz.bank_point(rt), e);
    let mut w = [F::ZERO; 5];
    for x in 0..5 {
        w[x] = pow_f(a, x) * m[x.min(2)]
    }
    w
}
fn push_col<F: Fe>(carried: &mut Vec<Carried<F>>, kind: u8, col: usize, cc: F) {
    carried.push(Carried { kind, src: Src::Col(col as u32), cc, origin: 5 })
}
fn push_const<F: Fe>(carried: &mut Vec<Carried<F>>, kind: u8, word: u64, cc: F, i: usize) {
    carried.push(Carried { kind, src: Src::Const(word), cc, origin: i as u8 })
}
/// The carried columns of the calls.
fn push_lanes<F: Fe>(carried: &mut Vec<Carried<F>>, w: &[F; 5], e: &[F; 8]) {
    for l in 0..25 {
        let c = w[l % 5] * e[l / 5];
        push_col(carried, 0, 24 + l, c);
        push_col(carried, 1, 24 + l, c);
        if l < 7 {
            push_col(carried, 4, 49 + l, c);
            push_col(carried, 5, 49 + l, c)
        }
        if l >= 17 {
            push_col(carried, 5, 39 + l, c)
        }
    }
}
/// The carried columns of the ANDs.
fn push_ands<F: Fe>(carried: &mut Vec<Carried<F>>, w: &[F; 5], eta: F, e: &[F; 8]) {
    let (e2, e3) = (eta * eta, eta * eta * eta);
    for y in 0..8 {
        push_col(carried, 2, y, (w[1] + w[4] + e2) * e[y]);
        push_col(carried, 2, 8 + y, (w[0] + w[2] + e3) * e[y]);
        push_col(carried, 2, 16 + y, w[0] * e[y])
    }
}
/// The round constants of layer i.
fn push_rc<F: Fe>(carried: &mut Vec<Carried<F>>, i: usize, c: F) {
    push_const(carried, 0, rc(0, i), c, i);
    push_const(carried, 1, rc(0, i), c, i);
    push_const(carried, 4, rc(1, i), c, i);
    push_const(carried, 5, rc(1, i), c, i);
}

/// What a layer hands to the layer below. Coefficients are not yet scaled.
struct Layer<F> {
    claim: F,
    eta: F,
    rz: [F; 6],
    e: [F; 8],
    rt: Vec<F>,
    carried: Vec<Carried<F>>,
    ks: [F; 6],
}

fn top_layer<F: Fe>(tx: &mut impl FrontTx<F>, sz: &Sizes) -> Result<Layer<F>, Error> {
    let (a, r0) = top_point(tx, sz.v)?;
    let mut claim = F::ZERO;
    let r = top_rounds(tx, sz, &mut claim, &r0)?;
    let rz = first_six(&r);
    let e = e_table(&r[6..9]);
    let rt: Vec<F> = r[9..].to_vec();
    let w = top_weight(sz, a, &rt, &e);
    let eta = close(tx, &mut claim, &w)?;
    let mut carried: Vec<Carried<F>> = Vec::new();
    push_lanes(&mut carried, &w, &e);
    if sz.na > 0 {
        push_ands(&mut carried, &w, eta, &e)
    }
    push_rc(&mut carried, 5, w[0] * e[0]);
    Ok(Layer { claim, eta, rz, e, rt, carried, ks: [F::ONE; 6] })
}
fn cubics<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F) -> Result<[F; 9], Error> {
    let mut r = [F::ZERO; 9];
    for k in 0..9 {
        r[k] = cubic(tx, claim)?
    }
    Ok(r)
}
fn eq_rounds<F: Fe>(tx: &mut impl FrontTx<F>, claim: &mut F, rt: &[F], v: usize) -> Result<Vec<F>, Error> {
    let mut r = Vec::with_capacity(v);
    for k in 0..v {
        r.push(eq_round(tx, claim, rt[k], 2)?)
    }
    Ok(r)
}
/// The weights w_x of a lower layer.
fn low_weight<F: Fe>(gam: &[F; 25], rr: &[F; 64], e: &[F; 8]) -> [F; 5] {
    let s = e[0] + e[1] + e[2] + e[3] + e[4];
    let (own, column) = theta_terms(gam, rr);
    let mut w = [F::ZERO; 5];
    for x in 0..5 {
        let mut t = s * column[x];
        for y in 0..5 {
            t = t + e[y] * own[x + 5 * y]
        }
        w[x] = t
    }
    w
}
fn lower_layer<F: Fe>(
    tx: &mut impl FrontTx<F>,
    sz: &Sizes,
    i: usize,
    up: Layer<F>,
) -> Result<Layer<F>, Error> {
    let (mut claim, mut carried, mut ks) = (up.claim, up.carried, up.ks);
    let gam = gam_table(up.eta, &up.e);
    let r = cubics(tx, &mut claim)?;
    let rz = first_six(&r);
    let e = e_table(&r[6..9]);
    let rt = eq_rounds(tx, &mut claim, &up.rt, sz.v)?;
    let rr = shift_table(&up.rz, &rz);
    let w = low_weight(&gam, &rr, &e);
    let eta = close(tx, &mut claim, &w)?;
    ks[i] = e[0] * rr[0];
    push_rc(&mut carried, i, w[0] * e[0]);
    Ok(Layer { claim, eta, rz, e, rt, carried, ks })
}
fn lower_layers<F: Fe>(tx: &mut impl FrontTx<F>, sz: &Sizes, mut layer: Layer<F>) -> Result<Layer<F>, Error> {
    for n in 0..5 {
        layer = lower_layer(tx, sz, 4 - n, layer)?
    }
    Ok(layer)
}
/// Multiplies each coefficient of origin i by kf_0 to kf_(i - 1).
fn scale_carried<F: Fe>(carried: &mut [Carried<F>], ks: &[F; 6]) {
    let mut scale = [F::ONE; 6];
    for i in 1..6 {
        scale[i] = scale[i - 1] * ks[i - 1]
    }
    for n in 0..carried.len() {
        carried[n].cc = carried[n].cc * scale[carried[n].origin as usize]
    }
}

/// The six layers.
pub fn layers<F: Fe>(tx: &mut impl FrontTx<F>, lay: &Layout) -> Result<Form<F>, Error> {
    let sz = Sizes::of(lay)?;
    let top = top_layer(tx, &sz)?;
    let mut last = lower_layers(tx, &sz, top)?;
    scale_carried(&mut last.carried, &last.ks);
    Ok(Form {
        gam: gam_table(last.eta, &last.e),
        rz: last.rz,
        rho: sz.bit_order(&last.rt),
        carried: last.carried,
        claim: last.claim,
    })
}
