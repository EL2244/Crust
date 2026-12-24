//! The round forms and product trees of aggregate-inner-proof.md, section 1, generic over the context: Plain,
//! Poly_d, EqR_d, EqDiff, End2 and End4, Dense (product trees with layers of arity 2 and 4) and Bottom (the
//! bottom of a tree over the bits of words). The link and the arithmetic table run their steps with these.

use crate::outer::context::Ctx;
use crate::outer::transcript::Verifier;

/// The bit claim of Bottom: the sum over i, j and l of eq(row, i) eq(word, j) eq(bit, l) bit_l(data[j][i]) is
/// value.
#[derive(Clone, Debug)]
pub struct BitClaim<V> {
    /// The row point.
    pub row: Vec<V>,
    /// The word point.
    pub word: Vec<V>,
    /// The bit point.
    pub bit: Vec<V>,
    /// The claimed value.
    pub value: V,
}
/// A claim on the extension of one level of a batch of product trees, one tree for each row index: V(row,
/// pos) = value.
#[derive(Clone, Debug)]
pub struct Level<V> {
    /// The point over the trees.
    pub row: Vec<V>,
    /// The point over the level's positions.
    pub pos: Vec<V>,
    /// The claimed value.
    pub value: V,
}
/// The table claim of Bottom: the sum over x of eq(tau, x) eq(r, x) prod_(b<4) (1 + rs_b lf(4 x + b)) is
/// value.
#[derive(Clone, Debug)]
pub struct TableClaim<V> {
    /// The four challenges rb.
    pub rs: Vec<V>,
    /// The position point that Bottom was given.
    pub tau: Vec<V>,
    /// The point (nib, word) that Bottom draws.
    pub r: Vec<V>,
    /// The value dv.
    pub value: V,
}

/// a b + d as one new wire, with one product row.
pub(crate) fn fma<C: Ctx>(c: &mut C, a: &C::V, b: &C::V, d: &C::V) -> C::V {
    let o = c.hint_e(c.val(a) * c.val(b) + c.val(d));
    let m = c.add(&o, d);
    c.assert_mul(a, b, &m, "product");
    o
}
/// 1 + a.
pub fn not<C: Ctx>(c: &C, a: &C::V) -> C::V {
    c.add(a, &c.one())
}
/// The multilinear extension of v at r. v has at most 2^|r| entries, and zeros after them.
pub fn mle<C: Ctx>(c: &mut C, mut v: Vec<C::V>, r: &[C::V]) -> C::V {
    for x in r {
        v = v
            .chunks(2)
            .map(|p| {
                let d = if p.len() == 2 { c.add(&p[0], &p[1]) } else { p[0].clone() };
                fma(c, x, &d, &p[0])
            })
            .collect();
    }
    v.pop().unwrap()
}
/// claim + a0 b0 + a1 b1 as one new wire, by one group.
fn next<C: Ctx>(c: &mut C, claim: &C::V, a: [&C::V; 2], b: [&C::V; 2]) -> C::V {
    let o = c.hint_e(c.val(claim) + c.val(a[0]) * c.val(b[0]) + c.val(a[1]) * c.val(b[1]));
    c.assert_group(&a.map(|x| x.clone()), &b.map(|x| x.clone()), &c.add(&o, claim), "eq round");
    o
}
/// EqR_2 over the point coordinate tau, or EqDiff with diff (aggregate-inner-proof.md, section 1). The prover
/// sends (c1, c2), or (d0, d1) = (c1 + c2, c2) with diff, and claim' = claim + tau (c1 + c2) + r (c1 + r c2).
/// It takes one call of the transcript, two wires, two plain rows (one of them empty, where layer_end has its
/// check) and one group.
pub fn eq_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, tau: &C::V, claim: &mut C::V, diff: bool) -> C::V {
    let m = tr.read_es(c, 2);
    let r = tr.chal(c);
    let s = c.add(&m[0], &m[1]);
    let (c1, d) = if diff { (s, m[0].clone()) } else { (m[0].clone(), s) };
    let t = fma(c, &r, &m[1], &c1);
    let z = c.zero();
    c.assert_mul(&z, &z, &z, "empty");
    *claim = next(c, claim, [tau, &r], [&d, &t]);
    r
}
/// End2, the end of a binary layer: (a, b) read, a b = claim, a challenge mu, and claim' = a + mu (a + b).
/// It makes the rows that eq_round makes, in the same places, so that rounds and ends are iterations of one
/// loop: with t = a + b and the check, the group claim' = (claim + a) + a b + mu t is the join.
fn layer_end<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V, what: &'static str) -> C::V {
    let m = tr.read_es(c, 2);
    let mu = tr.chal(c);
    let z = c.zero();
    let t = fma(c, &z, &z, &c.add(&m[0], &m[1]));
    c.assert_mul(&m[0], &m[1], claim, what);
    *claim = next(c, &c.add(claim, &m[0]), [&m[0], &mu], [&m[1], &t]);
    mu
}
/// EqR_d over the point tau, in one loop: (c1..cd) read, and claim' = claim + tau_k (c1 + ... + cd) + sum_i
/// c_i r^i.
pub(crate) fn eq_rounds_d<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    tau: &[C::V],
    claim: &mut C::V,
    d: usize,
) -> Vec<C::V> {
    c.each("eq round d", tau.len(), |c, k| {
        let m = tr.read_es(c, d);
        let r = tr.chal(c);
        let s = c.sum(&m);
        let t = m[..d - 1].iter().rev().fold(m[d - 1].clone(), |acc, x| fma(c, &r, &acc, x));
        *claim = next(c, claim, [&tau[k], &r], [&s, &t]);
        r
    })
}
/// n Plain rounds in one loop; the challenges, in the order drawn.
pub fn plain_rounds<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, n: usize, claim: &mut C::V) -> Vec<C::V> {
    c.each("round", n, |c, _| plain_round(c, tr, claim))
}
/// Plain: (c0, c2) read, c1 = claim + c2 in characteristic 2, and the claim at the challenge.
pub(crate) fn plain_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V) -> C::V {
    let (c0, c2) = (tr.read_e(c), tr.read_e(c));
    let r = tr.chal(c);
    *claim =
        crate::outer::opening::next_claim(c, claim, &crate::outer::opening::Round { c0, c2, r: r.clone() });
    r
}
/// Poly_d: (c0, c2..cd) read, c1 = claim + c2 + ... + cd, and claim = t(r) by Horner's rule.
pub(crate) fn poly_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V, d: usize) -> C::V {
    let m = tr.read_es(c, d);
    let r = tr.chal(c);
    let c1 = m[1..].iter().fold(claim.clone(), |s, x| c.add(&s, x));
    let co: Vec<C::V> = [vec![m[0].clone(), c1], m[1..].to_vec()].concat();
    *claim = co.iter().rev().skip(1).fold(co[d].clone(), |acc, x| fma(c, &acc, &r, x));
    r
}
/// EqR_4, a round of a layer of arity 4: one call, four wires, four plain rows (one of them empty) and one
/// group.
fn quad_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, tau: &C::V, claim: &mut C::V) -> C::V {
    let m = tr.read_es(c, 4);
    let r = tr.chal(c);
    let s = c.sum(&m);
    let t = m[..3].iter().rev().fold(m[3].clone(), |acc, x| fma(c, &r, &acc, x));
    let z = c.zero();
    c.assert_mul(&z, &z, &z, "empty");
    *claim = next(c, claim, [tau, &r], [&s, &t]);
    r
}
/// End4, the end of a layer of arity 4: the four children read, their product checked against the claim, two
/// challenges and the join. It makes the rows that quad_round makes.
fn quad_end<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, claim: &mut C::V) -> Vec<C::V> {
    let v = tr.read_es(c, 4);
    let m = tr.chals(c, 2);
    let (a, b, mm) = (c.mul(&v[0], &v[1]), c.mul(&v[2], &v[3]), c.mul(&m[0], &m[1]));
    c.assert_mul(&a, &b, claim, "product layer");
    let (x, y) = ([m[0].clone(), m[1].clone(), mm], [c.add(&v[0], &v[1]), c.add(&v[0], &v[2]), c.sum(&v)]);
    let o = c.hint_e((0..3).fold(c.val(&v[0]), |s, i| s + c.val(&x[i]) * c.val(&y[i])));
    c.assert_group(&x, &y, &c.add(&o, &v[0]), "join");
    *claim = o;
    m
}
/// Dense(height; row, pos) of section 1: from a claim on a level of product trees down height levels to a
/// claim on the leaves, through one binary layer at the top if height is odd and layers of arity 4 below. All
/// rounds and layer ends are one loop.
pub fn dense<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, height: usize, root: Level<C::V>) -> Level<C::V> {
    let (n, mut p) = (root.row.len(), root.pos.len());
    let (ord, pre) = crate::lattice::claims::row_order(n);
    // The steps: the log2 of the layer's arity, with Some(k) to bind coordinate k of (row, pos), or None to
    // end the layer.
    let steps: Vec<(usize, Option<usize>)> = crate::lattice::claims::schedule(height)
        .into_iter()
        .flat_map(|s| {
            p += s;
            ord[..pre]
                .iter()
                .copied()
                .chain(n..n + p - s)
                .chain(ord[pre..].iter().copied())
                .map(Some)
                .chain([None])
                .map(|k| (s, k))
                .collect::<Vec<_>>()
        })
        .collect();
    let (mut pt, mut claim) = ([root.row, root.pos].concat(), root.value);
    c.each("layer step", steps.len(), |c, i| match steps[i] {
        (s, Some(k)) => {
            let tau = pt[k].clone();
            pt[k] = if s == 1 {
                eq_round(c, tr, &tau, &mut claim, false)
            } else {
                quad_round(c, tr, &tau, &mut claim)
            }
        }
        (s, None) => {
            let mu = if s == 1 {
                vec![layer_end(c, tr, &mut claim, "product layer")]
            } else {
                quad_end(c, tr, &mut claim)
            };
            pt.splice(n..n, mu);
        }
    });
    let pos = pt.split_off(n);
    Level { row: pt, pos, value: claim }
}
/// A tree over 2^w words a row: from a claim on its roots, whose pos covers the word bits above the cut,
/// Dense down to the nibble level, then Bottom, which gives one claim on the bits and one on the leaf table.
pub(crate) fn product_tree<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    w: usize,
    root: Level<C::V>,
) -> (BitClaim<C::V>, TableClaim<C::V>) {
    let top = w + 4 - root.pos.len();
    let l = dense(c, tr, top, root);
    bot(c, tr, w, l)
}
/// Bottom(w; row, pos) of section 1: from a claim on the nibble level (pos holds the nibble's four
/// coordinates, then the word's w) to the bit claim and the table claim.
pub fn bot<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    w: usize,
    l: Level<C::V>,
) -> (BitClaim<C::V>, TableClaim<C::V>) {
    let (n, mut claim) = (l.row.len(), not(c, &l.value));
    let r = plain_rounds(c, tr, w + 8, &mut claim);
    let (rs, rv) = (&r[..4], &r[4..w + 5]);
    let nib = [&r[w + 5..], &rv[..1]].concat();
    let (dv, mv) = (tr.read_e(c), tr.read_e(c));
    c.assert_mul(&mv, &dv, &claim, "bot: table sumcheck");
    let (word, m) = (&rv[1..], n - 3 + w - 2);
    let pt = [&l.row[3..], &word[2..], &nib, &word[..2], &l.row[..3]].concat();
    let nrs: Vec<_> = rs.iter().map(|x| not(c, x)).collect();
    let e0 = c.prod(&nrs);
    // Layers A and B: k rounds, the end of A, then k rounds, all in one loop.
    let (mut claim, k, mut p, mut mu) = (c.add(&mv, &e0), pt.len(), pt, c.zero());
    c.each("bot step", 2 * k + 1, |c, i| {
        if i == k {
            mu = layer_end(c, tr, &mut claim, "bot: layer A")
        } else {
            let j = i % (k + 1);
            let tau = p[j].clone();
            p[j] = eq_round(c, tr, &tau, &mut claim, true)
        }
    });
    let x = tr.read_es(c, 4);
    let f: Vec<_> = (0..4).map(|b| fma(c, &rs[b], &x[b], &nrs[b])).collect();
    let (a, b) = (c.mul(&f[0], &f[1]), c.mul(&f[2], &f[3]));
    let (s, t) = (c.add(&a, &b), c.add(&claim, &a));
    c.assert_mul(&mu, &s, &t, "bot: layer B");
    let nu = tr.chals(c, 2);
    let value = mle(c, x, &nu);
    let g = n - 3;
    (
        BitClaim {
            row: [&p[m + 6..], &p[..g]].concat(),
            word: [&p[m + 4..m + 6], &p[g..m]].concat(),
            bit: [&nu, &p[m..m + 4]].concat(),
            value,
        },
        TableClaim { rs: rs.to_vec(), tau: l.pos, r: [&nib, word].concat(), value: dv },
    )
}
