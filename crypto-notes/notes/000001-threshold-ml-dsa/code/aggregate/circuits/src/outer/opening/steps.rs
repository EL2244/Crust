//! The steps from which openings are verified: rounds, tables of `eq`, paths and the binding of indices.
use super::super::context::Ctx;
use super::super::hash::In;
use super::super::hash::hash_in;
use super::super::hash::hash_in_with;
use super::super::transcript::Verifier;
use super::*;
use crate::outer::field::*;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;

/// One plain round.
pub struct Round<V> {
    /// The constant coefficient.
    pub c0: V,
    /// The coefficient of degree 2.
    pub c2: V,
    /// The challenge.
    pub r: V,
}
/// Reads a round.
pub fn read_round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>) -> Round<C::V> {
    let (c0, c2) = (tr.read_e(c), tr.read_e(c));
    let r = tr.chal(c);
    Round { c0, c2, r }
}
/// The claim after a round.
pub fn next_claim<C: Ctx>(c: &mut C, t: &C::V, m: &Round<C::V>) -> C::V {
    let x = c.mul(&m.r, &m.c2);
    let x = c.add(&c.add(&x, &m.c2), t);
    let o = c.hint_e(c.val(&m.c0) + c.val(&m.r) * c.val(&x));
    let rhs = c.add(&o, &m.c0);
    c.assert_mul(&m.r, &x, &rhs, "round");
    o
}
/// Reads a round, keeps its challenge and returns the next claim.
pub fn round<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, t: &C::V, rs: &mut Vec<C::V>) -> C::V {
    let m = read_round(c, tr);
    rs.push(m.r.clone());
    next_claim(c, t, &m)
}
/// `s eq(r, i)` for every `i`; `None` stands for 1.
pub fn eq_tab_scaled<C: Ctx>(c: &mut C, s: Option<&C::V>, r: &[C::V]) -> Vec<C::V> {
    let mut t = vec![s.cloned().unwrap_or_else(|| c.one())];
    for (k, x) in r.iter().enumerate() {
        for i in 0..t.len() {
            let hi = if k == 0 && s.is_none() { x.clone() } else { c.mul(&t[i], x) };
            t[i] = c.add(&t[i], &hi);
            t.push(hi);
        }
    }
    t
}
/// `eq(r, i)` for every `i`.
pub fn eq_tab<C: Ctx>(c: &mut C, r: &[C::V]) -> Vec<C::V> {
    eq_tab_scaled(c, None, r)
}
/// The first `len` entries, each a single element from three coordinates on.
pub fn eq_wires<C: Ctx>(c: &mut C, r: &[C::V], len: usize) -> Vec<C::V> {
    assert!(len <= 1 << r.len());
    if r.len() <= 2 {
        let mut t = eq_tab(c, r);
        t.truncate(len);
        return t;
    }
    let h = r.len() / 2;
    let (a, b) = (eq_tab(c, &r[..h]), eq_tab(c, &r[h..]));
    c.each("eq", len, |c, i| c.mul(&a[i & ((1 << h) - 1)], &b[i >> h]))
}
/// The extension of the table `g` at `r`.
pub fn fold_list<C: Ctx>(c: &mut C, g: &[C::V], r: &[C::V]) -> C::V {
    assert_eq!(g.len(), 1 << r.len());
    let lo = eq_wires(c, &r[..r.len().min(4)], g.len().min(16));
    fold_list_with(c, g, r, &lo)
}
/// The same, given the table of the low four coordinates.
pub fn fold_list_with<C: Ctx>(c: &mut C, g: &[C::V], r: &[C::V], lo: &[C::V]) -> C::V {
    let b = r.len().min(4);
    assert!(g.len() == 1 << r.len() && lo.len() == 1 << b);
    let mut v = c.each("block", g.len() >> b, |c, i| c.dot(&g[i << b..(i + 1) << b], lo));
    let mut top = r.len();
    while v.len() > 1 {
        if v.len() >= 4 {
            let (m, h) =
                ([r[top - 2].clone(), r[top - 1].clone(), c.mul(&r[top - 2], &r[top - 1])], v.len() / 4);
            v = c.each("fold", h, |c, i| {
                let x = [&v[i], &v[i + h], &v[i + 2 * h], &v[i + 3 * h]];
                let (d1, d2) = (c.add(x[0], x[1]), c.add(x[0], x[2]));
                let d = [d1.clone(), d2, c.add(&d1, &c.add(x[2], x[3]))];
                let o = c.hint_e((0..3).fold(c.val(x[0]), |s, k| s + c.val(&m[k]) * c.val(&d[k])));
                let rhs = c.add(&o, x[0]);
                c.assert_group(&m, &d, &rhs, "fold");
                o
            });
            top -= 2;
        } else {
            let d = c.add(&v[0], &v[1]);
            let o = c.hint_e(c.val(&v[0]) + c.val(&r[top - 1]) * c.val(&d));
            let rhs = c.add(&o, &v[0]);
            c.assert_mul(&r[top - 1], &d, &rhs, "fold");
            v = vec![o];
            top -= 1;
        }
    }
    v.pop().unwrap()
}
/// Entry `i` is 1 where the bits spell `i`.
pub fn onehot<C: Ctx>(c: &mut C, bits: &[C::V]) -> Vec<C::V> {
    match bits.len() {
        0 => vec![c.one()],
        1 => vec![c.add(&bits[0], &c.one()), bits[0].clone()],
        2 => {
            let p = c.mul_kk(&bits[0], &bits[1]);
            vec![
                c.sum(&[c.one(), bits[0].clone(), bits[1].clone(), p.clone()]),
                c.add(&bits[0], &p),
                c.add(&bits[1], &p),
                p,
            ]
        }
        n => {
            let h = n / 2;
            let (lo, hi) = (onehot(c, &bits[..h]), onehot(c, &bits[h..]));
            c.each("selector", 1 << n, |c, i| c.mul_kk(&lo[i & ((1 << h) - 1)], &hi[i >> h]))
        }
    }
}
/// Requires `cur` to be entry `pos` of the group. It returns the new bits of `pos` and their selectors.
pub(super) fn select_new<C: Ctx>(
    c: &mut C,
    e: usize,
    pos: usize,
    ent: &[[C::V; HW]],
    cur: &[C::V; HW],
    what: &'static str,
) -> (Vec<C::V>, Vec<C::V>) {
    assert_eq!(ent.len(), 1 << e);
    let bits: Vec<C::V> = (0..e).map(|b| c.hint_k((pos >> b & 1) as u64)).collect();
    if e != 2 {
        c.assert_bits(&bits);
        let sel = selectors(c, &bits);
        selected(c, e, &sel, ent, cur, what);
        return (bits, sel);
    }
    // (b0 + b1 Y)(b0 + b1 Y^2) = b0^2 + b0 b1 (Y + Y^2) + b1^2 Y^3: one row makes both bits and fixes their
    // product.
    let b01 = c.hint_k((pos & pos >> 1 & 1) as u64);
    let (y, y2) = (E::basis(1), E::basis(2));
    let (l, r) = (c.add(&bits[0], &c.scale(&bits[1], y)), c.add(&bits[0], &c.scale(&bits[1], y2)));
    let o = c.add(&c.add(&bits[0], &c.scale(&b01, y + y2)), &c.scale(&bits[1], y * y2));
    c.assert_mul(&l, &r, &o, "bit");
    let sel = vec![bits[0].clone(), bits[1].clone(), b01];
    selected(c, 2, &sel, ent, cur, what);
    (bits, sel)
}
/// The monomials of up to three bits, or the one-hot table of more.
pub(super) fn selectors<C: Ctx>(c: &mut C, bits: &[C::V]) -> Vec<C::V> {
    if bits.len() > 3 {
        return onehot(c, bits);
    }
    let mut m = vec![c.one()];
    for (k, b) in bits.iter().enumerate() {
        for s in 0..1usize << k {
            let x = if s == 0 { b.clone() } else { c.mul_kk(&m[s], b) };
            m.push(x)
        }
    }
    m.split_off(1)
}
/// The rows of a selection, given its selectors.
pub(super) fn selected<C: Ctx>(
    c: &mut C,
    e: usize,
    sel: &[C::V],
    ent: &[[C::V; HW]],
    cur: &[C::V; HW],
    what: &'static str,
) {
    if e == 0 {
        for i in 0..HW {
            c.assert_eq_k(&cur[i], &ent[0][i], what)
        }
        return;
    }
    for o in (0..HW).step_by(ED) {
        let end = HW.min(o + ED);
        let mut v: Vec<C::V> = ent.iter().map(|d| c.join(&d[o..end])).collect();
        let x = c.join(&cur[o..end]);
        if e > 3 {
            c.assert_dot(sel, &v, &x, what);
            continue;
        }
        for k in 0..e {
            for s in 0..1usize << e {
                if s >> k & 1 == 1 {
                    v[s] = c.add(&v[s], &v[s ^ 1 << k])
                }
            }
        }
        let rhs = c.add(&x, &v[0]);
        if e == 1 {
            c.assert_mul_ke(&sel[0], &v[1], &rhs, what)
        } else {
            c.assert_group(sel, &v[1..], &rhs, what)
        }
    }
}
/// Hashes a row of free words.
pub fn hash_row<C: Ctx>(c: &mut C, tag: &C::V, dom: u64, row: &[u64]) -> (Vec<C::V>, [C::V; HW]) {
    let m: Vec<In<C::V>> = row.iter().map(|&w| In::Free(w)).collect();
    hash_in(c, &m, dom, tag)
}
#[allow(clippy::too_many_arguments)]
#[expect(clippy::type_complexity, reason = "the doc comment names the three parts of the returned tuple")]
pub(super) fn climb_sel<C: Ctx>(
    c: &mut C,
    tag: &C::V,
    dom: u64,
    cur: &[C::V; HW],
    e: usize,
    pos: usize,
    sib: &[u64],
    given: Option<&[C::V]>,
) -> ([C::V; HW], Vec<C::V>, Vec<C::V>) {
    assert!(sib.len() == ((1 << e) - 1) * HW && pos >> e == 0);
    let mut kids: Vec<Digest> = sib.chunks(HW).map(|d| crate::outer::arr::from_fn(|i| d[i])).collect();
    kids.insert(pos, crate::outer::arr::from_fn(|i| c.valk(&cur[i])));
    let (words, out) = hash_row(c, tag, dom, &kids.concat());
    let ent: Vec<[C::V; HW]> = words.chunks(HW).map(|d| core::array::from_fn(|i| d[i].clone())).collect();
    if let Some(sel) = given {
        selected(c, e, sel, &ent, cur, "merkle node");
        return (out, Vec::new(), sel.to_vec());
    }
    let (bits, sel) = select_new(c, e, pos, &ent, cur, "merkle node");
    (out, bits, sel)
}
/// Hashes the row at the head of `path` and climbs to the cap's height. It returns the row's words, the bits
/// of the index that the steps used, and the digest reached.
#[allow(clippy::too_many_arguments)]
#[expect(clippy::type_complexity, reason = "the doc comment names the three parts of the returned tuple")]
pub fn climb_path<C: Ctx>(
    c: &mut C,
    tag: &C::V,
    doms: [u64; 2],
    wd: usize,
    steps: &[usize],
    x: usize,
    path: &[u64],
    at_call: impl FnMut(&mut C, usize, &[C::V]),
) -> (Vec<C::V>, Vec<C::V>, [C::V; HW]) {
    let (row, bits, _, cur) = climb_path_sel(c, tag, doms, wd, steps, x, path, None, at_call);
    (row, bits, cur)
}
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn climb_path_sel<C: Ctx>(
    c: &mut C,
    tag: &C::V,
    doms: [u64; 2],
    wd: usize,
    steps: &[usize],
    x: usize,
    path: &[u64],
    given: Option<&[Vec<C::V>]>,
    at_call: impl FnMut(&mut C, usize, &[C::V]),
) -> (Vec<C::V>, Vec<C::V>, Vec<Vec<C::V>>, [C::V; HW]) {
    let m: Vec<In<C::V>> = path[..wd].iter().map(|&w| In::Free(w)).collect();
    let (row, mut cur) = c.scope("leaf", |c| hash_in_with(c, &m, doms[0], tag, at_call));
    let (mut h, mut o) = (0, wd);
    let (bits, sels): (Vec<Vec<C::V>>, Vec<Vec<C::V>>) = c
        .each("step", steps.len(), |c, i| {
            let (e, n) = (steps[i], ((1 << steps[i]) - 1) * HW);
            let (next, b, s) = climb_sel(
                c,
                tag,
                doms[1],
                &cur,
                e,
                x >> h & ((1 << e) - 1),
                &path[o..o + n],
                given.map(|g| &g[i][..]),
            );
            (cur, h, o) = (next, h + e, o + n);
            (b, s)
        })
        .into_iter()
        .unzip();
    (row, bits.concat(), sels, cur)
}
/// Requires `cur` to be entry `pos` of a group of the cap, and returns the bits of `pos`.
pub fn select_cap<C: Ctx>(c: &mut C, group: &[[C::V; HW]], pos: usize, cur: &[C::V; HW]) -> Vec<C::V> {
    let s = group.len().trailing_zeros() as usize;
    select_new(c, s, pos, group, cur, "merkle cap").0
}
/// Words that hold the bits, 21 to a word.
pub fn index_fields<C: Ctx>(c: &mut C, bits: &[C::V]) -> Vec<C::V> {
    let pw: Vec<u64> = (0..FIELD).map(|i| 1 << i).collect();
    bits.chunks(FIELD)
        .map(|b| {
            let s = c.comb_k(b, &pw);
            let f = c.hint_k(c.valk(&s));
            c.assert_eq_k(&f, &s, "index field");
            f
        })
        .collect()
}
/// Ties the bits of each query's index to the drawn words: the low `widths[q]` bits to their field, and the
/// bits above to `fixed[q]`.
pub fn bind_index<C: Ctx>(
    c: &mut C,
    words: &[C::V],
    fields: &[Vec<C::V>],
    widths: &[usize],
    fixed: &[usize],
) {
    let (w, t) = (words.len(), fields.len());
    assert!(t == widths.len() && t == fixed.len() && w == index_width(t));
    assert!((0..t).all(|q| widths[q] <= FIELD
        && fixed[q] & ((1 << widths[q]) - 1) == 0
        && fixed[q] >> (FIELD * fields[q].len()) == 0));
    let most = fields.iter().map(|f| f.len()).max().unwrap();
    let known = |a: usize, k: usize| {
        (a..t)
            .step_by(w)
            .fold(0u64, |m, q| m | (fixed[q] as u64 >> (FIELD * k) & ((1 << FIELD) - 1)) << (FIELD * (q / w)))
    };
    let cut = c.each("index mask", w, |c, a| {
        let m = (a..t).step_by(w).fold(0u64, |m, q| m | ((1 << widths[q]) - 1) << (FIELD * (q / w)));
        c.and(&words[a], &c.ck(m))
    });
    c.each("index word", w, |c, a| {
        for k in 0..most {
            let from = if k == 0 { c.add(&cut[a], &c.ck(known(a, 0))) } else { c.ck(known(a, k)) };
            let s = (a..t)
                .step_by(w)
                .filter(|&q| k < fields[q].len())
                .fold(from, |s, q| c.add(&s, &c.scale(&fields[q][k], E::from_k(1 << (FIELD * (q / w))))));
            c.assert_zero_k(&s, "index word")
        }
    });
}
