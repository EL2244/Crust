//! Layers of arity 4 (Dense, aggregate-inner-proof.md, section 1). A claim on level h + 2 goes to level h by
//! one sumcheck of eq(row, i) eq(pos, x) A B C D over the four children of each node, in rounds of degree 4
//! (EqR_4) that bind the row coordinates above the lanes, then the position coordinates, then the lanes. The
//! layer ends (End4) with the four children, child j = s0 + 2 s1 with s0 the low bit, and two challenges.
//!
//! A round sends c1 to c4 of t = c0 + c1 X + ... + c4 X^4, where c0 = claim + tau (c1 + ... + c4). The prover
//! computes t at 0, 1, infinity, w and w + 1, w being the element x of E.

use super::*;
use crate::boolean::field::batch_inv;
use crate::boolean::transcript::Challenger;
use crate::lattice::products::By;
use crate::lattice::products::Pending;
use crate::lattice::products::start;
use crate::lattice::products::start_by;

/// End4's claim: the children's values v folded by the challenges m, at the position m || pos.
fn join4(row: Vec<E>, pos: Vec<E>, v: &[E], m: &[E]) -> LevelClaim {
    let f = |a: E, b: E, r: E| a + r * (a + b);
    LevelClaim { row, pos: [m, &pos[..]].concat(), value: f(f(v[0], v[1], m[0]), f(v[2], v[3], m[0]), m[1]) }
}

/// a times w, the element x of E.
#[inline(always)]
fn mulx(a: E8) -> E8 {
    E8(crate::boolean::arr::map(a.0, mulx8))
}
/// The product of two lines at 0, 1, infinity, w and w + 1. A row round takes its value at 1 from the claim,
/// so for a false claim the coefficients that it sends depend on w.
#[inline(always)]
fn five(a: [E8; 2], b: [E8; 2]) -> [E8; 5] {
    let mut p = [E8::zero(); 3];
    let w = start(a[0], b[0], (), &mut p[0]);
    let w = start(a[1], b[1], w, &mut p[0]);
    start(a[0].add(a[1]), b[0].add(b[1]), w, &mut p[1]).end(&mut p[2]);
    points(p)
}
/// The five values of a quadratic from those at 0, 1 and infinity.
#[inline(always)]
fn points([p0, p1, pi]: [E8; 3]) -> [E8; 5] {
    let s = p0.add(p1);
    let pw = p0.add(mulx(add3(s, pi, mulx(pi))));
    [p0, p1, pi, pw, pw.add(s)]
}
/// The products at 0, 1, infinity, w and w + 1 of the lines through the pairs at l and at u, the lower and
/// upper row vectors of a place. With fold = (r, d), each value x is first replaced by x + r (x + y) for the
/// value y that lies d further on. With e the first line is multiplied by e.0, and stored so if e.1. The
/// values next further on are asked for between the products: asked for at once, they would hold up the work
/// until the processor has a buffer for each.
///
/// # Safety
/// Two values at l and two at u, and with fold those d further on, are initialised, and no other thread
/// touches them.
#[inline(always)]
unsafe fn pair(
    l: *mut E8,
    u: *mut E8,
    fold: Option<(&By, usize)>,
    e: Option<(&By, bool)>,
    next: usize,
) -> [E8; 5] {
    // SAFETY: as the caller promises.
    unsafe {
        let (mut a, mut p, m, v) = ([E8::zero(); 2], [E8::zero(); 3], l.add(1), u.add(1));
        macro_rules! three {
            ($a0:expr, $a1:expr, $w:expr, $out:expr) => {{
                fetch(l.wrapping_add(next));
                let w = start($a0, *m, $w, $out);
                fetch(m.wrapping_add(next));
                let w = start($a1, *v, w, &mut p[0]);
                fetch(u.wrapping_add(next));
                let w = start($a0.add($a1), (*m).add(*v), w, &mut p[1]);
                fetch(v.wrapping_add(next));
                w.end(&mut p[2])
            }};
        }
        macro_rules! scaled {
            ($w:expr, $out:expr) => {
                match e {
                    None => three!(*l, *u, $w, $out),
                    Some((e, keep)) => {
                        let w = start_by(*l, e, $w, $out);
                        let w = start_by(*u, e, w, &mut a[0]);
                        three!(a[0], a[1], w, &mut a[1]);
                        if keep {
                            (*l, *u) = (a[0], a[1])
                        }
                    }
                }
            };
        }
        match fold {
            None => scaled!((), &mut p[0]),
            Some((r, d)) => {
                fetch(l.wrapping_add(d + next));
                let w = start_by((*l).add(*l.add(d)), r, (), &mut p[0]);
                fetch(m.wrapping_add(d + next));
                let w = start_by((*m).add(*m.add(d)), r, w, &mut *l);
                fetch(u.wrapping_add(d + next));
                let w = start_by((*u).add(*u.add(d)), r, w, &mut *m);
                fetch(v.wrapping_add(d + next));
                let w = start_by((*v).add(*v.add(d)), r, w, &mut *u);
                scaled!(w, &mut *v)
            }
        }
        points(p)
    }
}
/// The quadratics of some places, and the sum of those whose partner pair is the constant one.
struct Batch<const N: usize> {
    /// The two pairs' values at the five points of each place with both pairs.
    pq: [[[E8; 5]; 2]; N],
    /// The places in pq.
    len: usize,
    /// The summed values of the places whose other pair is one.
    plain: [E8; 5],
}
impl<const N: usize> Batch<N> {
    fn new() -> Self {
        Batch { pq: [[[E8::zero(); 5]; 2]; N], len: 0, plain: [E8::zero(); 5] }
    }
    /// Adds the values of a place whose other pair is one. The constant one is zero at infinity, so that
    /// point takes nothing.
    #[inline(always)]
    fn alone(&mut self, p: [E8; 5]) {
        for y in [0, 1, 3, 4] {
            self.plain[y] = self.plain[y].add(p[y])
        }
    }
    /// Takes the product of four lines, or of the first two if not both.
    #[inline(always)]
    fn take(&mut self, l: &[E8; 4], u: &[E8; 4], both: bool) {
        if !both {
            return self.alone(five([l[0], u[0]], [l[1], u[1]]));
        }
        let (mut p, mut q) = ([E8::zero(); 3], [E8::zero(); 3]);
        let w = start(l[0], l[1], (), &mut p[0]);
        let w = start(u[0], u[1], w, &mut p[0]);
        let w = start(l[0].add(u[0]), l[1].add(u[1]), w, &mut p[1]);
        let w = start(l[2], l[3], w, &mut p[2]);
        self.pq[self.len][0] = points(p);
        let w = start(u[2], u[3], w, &mut q[0]);
        start(l[2].add(u[2]), l[3].add(u[3]), w, &mut q[1]).end(&mut q[2]);
        self.pq[self.len][1] = points(q);
        self.len += 1
    }
    /// Adds the products of the pairs at point y to s.
    #[inline(always)]
    fn products(&self, y: usize, s: &mut Acc) {
        let (two, one) = self.pq[..self.len].as_chunks::<2>();
        for [a, b] in two {
            s.add2(a[0][y], a[1][y], b[0][y], b[1][y])
        }
        for a in one {
            s.add(a[0][y], a[1][y])
        }
    }
    /// Adds the products to s and makes room. The sum of the others stays. The value at 1 is taken only if
    /// direct, where tau is zero.
    #[inline(always)]
    fn spill(&mut self, s: &mut [Acc; 5], direct: bool) {
        for y in (0..5).filter(|y| *y != 1 || direct) {
            let mut t = s[y];
            self.products(y, &mut t);
            s[y] = t
        }
        self.len = 0
    }
    /// Adds w times the sum of all to tot and empties the batch.
    #[inline(always)]
    fn weigh(&mut self, tot: &mut [Acc; 5], w: E8, direct: bool) {
        for y in (0..5).filter(|y| *y != 1 || direct) {
            let mut s = Acc::new();
            self.products(y, &mut s);
            tot[y].add(s.reduce_add(self.plain[y]), w)
        }
        (self.len, self.plain) = (0, [E8::zero(); 5])
    }
}
/// Adds the product of four lines; with two, C = D = 1.
#[inline(always)]
fn add4(s: &mut [Acc; 5], lo: &[E8; 4], hi: &[E8; 4], two: bool) {
    let p = five([lo[0], hi[0]], [lo[1], hi[1]]);
    if two {
        for i in [0, 1, 3, 4] {
            s[i].add(p[i], one8())
        }
    } else {
        let q = five([lo[2], hi[2]], [lo[3], hi[3]]);
        for i in 0..5 {
            s[i].add(p[i], q[i])
        }
    }
}
/// Sends c1 to c4 from the values at 0, 1, infinity, w and w + 1, and draws the challenge.
fn send(tr: &mut Prover, t: [E; 5]) -> E {
    send_at(tr, t).0
}
/// send, which also returns t at the challenge.
fn send_at(tr: &mut Prover, t: [E; 5]) -> (E, E) {
    static K: std::sync::OnceLock<[E; 4]> = std::sync::OnceLock::new();
    let [w, iw, iw1, iww] = *K.get_or_init(|| {
        let mut w = E::ZERO;
        w.0[0] = 2;
        [w, w.inv(), (w + E::ONE).inv(), (w + w * w).inv()]
    });
    let (c4, w4) = (t[2], w.sqr().sqr());
    let (uw, uw1) = ((t[3] + t[0] + c4 * w4) * iw, (t[4] + t[0] + c4 * (w4 + E::ONE)) * iw1);
    let d = uw + uw1;
    let c1 = t[0] + t[1] + c4 + d;
    let c3 = (uw + c1 + d * w) * iww;
    tr.write_all(&[c1, d + c3, c3, c4]);
    let r = tr.challenge();
    (r, t[0] + r * (c1 + r * (d + c3 + r * (c3 + r * c4))))
}
/// a + r (a + b).
#[inline(always)]
fn lerp(a: E8, b: E8, r: E8) -> E8 {
    let mut s = Acc::new();
    s.add(a.add(b), r);
    s.reduce_add(a)
}
/// Asks for the vector at p. The values that a pass reads next lie on another page, and the processor's own
/// prefetch stops at the end of a page.
#[inline(always)]
fn fetch(p: *const E8) {
    for l in 0..ED {
        _mm_prefetch::<_MM_HINT_T0>((p as *const i8).wrapping_add(64 * l))
    }
}
/// The inverses of the entries, with one in place of zero.
fn inverses(v: &[E]) -> Vec<E> {
    let mut t: Vec<E> = v.iter().map(|x| if x.is_zero() { E::ONE } else { *x }).collect();
    batch_inv(&mut t);
    t
}
/// The rounds of the nibble level that read tables.
const TABLE_ROUNDS: usize = 4;
/// A place of level h + 2 and where its children's pairs lie.
#[derive(Copy, Clone)]
struct Par {
    /// The pairs of the lower and upper children, the present one first.
    p: [SyncPtr<E8>; 2],
    /// Whether the other pair is the constant one.
    two: bool,
    /// Whether the present pair is the upper one.
    swap: bool,
    /// The place.
    at: usize,
    /// The factor of the place's weight that the first fold multiplies in.
    rest: E,
}

impl ProductTrees<'_> {
    /// A layer of arity 4: from a claim on level h + 2 to one on level h, which is stored and is folded in
    /// place, or is the nibble level. There the first rounds look the folded values up in scaled tables, and
    /// the last of them writes them out.
    pub(super) fn quad(&self, tr: &mut Prover, h: usize, c: &LevelClaim) -> LevelClaim {
        let (n, np, ix) = (self.log_rows, c.pos.len(), &self.ix);
        let nib = h < self.base;
        assert!((!nib || h == 0) && c.row.len() == n && h + 2 + np == ix.ids.len() - 1);
        let (ids, st) = (&ix.ids[h + 2], if nib { 16 } else { 2 * Self::cx(h) });
        let xc = ids.len();
        // Scaled tables that serve one word alone cost more than a fold of stored values once one row vector
        // is left.
        let alone = if self.by.is_some() { TABLE_ROUNDS } else { n.saturating_sub(4).max(1) };
        let jt = if nib { (n - 3).min(TABLE_ROUNDS).min(alone) } else { 0 };
        let kept = self.nvec() >> jt.saturating_sub(1);
        let work = Scratch::new(if nib { 4 * xc * kept } else { 1 });
        let lc = np / 2;
        let (lo, hi) = (eq_table(&c.pos[..lc]), eq_table(&c.pos[lc..]));
        let weight =
            |lo: &[E], hi: &[E], x: usize| lo[ids[x] as usize & ((1 << lc) - 1)] * hi[ids[x] as usize >> lc];
        let ex = pool::map(xc, xc >= 2048, |x| weight(&lo, &hi, x));
        // If scaled, stored values hold the weight after round max(jt, 1). Otherwise every round applies it.
        let scaled = n > 3 && ex.iter().all(|e| !e.is_zero());
        let jobs = if nib { self.nib_jobs(&c.pos, &ex, scaled) } else { vec![] };
        // The pair of a present child comes first and carries the weight of the place. A place whose nibbles
        // are all the constant one counts as absent, and so does such a pair.
        let par: Vec<Par> = if nib {
            let mut es = vec![E::ONE; xc / 4];
            jobs.iter().flat_map(|x| &x.words).for_each(|&(j, e)| es[j] = e);
            (0..xc)
                .filter(|x| self.pairs(*x) != [false; 2])
                .map(|x| {
                    // SAFETY: work holds 16 vectors for each kept row vector of each group of four places.
                    let a = unsafe { work.ptr().add((x >> 2) * kept * 16 + 4 * (x & 3)) };
                    let (swap, two) = (!self.pairs(x)[0], self.pairs(x) != [true; 2]);
                    Par {
                        p: [swap, swap || !two].map(|up| SyncPtr(a.wrapping_add(2 * up as usize))),
                        two,
                        swap,
                        at: x,
                        rest: if swap { ex[x] } else { es[x >> 2] },
                    }
                })
                .collect()
        } else {
            ix.kids[h + 2]
                .iter()
                .enumerate()
                .map(|(x, k)| {
                    let (swap, two) = (k[0] == ABSENT, k.contains(&ABSENT));
                    let a = SyncPtr(self.addr(h, 2 * k[swap as usize] as usize, 0));
                    Par {
                        p: [a, if two { a } else { SyncPtr(self.addr(h, 2 * k[1] as usize, 0)) }],
                        two,
                        swap,
                        at: x,
                        rest: ex[x],
                    }
                })
                .collect()
        };
        let (mut row, mut pos, big, mut last) = (c.row.clone(), c.pos.clone(), n - 3, None::<E>);
        const G: usize = 8;
        let ng = par.len().div_ceil(G).max(1);
        // SAFETY: the pairs of a place lie in the stored level, or in work, for every kept row vector v.
        let get = |p: &Par, v: usize| unsafe {
            let (a, b) = (p.p[0].get().add(v * st), p.p[1].get().add(v * st));
            [*a, *a.add(1), *b, *b.add(1)]
        };
        // The claim without the absent places, whose product is one. The weights sum to one, so theirs is one
        // plus those of the present places.
        let mut claim = c.value + E::ONE + par.iter().map(|p| ex[p.at]).sum::<E>();
        let irow = inverses(&c.row);
        for j in 0..big {
            let half = self.nvec() >> (j + 1);
            let w = eq8(&c.row[..n - 1 - j]);
            let (nb, bl) = split(ng, G, half);
            let direct = c.row[n - 1 - j].is_zero();
            let parts = if j < jt {
                let rs: Vec<E> = (0..j).map(|i| row[n - j + i]).collect();
                let o = (j + 1 == jt).then_some(SyncPtr(work.ptr()));
                let shared = scaled && self.by.is_some() && o.is_none();
                match j {
                    0 if shared => self.byte_pass::<1>(&rs, &jobs, &w, direct),
                    1 if shared => self.byte_pass::<2>(&rs, &jobs, &w, direct),
                    2 if shared => self.table_pass::<4>(&rs, &jobs, &c.row[..n - 1 - j], direct),
                    0 => self.nib_pass::<1>(&rs, &jobs, &ex, &w, scaled, direct, o),
                    1 => self.nib_pass::<2>(&rs, &jobs, &ex, &w, scaled, direct, o),
                    2 => self.nib_pass::<4>(&rs, &jobs, &ex, &w, scaled, direct, o),
                    _ => self.nib_pass::<8>(&rs, &jobs, &ex, &w, scaled, direct, o),
                }
            } else {
                let (by, keep) = (last.map(By::new), scaled && j == jt.max(1));
                pool::map(ng * nb, xc * half >= 64, |k| {
                    let par = &par[k / nb * G..par.len().min(k / nb * G + G)];
                    let (mut tot, mut batch) = ([Acc::new(); 5], Batch::<G>::new());
                    let factor = |p: &Par| By::new(if keep { p.rest } else { ex[p.at] });
                    let es: Vec<By> = par.iter().filter(|_| keep || j == 0 || !scaled).map(factor).collect();
                    let fold = by.as_ref().map(|r| (r, 2 * half * st));
                    for v in k % nb * bl..(k % nb + 1) * bl {
                        for (i, p) in par.iter().enumerate() {
                            for s in 0..if p.two { 1 } else { 2 } {
                                // SAFETY: the row vectors v and v + half of a place, and those 2 half further
                                // on before a fold, are stored, and they belong to this task alone.
                                let five = unsafe {
                                    let q = p.p[s].get();
                                    let (l, u) = (q.add(v * st), q.add((v + half) * st));
                                    let after = par
                                        .get(i + 1)
                                        .map_or(par[0].p[s].get().wrapping_add(st), |p| p.p[s].get());
                                    let next = after.addr().wrapping_sub(q.addr()) / size_of::<E8>();
                                    pair(l, u, fold, es.get(i).filter(|_| s == 0).map(|e| (e, keep)), next)
                                };
                                if p.two {
                                    batch.alone(five)
                                } else {
                                    batch.pq[batch.len][s] = five;
                                    batch.len += s
                                }
                            }
                        }
                        batch.weigh(&mut tot, w[v], direct)
                    }
                    crate::boolean::arr::map(tot, |t| t.reduce().hsum())
                })
            };
            let mut t: [E; 5] = crate::boolean::arr::from_fn(|i| parts.iter().map(|p| p[i]).sum());
            // The value at 1 follows from the claim unless tau is zero.
            if !direct {
                t[1] = t[0] + (claim + t[0]) * irow[n - 1 - j]
            }
            let (r, next) = send_at(tr, t);
            (row[n - 1 - j], claim, last) = (r, next, Some(r));
        }
        // With one row vector, each child is a lookup in its nibble table.
        if nib && big == 0 {
            for k in 0..4 * xc {
                // SAFETY: k >> 4 is a kept word, and work holds 4 xc vectors.
                unsafe {
                    *work.ptr().add(k) = (*self.tab(k))
                        .get(_mm512_srlv_epi64(load(self.cols[k >> 4].as_ptr()), splat(4 * (k & 15) as u64)))
                }
            }
        }
        // Where a round has stored the weight, or the tables held all of it, the weight is divided out again.
        let undo = |p: &Par| scaled && (big > jt.max(1) || nib && !p.swap);
        // The inverse of a weight is the product of its factors' inverses. Where undo holds, a zero factor
        // belongs to no present place.
        let [ilo, ihi] = [&lo, &hi].map(|t| inverses(t));
        // Two buffers in turn: each position round folds from one into the other, which holds the first
        // round's parents.
        let buf = [xc, if np > 0 { ix.kids[h + 3].len() } else { 0 }].map(|len| Scratch::new(4 * len.max(1)));
        let [mut tp, mut next] = buf.each_ref().map(|b| SyncPtr(b.ptr() as *mut [E8; 4]));
        for x in (0..xc).filter(|x| nib && self.pairs(*x) == [false; 2]) {
            // SAFETY: tp holds a slot for each place.
            unsafe { *tp.get().add(x) = [one8(); 4] }
        }
        pool::run(par.len().div_ceil(16), xc >= 64, &|k| {
            for p in &par[16 * k..par.len().min(16 * k + 16)] {
                let (x, mut o) = (p.at, get(p, 0));
                if let Some(r) = last.map(E8::splat) {
                    let b = get(p, 1);
                    for i in 0..4 {
                        o[i] = lerp(o[i], b[i], r)
                    }
                }
                if undo(p) {
                    o[0] = mul(o[0], E8::splat(weight(&ilo, &ihi, x)))
                }
                if p.two {
                    (o[2], o[3]) = (one8(), one8())
                }
                if p.swap {
                    o.swap(0, 2);
                    o.swap(1, 3)
                }
                // SAFETY: each place belongs to one task, and tp holds its slot.
                unsafe { *tp.get().add(x) = o }
            }
        });
        let (el, ones) = (E8::from_slice(&eq_table(&c.row[..3])), [one8(); 4]);
        for k in 0..np {
            let (kd, id) = (&ix.kids[h + 3 + k], &ix.ids[h + 3 + k]);
            let m = (np - k - 1) / 2;
            let (lo, hi) = (eq_table(&c.pos[k + 1..k + 1 + m]), eq_table(&c.pos[k + 1 + m..]));
            let at = |i: u32| {
                // SAFETY: i is a place of the level that tp holds.
                if i == ABSENT { ones } else { unsafe { *tp.get().add(i as usize) } }
            };
            let parts = pool::map(kd.len().div_ceil(8), kd.len() >= 32, |q| {
                let mut s = [Acc::new(); 5];
                for y in 8 * q..kd.len().min(8 * q + 8) {
                    let (mut a, mut b, e) = (
                        at(kd[y][0]),
                        at(kd[y][1]),
                        E8::splat(lo[id[y] as usize & ((1 << m) - 1)] * hi[id[y] as usize >> m]),
                    );
                    a[0] = mul(a[0], e);
                    b[0] = mul(b[0], e);
                    add4(&mut s, &a, &b, false)
                }
                crate::boolean::arr::map(s, |x| mul(x.reduce(), el).hsum())
            });
            let r = send(tr, crate::boolean::arr::from_fn(|i| parts.iter().map(|p| p[i]).sum()));
            pos[k] = r;
            let r = E8::splat(r);
            pool::run(kd.len().div_ceil(16), kd.len() >= 64, &|q| {
                for y in 16 * q..kd.len().min(16 * q + 16) {
                    let (a, b) = (at(kd[y][0]), at(kd[y][1]));
                    // SAFETY: each parent belongs to one task, and next holds its slot.
                    unsafe { *next.get().add(y) = crate::boolean::arr::from_fn(|i| lerp(a[i], b[i], r)) }
                }
            });
            core::mem::swap(&mut tp, &mut next)
        }
        // SAFETY: after the position rounds tp holds one place. The lane rounds follow, from the top down:
        // the upper half moves onto the lower, whose other lanes have weight zero.
        let mut l = unsafe { *tp.get() }.map(|x| x.to_array());
        for k in (0..3).rev() {
            let half = 1usize << k;
            let mut w = eq_table(&c.row[..k]);
            w.resize(8, E::ZERO);
            let up = l.map(|x| crate::boolean::arr::from_fn::<E, 8, _>(|i| x[(i + half) & 7]));
            let mut s = [Acc::new(); 5];
            add4(&mut s, &l.map(|x| E8::from_slice(&x)), &up.map(|x| E8::from_slice(&x)), false);
            let r = send(tr, crate::boolean::arr::map(s, |x| mul(x.reduce(), E8::from_slice(&w)).hsum()));
            row[k] = r;
            for i in 0..4 {
                for u in 0..half {
                    l[i][u] = l[i][u] + r * (l[i][u] + up[i][u])
                }
            }
        }
        let v = l.map(|x| x[0]);
        tr.write_whole(&v);
        let m = tr.challenges(2);
        join4(row, pos, &v, &m)
    }
    /// Whether the lower and the upper two nibbles below place x of level 2 differ from the constant one.
    #[inline(always)]
    fn pairs(&self, x: usize) -> [bool; 2] {
        let live = self.live[x >> 2] >> (16 * (x & 3));
        [live & 0xff != 0, live & 0xff00 != 0]
    }
    /// The words that share their leaves and their place below a root, a few to a job, so that scaled tables
    /// serve all of them.
    fn nib_jobs(&self, pos: &[E], ex: &[E], scaled: bool) -> Vec<Job> {
        let nw = self.cols.len();
        match &self.by {
            Some(by) if scaled => {
                let k = 2 + by.seg_log;
                let (ein, es) = (eq_table(&pos[..k]), eq_table(&pos[k..]));
                let per = if pool::threads() == 1 { usize::MAX } else { (nw / (6 * pool::threads())).max(4) };
                by.shapes
                    .iter()
                    .flat_map(|(n, m)| {
                        (0..*n).flat_map(move |i| m.chunks(per.min(m.len())).map(move |c| (i, c)))
                    })
                    .map(|(i, c)| {
                        let o = 4 * (by.wid[c[0].0 + i] & ((1 << by.seg_log) - 1));
                        Job {
                            ein: crate::boolean::arr::from_fn(|x| ein[o + x]),
                            words: c.iter().map(|(j, s)| (j + i, es[*s])).collect(),
                        }
                    })
                    .collect()
            }
            _ => (0..nw)
                .map(|j| Job {
                    ein: crate::boolean::arr::from_fn(|x| if scaled { ex[4 * j + x] } else { E::ONE }),
                    words: vec![(j, E::ONE)],
                })
                .collect(),
        }
    }
    /// One round on the nibble level after log2 S rounds with challenges rs, the lowest bound row bit first.
    /// A folded value is a sum of S lookups. With out, the folded values of both halves are written as
    /// [word][row vector][nibble], but for constant places and constant upper pairs. If scaled, the first
    /// nibble of a place carries the factor ein of its weight. Otherwise the written values carry no weight.
    fn nib_pass<const S: usize>(
        &self,
        rs: &[E],
        jobs: &[Job],
        ex: &[E],
        w: &[E8],
        scaled: bool,
        direct: bool,
        out: Option<SyncPtr<E8>>,
    ) -> Vec<[E; 5]> {
        let (cw, half) = (eq_table(rs), w.len());
        assert_eq!(cw.len(), S);
        let nt = past_caches(self.cols.len() * 2 * half * 16);
        // SAFETY: each table is written before it is read, the loads lie in the columns, which have 2 S half
        // row vectors, and out receives the places of this job's words alone.
        pool::map(jobs.len(), self.cols.len() * half >= 64, |k| unsafe {
            let job = &jobs[k];
            let mut tot = [Acc::new(); 5];
            // The loop below writes every table, so none is cleared first.
            let mut tb = core::mem::MaybeUninit::<[[Tab; S]; 16]>::uninit();
            for t in 0..16 {
                for s in 0..S {
                    let src = &*self.tab(16 * job.words[0].0 + t);
                    (tb.as_mut_ptr() as *mut Tab).add(S * t + s).write(if t & 3 == 0 && scaled {
                        src.scale(cw[s] * job.ein[t >> 2])
                    } else if S == 1 {
                        *src
                    } else {
                        src.scale(cw[s])
                    })
                }
            }
            let (tb, mut batch, mut staged) =
                (tb.assume_init_ref(), Batch::<4>::new(), [[[[E8::zero(); 4]; 4]; 2]; 8]);
            for &(j, es) in &job.words {
                let (p, mut acc) = (self.cols[j].as_ptr(), [Acc::new(); 5]);
                let places = || (0..4).map(|x| (x, self.pairs(4 * j + x))).filter(|x| x.1 != [false; 2]);
                for v0 in (0..half).step_by(8) {
                    let staged = &mut staged[..(half - v0).min(8)];
                    for (x, [_, both]) in places() {
                        for (v, o) in (v0..).zip(staged.iter_mut()) {
                            for t in 0..if both { 4 } else { 2 } {
                                [o[0][x][t], o[1][x][t]] =
                                    folded(&tb[4 * x + t], p.add(8 * v), half, 16 * x + 4 * t)
                            }
                        }
                    }
                    for (v, [l, u]) in (v0..).zip(staged.iter_mut()) {
                        for (x, [_, both]) in places() {
                            if let Some(o) = out {
                                let (at, n) = (
                                    |v: usize| o.get().add((j * 2 * half + v) * 16 + 4 * x),
                                    if both { 4 } else { 2 },
                                );
                                put(at(v), &l[x][..n], nt);
                                put(at(v + half), &u[x][..n], nt)
                            }
                            if !scaled {
                                let e = E8::splat(ex[4 * j + x]);
                                (l[x][0], u[x][0]) = (mul(l[x][0], e), mul(u[x][0], e))
                            }
                            batch.take(&l[x], &u[x], both)
                        }
                        batch.weigh(&mut acc, w[v], direct)
                    }
                }
                for y in 0..5 {
                    tot[y].add(acc[y].reduce(), E8::splat(es))
                }
            }
            if nt {
                _mm_sfence()
            }
            crate::boolean::arr::map(tot, |t| t.reduce().hsum())
        })
    }
    /// nib_pass for words that share tables, one place of a word at a time, with nothing written. The weight
    /// of a row vector is a product over the bits of its index, so for the low bits the tables of the first
    /// two nibbles hold it.
    fn table_pass<const S: usize>(&self, rs: &[E], jobs: &[Job], row: &[E], direct: bool) -> Vec<[E; 5]> {
        let (cw, half) = (eq_table(rs), 1usize << (row.len() - 3));
        let (a, b) = (row.len().min(5), row.len().min(7));
        let (fa, fb, rest) = (eq_table(&row[3..a]), eq_table(&row[a..b]), eq_table(&row[b..]));
        let (n, lanes) = (fa.len() * fb.len(), E8::from_slice(&eq_table(&row[..3])));
        assert_eq!(cw.len(), S);
        // SAFETY: fa and fb have at most four entries, each table that is read was written, and the loads lie
        // in the columns, which have 2 S half row vectors.
        pool::map(4 * jobs.len(), true, |k| unsafe {
            let (job, x) = (&jobs[k / 4], k % 4);
            let mut tb = core::mem::MaybeUninit::<[[Tab; S]; 10]>::uninit();
            let tb = tb.as_mut_ptr() as *mut [Tab; S];
            let first = fa.iter().enumerate().map(|(i, f)| (i, 0, *f * job.ein[x]));
            let second = fb.iter().enumerate().map(|(i, f)| (4 + i, 1, *f));
            for (at, t, f) in first.chain(second).chain([(8, 2, E::ONE), (9, 3, E::ONE)]) {
                for s in 0..S {
                    (tb.add(at) as *mut Tab)
                        .add(s)
                        .write((*self.tab(16 * job.words[0].0 + 4 * x + t)).scale(cw[s] * f))
                }
            }
            let (mut tot, mut batch, [mut l, mut u]) =
                ([Acc::new(); 5], Batch::<4>::new(), [[E8::zero(); 4]; 2]);
            for &(j, es) in job.words.iter().filter(|w| self.pairs(4 * w.0 + x) != [false; 2]) {
                let (p, both) = (self.cols[j].as_ptr(), self.pairs(4 * j + x)[1]);
                for (v0, e) in (0..half).step_by(n).zip(&rest) {
                    let mut s = [Acc::new(); 5];
                    for i in 0..n {
                        let at = [i & (fa.len() - 1), 4 + (i >> (a - 3)), 8, 9];
                        for t in 0..if both { 4 } else { 2 } {
                            [l[t], u[t]] = folded(&*tb.add(at[t]), p.add(8 * (v0 + i)), half, 16 * x + 4 * t)
                        }
                        batch.take(&l, &u, both);
                        if batch.len == 4 || i + 1 == n {
                            batch.spill(&mut s, direct)
                        }
                    }
                    for y in (0..5).filter(|y| *y != 1 || direct) {
                        tot[y].add(s[y].reduce_add(batch.plain[y]), E8::splat(es * *e))
                    }
                    batch.plain = [E8::zero(); 5]
                }
            }
            crate::boolean::arr::map(tot, |t| mul(t.reduce(), lanes).hsum())
        })
    }
    /// The round after log2 S <= 1 rounds on the nibble level from byte tables: the product of two folded
    /// nibbles is a sum of lookups, one for each two rows that they come from.
    fn byte_pass<const S: usize>(&self, rs: &[E], jobs: &[Job], w: &[E8], direct: bool) -> Vec<[E; 5]> {
        let (cw, half) = (eq_table(rs), w.len());
        assert!(cw.len() == S && S <= 2);
        pool::map(jobs.len(), true, |k| {
            // SAFETY: the tables lie end to end, each with the room that fill writes, and 24 whole ones hold
            // them all. A lookup reads an entry whose index has only bits of live, which fill wrote. The
            // loads lie in the columns, which have 2 S half row vectors.
            with_tabs(24, |mut at| unsafe {
                let job = &jobs[k];
                let (j0, live) = (job.words[0].0, job.words.iter().fold(0, |a, w| a | self.live[w.0]));
                // t[b][s + s'] serves byte b for its nibbles at the rows s and s' of the folded bit.
                let mut t = [[at as *const BTab; 3]; 8];
                for b in 0..8 {
                    let (nib, byte) = (self.tab(16 * j0 + 2 * b), (live >> (8 * b)) as u8);
                    for k in 0..2 * S - 1 {
                        if S == 1 && b & 1 == 1 {
                            t[b][k] = self.btab(j0).add(b);
                            continue;
                        }
                        let c = cw[k / 2] * cw[k.div_ceil(2)];
                        BTab::fill(
                            at,
                            &*nib,
                            &(*nib.add(1)).scale(if b & 1 == 0 { c * job.ein[b / 2] } else { c }),
                            byte,
                        );
                        t[b][k] = at;
                        at = at.byte_add(32 * (byte as usize | 7) + 32)
                    }
                }
                let low = splat(0x01ff_01ff_01ff_01ff);
                // The offsets of entries, 32 times the byte in 16 bits each: ix[a][b][i] serves the bytes 2 x
                // + i and takes their low nibbles from row a. Row s + S u is row s of the folded bit in the
                // half u.
                let mixed = |p: *const u64, ix: &mut [[[V; 2]; 4]; 4]| {
                    let d: [[V; 2]; 4] = crate::boolean::arr::from_fn(|a| {
                        offsets(load(p.add(8 * half * (2 * (a % S) + a / S % 2))), live)
                    });
                    for (a, b) in (0..4 * S * S).map(|i| (i / (2 * S), i % (2 * S))) {
                        let mix = |i: usize| _mm512_ternarylogic_epi64::<0xca>(low, d[a][i], d[b][i]);
                        ix[a][b] = if a == b { d[a] } else { [mix(0), mix(1)] }
                    }
                };
                let (mut tot, mut batch, mut ix) =
                    ([Acc::new(); 5], Batch::<4>::new(), [[[zero(); 2]; 4]; 4]);
                mixed(self.cols[j0].as_ptr(), &mut ix);
                for (n, &(j, es)) in job.words.iter().enumerate() {
                    let (p, mut acc) = (self.cols[j].as_ptr(), [Acc::new(); 5]);
                    let after = job.words.get(n + 1).map_or(p, |w| self.cols[w.0].as_ptr());
                    for v in 0..half {
                        for x in 0..4 {
                            macro_rules! five_of {
                                ($i:literal) => {{
                                    let t = t[2 * x + $i];
                                    let at =
                                        |a: usize, b: usize| (&raw const ix[a][b][$i] as *const u16).add(x);
                                    let (p0, p1, mid) = if S == 1 {
                                        let mid = look([t[0]; 2], [at(0, 1), at(1, 0)]);
                                        (look([t[0]], [at(0, 0)]), look([t[0]], [at(1, 1)]), mid)
                                    } else {
                                        let t = [t[0], t[1], t[1], t[2]];
                                        let of = |a: usize, b: usize| {
                                            [at(a, b), at(a, b + 1), at(a + 1, b), at(a + 1, b + 1)]
                                        };
                                        let (up, down) = (of(0, 2), of(2, 0));
                                        let mid = look::<8>(
                                            core::array::from_fn(|i| t[i % 4]),
                                            core::array::from_fn(|i| if i < 4 { up[i] } else { down[i % 4] }),
                                        );
                                        (look(t, of(0, 0)), look(t, of(2, 2)), mid)
                                    };
                                    // mid is the linear coefficient.
                                    let sum = p0.add(p1);
                                    let pi = sum.add(mid);
                                    let pw = p0.add(mulx(mid.add(mulx(pi))));
                                    [p0, p1, pi, pw, pw.add(sum)]
                                }};
                            }
                            match self.pairs(4 * j + x) {
                                [false, false] => {}
                                [_, false] => batch.alone(five_of!(0)),
                                _ => {
                                    let o = &mut batch.pq[batch.len];
                                    o[0] = five_of!(0);
                                    o[1] = five_of!(1);
                                    batch.len += 1
                                }
                            }
                        }
                        // A load of a part of a stored vector waits until the store is done, so the products
                        // come between.
                        mixed(if v + 1 < half { p.add(8 * v + 8) } else { after }, &mut ix);
                        batch.weigh(&mut acc, w[v], direct)
                    }
                    for y in 0..5 {
                        tot[y].add(acc[y].reduce(), E8::splat(es))
                    }
                }
                crate::boolean::arr::map(tot, |t| t.reduce().hsum())
            })
        })
    }
}
/// The sum of S lookups of the nibble at bit sh in the row vectors at p, p + 2 half, and so on, and the same
/// from p + half on.
///
/// # Safety
/// 2 S half row vectors from p on, less those below p in its half, can be read.
#[inline(always)]
unsafe fn folded<const S: usize>(t: &[Tab; S], p: *const u64, half: usize, sh: usize) -> [E8; 2] {
    // SAFETY: as the caller promises.
    unsafe {
        let (sh, mut a) = (splat(sh as u64), [E8::zero(); 2]);
        for s in 0..S {
            let (t, at) = (t[s], |u: usize| _mm512_srlv_epi64(load(p.add(8 * half * (2 * s + u))), sh));
            a = [a[0].add(t.get(at(0))), a[1].add(t.get(at(1)))]
        }
        a
    }
}
/// Words that read the same tables in a round on the nibble level.
struct Job {
    /// The factors of the weights of the four places that the tables take.
    ein: [E; 4],
    /// The words, each with the factor of its weight that the tables do not take.
    words: Vec<(usize, E)>,
}
