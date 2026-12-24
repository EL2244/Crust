//! The glue stage (Theorem B10): all constraints of a lane, and the claim that accumulation adds, become one claim with two terms,
//! on the words of the calls and on the auxiliary words.
use crate::accumulate::Added;
use crate::field::*;
use crate::layout::*;
use crate::oracle::*;
use crate::program::*;
use crate::tower::*;
use base::need;
use prover::field::{eq_table, F};
use rayon::prelude::*;

/// Forms laid out in one array.
struct Flat {
    end: Vec<u32>,
    term: Vec<(u32, u64)>,
}
impl Flat {
    fn new(f: &[Form]) -> Flat {
        Flat {
            end: f
                .iter()
                .scan(0, |s, x| {
                    *s += x.len() as u32;
                    Some(*s)
                })
                .collect(),
            term: f.concat(),
        }
    }
    fn iter(&self) -> impl Iterator<Item = &[(u32, u64)]> {
        self.end.iter().scan(0, |s, e| {
            let r = &self.term[*s..*e as usize];
            *s = *e as usize;
            Some(r)
        })
    }
    /// c += sum of w_f times form f
    fn scatter(&self, w: &[T], c: &mut [T]) {
        for (f, w) in self.iter().zip(w) {
            for e in f {
                c[e.0 as usize] += w.scale(e.1);
            }
        }
    }
}
/// The products grouped by first factor: entry (second factor's form, product, power of Y).
pub struct Plan {
    pub firsts: usize,
    start: Vec<u32>,
    entry: Vec<(u32, u32, u8)>,
    forms: Flat,
    linear: Flat,
}
impl Plan {
    pub fn new(p: &Program) -> Plan {
        assert!(p.linear.len() <= 1 << 16);
        let mut l = vec![vec![]; p.firsts()];
        for (i, q) in p.products.iter().enumerate() {
            for u in 0..3 {
                for v in 0..3 {
                    if q.a[u] != NONE && q.b[v] != NONE {
                        l[q.a[u] as usize].push((q.b[v], i as u32, (u + v) as u8));
                    }
                }
            }
        }
        let start = std::iter::once(0)
            .chain(l.iter().scan(0, |s, x| {
                *s += x.len() as u32;
                Some(*s)
            }))
            .collect();
        Plan { firsts: l.len(), start, entry: l.concat(), forms: Flat::new(&p.forms), linear: Flat::new(&p.linear) }
    }
    /// Rounds of halving.
    pub fn halvings(&self) -> usize {
        self.firsts.next_power_of_two().trailing_zeros() as usize
    }
    pub fn entries(&self) -> usize {
        self.entry.len()
    }
}
/// The combination of the constraints under eq(gamma, .): the weights of each product at Y^0..Y^4, and the form C.
struct Combined {
    h: Vec<[T; 5]>,
    c: Vec<T>,
}
fn combine(p: &Program, pl: &Plan, gamma: &[T]) -> Combined {
    let w = eq_t(gamma, p.linear.len());
    let mut c = vec![T::ZERO; p.words()];
    pl.linear.scatter(&w, &mut c);
    Combined {
        h: p.products.iter().map(|q| hankel(q.at.map(|i| if i == NONE { T::ZERO } else { w[i as usize] }))).collect(),
        c,
    }
}
/// The coefficients of the form D of the closing, divided by s, and s. None if s is zero.
fn closing(
    p: &Program,
    pl: &Plan,
    cb: Combined,
    x: &[T],
    y: T,
    rho: T,
    theta: &[T],
    added: &Added,
) -> Option<(Vec<T>, T)> {
    let s = x.iter().fold(T::ONE, |s, x| s * *x);
    let inv = T::of(s.k().inv());
    let (mut xa, mut xb) = (vec![rho * inv], vec![y * inv]);
    for x in x.iter().rev() {
        for i in 0..xa.len() {
            if xa.len() < pl.firsts {
                xa.push(xa[i] * *x);
                xb.push(xb[i]);
            }
            xb[i] = xb[i] * *x;
        }
    }
    let (mut c, mut fw) = (cb.c, xa);
    fw.truncate(pl.firsts);
    fw.resize(p.forms.len(), T::ZERO);
    for (q, h) in p.products.iter().zip(&cb.h) {
        for v in 0..3 {
            if q.b[v] != NONE {
                let mut t = Sum::default();
                for u in 0..3 {
                    if q.a[u] != NONE {
                        t.add(xb[q.a[u] as usize], h[u + v]);
                    }
                }
                fw[q.b[v] as usize] += t.value();
            }
        }
    }
    pl.forms.scatter(&fw, &mut c);
    let h = hankel([theta[0] * inv, theta[1] * inv, theta[2] * inv]);
    for (f, k) in p.exports.iter().zip(&added.exports) {
        for u in 0..3 {
            let w: T = (0..3).map(|v| h[u + v].scale(k.0[v])).sum();
            for e in &f[u] {
                c[e.0 as usize] += w.scale(e.1);
            }
        }
    }
    (s != T::ZERO).then_some((c, s))
}
/// Fold pairs of rows of the given width; a missing row is zero.
fn fold_rows(v: &mut Vec<T>, width: usize, x: T) {
    v.resize(v.len().div_ceil(2 * width) * 2 * width, T::ZERO);
    for r in 0..v.len() / (2 * width) {
        for i in 0..width {
            let (a, b) = (v[2 * r * width + i], v[(2 * r + 1) * width + i]);
            v[r * width + i] = a + x * (a + b);
        }
    }
    v.truncate(v.len() / 2);
}
/// Index bits for tiles and pairs of auxiliary quarters.
fn tile_bits(p: &Program) -> usize {
    p.tiles().max(p.quarters().div_ceil(2)).next_power_of_two().trailing_zeros() as usize
}
fn widths(i: usize) -> [usize; 2] {
    [2 * PER_CALL, if i < 6 { 32 } else { 64 }]
}
/// Weights on the cube for quarters 0 and 1 of the tiles and for even and odd auxiliary quarters.
fn cubes(calls: &[T], aux: &[T]) -> [Vec<K>; 4] {
    let mut u: [Vec<K>; 4] = std::array::from_fn(|_| vec![K::ZERO; CUBE]);
    let bits = |c: T| (0..64).map(move |b| c.scale(1 << b).k());
    for (half, c) in calls.chunks(PER_CALL).enumerate() {
        for k in 0..PER_CALL {
            // the output is state[i] + state[i + 8], then state[i + 8] + chaining value[i]
            let w = match k {
                0..=3 => c[k] + c[16 + k],
                16.. => c[k] + c[k - 4],
                _ => c[k],
            };
            for (b, x) in bits(w).enumerate() {
                let (s, z) = call_bit(half, 2 * k + b / 32, b % 32);
                u[s][z] = x;
            }
        }
    }
    for (i, c) in aux.iter().enumerate() {
        for (b, x) in bits(*c).enumerate() {
            u[2 + i / 32][64 * (i % 32) + b] = x;
        }
    }
    u
}
/// The weights of the two terms, with s on the quarter's parity.
fn weights(p: &Program, lay: &Layout, lane: usize, r: &[K], chi: &[K], s: [K; 2]) -> [Weight; 2] {
    let (ea, et) = (eq_low(&r[3 + lay.g..]), eq_low(&chi[6..6 + tile_bits(p)]));
    let mut top = [vec![], vec![]];
    for ah in 0..lay.a[lane] {
        for t in 0..p.tiles() {
            for q in 0..2 {
                top[0].push((lay.quarter(lane, ah, t, q), ea[ah] * et[t] * s[q]));
            }
        }
        for q in 0..p.quarters() {
            top[1].push((lay.auxiliary(lane, ah, q), ea[ah] * et[q / 2] * s[q % 2]));
        }
    }
    top.map(|u| Weight {
        low: r[3..3 + lay.g].iter().rev().copied().collect(),
        inner: Inner::Eq([&r[..3], &chi[..6]].concat()),
        top: Top::List(u.into_iter().filter(|x| !x.1.is_zero()).collect()),
    })
}
fn mix(a: &[K], b: &[K], x: K) -> Vec<K> {
    a.iter().zip(b).map(|(a, b)| *a + x * (*a + *b)).collect()
}
fn send(t: &mut impl Channel, v: &[T]) {
    t.send(&mut v.iter().map(|x| x.k()).collect::<Vec<_>>())
}
fn read(t: &mut Reader, n: usize) -> Vec<T> {
    t.read(n).into_iter().map(T::of).collect()
}
fn lifted(v: &[K]) -> Vec<T> {
    v.iter().map(|x| T::of(*x)).collect()
}
fn quad(v: T, m: &[T], r: T) -> T {
    m[0] + r * (v + m[1] + r * m[1])
}

/// public: the public words of each live slot.
pub fn check(
    t: &mut Reader,
    p: &Program,
    pl: &Plan,
    lay: &Layout,
    lane: usize,
    added: &Added,
    public: &[[u64; PUBLIC]],
) -> Option<Pending> {
    let bits = added.point.len();
    let c = lifted(&t.draw(Some(5), bits + 16));
    let (mut v, mut w, mut r) = (T::ZERO, added.claim, vec![]);
    for a in &c[..bits] {
        let m = read(t, 4);
        r.push(t.coin(1));
        let z = T::of(r[r.len() - 1]);
        v += (*a + z) * m[0] + (*a + z * z) * m[1];
        w = quad(w, &m[2..], z);
    }
    let x: Vec<T> = (0..pl.halvings())
        .map(|_| {
            let m = read(t, 2);
            let x = T::of(t.coin(1));
            v = m[0] + x * (v + x * m[1]);
            x
        })
        .collect();
    let (m, rt) = (read(t, 4), lifted(&r));
    let e = added.point.iter().zip(&rt).fold([T::ONE, T::ZERO, T::ZERO], |s, (a, b)| {
        let mut f = lift(*a);
        f[0] += *b + T::ONE;
        mul3(s, f)
    });
    let psi = added.psi();
    if !need("seal.glue.added", (0..3).map(|j| m[1 + j] * dot_t(&e, &psi[j..])).sum::<T>() == w) {
        return None;
    }
    let k = lifted(&t.draw(Some(0), 4));
    v += dot_t(&k, &m);
    let (d, scale) = closing(p, pl, combine(p, pl, &c[bits..]), &x, m[0], k[0], &k[1..], added)?;
    let es = eq_t(&rt, public.len());
    for (j, c) in d[p.first_public()..].iter().enumerate() {
        v += scale * *c * es.iter().zip(public).map(|(e, w)| e.scale(if j < PUBLIC { w[j] } else { 1 })).sum();
    }
    let mut chi = vec![];
    let v = rounds(t, 7 + tile_bits(p), v.k(), &mut chi);
    let s = chi.pop().unwrap();
    let (rows, mut calls, mut aux) =
        (eq_t(&lifted(&chi), 64 << tile_bits(p)), [Sum::default(); 2 * PER_CALL], [Sum::default(); 64]);
    for (r, e) in d[..p.first_aux()].chunks(2 * PER_CALL).zip(&rows) {
        for (a, x) in calls.iter_mut().zip(r) {
            a.add(*x, *e);
        }
    }
    for (i, r) in d[p.first_aux()..p.first_public()].chunks(32).enumerate() {
        for (a, x) in aux[32 * (i / 64 % 2)..].iter_mut().zip(r) {
            a.add(*x, rows[i / 128 * 64 + i % 64]);
        }
    }
    let (u, [a, b]) = (
        cubes(&calls.map(|x| x.value() * scale), &aux.map(|x| x.value() * scale)),
        weights(p, lay, lane, &r, &chi, [s + K::ONE, s]),
    );
    Some(Pending { v, terms: vec![Term { u: mix(&u[0], &u[1], s), w: a }, Term { u: mix(&u[2], &u[3], s), w: b }] })
}

/// Whether the checker's form D of the closing, on the words of one slot, agrees with these values of the constraints and exports,
/// for challenges from coin. The program test compares the loader with its interpreter by this.
pub fn loads(p: &Program, pl: &Plan, w: &[u64], values: &[u64], exports: &[F], mut coin: impl FnMut() -> u64) -> bool {
    let mut draw = |n: usize| (0..n).map(|_| T(coin(), coin())).collect::<Vec<T>>();
    let (gamma, x, k, e) = (draw(16), draw(pl.halvings()), draw(4), draw(2 * exports.len()));
    let at = |f: &[(u32, u64)]| T(f.iter().fold(0, |s, e| s ^ prover::field::kmul(e.1, w[e.0 as usize])), 0);
    let (cb, f): (_, Vec<T>) = (combine(p, pl, &gamma), pl.forms.iter().map(at).collect());
    let second = |s: &[u32]| pl.entry[s[0] as usize..s[1] as usize].iter().map(|e| f[e.0 as usize] * cb.h[e.1 as usize][e.2 as usize]).sum();
    let (mut a, mut b): (_, Vec<T>) = (f[..pl.firsts].to_vec(), pl.start.windows(2).map(second).collect());
    let mut v: T = eq_t(&gamma, values.len()).iter().zip(values).map(|(e, y)| e.scale(*y)).sum();
    for u in [&mut a, &mut b] {
        u.resize(1 << x.len(), T::ZERO);
    }
    for z in &x {
        let (a1, b1) = (a.split_off(a.len() / 2), b.split_off(b.len() / 2));
        v = dot_t(&a, &b1) + *z * (v + *z * dot_t(&a1, &b));
        for i in 0..a.len() {
            (a[i], b[i]) = (a[i] + *z * a1[i], *z * b[i] + b1[i]);
        }
    }
    let added = Added { point: vec![], claim: T::ZERO, lambda: T::ZERO, exports: e.chunks(2).map(|c| F([c[0].0, c[0].1, c[1].0])).collect() };
    let g = added.exports.iter().zip(exports).fold(F::ZERO, |s, (c, y)| s + *c * *y);
    v += k[0] * a[0] + dot_t(&k[1..], &lift(g));
    values.len() == p.linear.len()
        && exports.len() == p.exports.len()
        && closing(p, pl, cb, &x, a[0], k[0], &k[1..], &added)
            .is_some_and(|(d, s)| s * d.iter().zip(w).map(|(c, y)| c.scale(*y)).sum() == v)
}

#[inline(always)]
fn differences<L: Lanes>(x: L) -> [L; 8] {
    let (a, b) = (x.map(diff::<0>), x.map(diff::<1>));
    let c = a.map(diff::<1>);
    [x, a, b, c, x.map(diff::<2>), a.map(diff::<2>), b.map(diff::<2>), c.map(diff::<2>)]
}
/// For eight items and each set S of the three bits of their number: the sum over e of the products of the S-differences of P_e and Q_e.
/// With S empty this is the combined constraint itself, which is zero on slots (from = 1) and includes C otherwise.
fn points<L: Lanes>(pl: &Plan, q: &[T], c: &[T], w: &[L], from: usize) -> [[T; 8]; 8] {
    let f: Vec<L> = pl
        .forms
        .iter()
        .map(|f| {
            let (mut s, mut a, mut scaled) = (L::zero(), L::lin(), false);
            for e in f {
                if e.1 == 1 {
                    s = s.xor(w[e.0 as usize])
                } else {
                    w[e.0 as usize].scale(all(e.1), &mut a);
                    scaled = true
                }
            }
            if scaled {
                s.xor(L::lin_value(a))
            } else {
                s
            }
        })
        .collect();
    let mut acc = [L::acc(); 8];
    for e in 0..pl.firsts {
        let mut s = L::acc();
        for i in pl.start[e] as usize..pl.start[e + 1] as usize {
            f[pl.entry[i].0 as usize].fma(T8::all(q[i]), &mut s);
        }
        let (a, b) = (differences(f[e]), differences(L::value(s)));
        for s in from..8 {
            a[s].fma(b[s], &mut acc[s]);
        }
    }
    if from == 0 {
        for (w, c) in w.iter().zip(c) {
            w.fma(T8::all(*c), &mut acc[0]);
        }
    }
    acc.map(|a| L::value(a).lanes())
}
/// Fold each group of eight items to one; eight groups make a new group.
fn fold_groups<L: Lanes>(g: &[Vec<L>], e: &[T]) -> Vec<Vec<T8>> {
    let (n, e): (usize, Vec<T8>) = (g[0].len(), e.iter().map(|x| T8::all(*x)).collect());
    g.chunks(8)
        .map(|c| {
            (0..n)
                .into_par_iter()
                .with_min_len(256)
                .map(|w| {
                    let x = L::transposed(std::array::from_fn(|j| c.get(j).map_or(L::zero(), |v| v[w])));
                    let mut a = L::acc();
                    for (x, e) in x.iter().zip(&e) {
                        x.fma(*e, &mut a);
                    }
                    L::value(a)
                })
                .collect()
        })
        .collect()
}
struct Slots<'a, C: Channel> {
    t: &'a mut C,
    c: Vec<T>,
    r: Vec<K>,
    gamma: [Vec<T>; 3],
    g: [Vec<T>; 3],
}
impl<C: Channel> Slots<'_, C> {
    /// Up to three rounds, on the bits of an item's number in its group.
    fn level<L: Lanes>(&mut self, pl: &Plan, q: &[T], c: &[T], groups: &[Vec<L>]) -> Vec<Vec<T8>> {
        let (at, bits) = (self.r.len(), self.c.len());
        let m = 3.min(bits - at);
        let e = eq_t(&self.c[at + m..], groups.len());
        let sum = groups
            .par_iter()
            .zip(&e)
            .map(|(w, e)| points(pl, q, c, w, (at == 0) as usize).map(|r| r.map(|x| x * *e)))
            .reduce(|| [[T::ZERO; 8]; 8], |a, b| std::array::from_fn(|s| std::array::from_fn(|i| a[s][i] + b[s][i])));
        // values at 0 and 1 and the leading coefficient (digit 2) in each variable
        let mut tab: Vec<T> = (0..3usize.pow(m as u32))
            .map(|x| {
                let d = |i: u32| x / 3usize.pow(i) % 3;
                sum[(0..3).map(|i| d(i) / 2 << i).sum::<usize>()][(0..3).map(|i| d(i) % 2 << i).sum::<usize>()]
            })
            .collect();
        for i in 0..m {
            let e = eq_t(&self.c[at + i + 1..at + m], 8);
            let h: Vec<T> = (0..3)
                .map(|d| e.iter().enumerate().map(|(y, e)| *e * tab[d + 3 * (y % 2 + 3 * (y / 2))]).sum())
                .collect();
            let (mut a, mut b) = (Sum::default(), Sum::default());
            for (u, v) in self.gamma.iter().zip(&self.g) {
                for (u, v) in u.chunks(2).zip(v.chunks(2)) {
                    a.add(u[0], v[0]);
                    b.add(u[0] + u[1], v[0] + v[1]);
                }
            }
            send(self.t, &[h[0] + h[1] + h[2], h[2], a.value(), b.value()]);
            self.r.push(self.t.coin(1));
            let z = T::of(self.r[at + i]);
            tab = tab.chunks(3).map(|c| c[0] + z * (c[0] + c[1] + c[2] + z * c[2])).collect();
            for v in self.gamma.iter_mut().chain(&mut self.g) {
                fold_rows(v, 1, z);
            }
        }
        fold_groups(groups, &eq_t(&lifted(&self.r[at..]), 8))
    }
}

/// groups: the words of each group of eight slots. g: the values g(i). fold gives the fold of the table under a weight.
/// Returns the two terms as (weight, weights on the cube, fold).
pub fn prove<C: Channel>(
    t: &mut C,
    p: &Program,
    pl: &Plan,
    lay: &Layout,
    lane: usize,
    added: &Added,
    g: &[F],
    groups: &[Vec<V>],
    fold: impl Fn(&Weight) -> Vec<K>,
) -> Vec<(Weight, Vec<K>, Vec<K>)> {
    let bits = added.point.len();
    let mut c = lifted(&t.draw(Some(5), bits + 16));
    let cb = combine(p, pl, &c.split_off(bits));
    let q: Vec<T> = pl.entry.iter().map(|e| cb.h[e.1 as usize][e.2 as usize]).collect();
    let (psi, e) = (added.psi(), eq_table(&added.point, F::ONE));
    let gamma = [0, 1, 2].map(|j| e.iter().map(|e| (0..3).map(|u| psi[u + j].scale(e.0[u])).sum()).collect());
    let g = [0, 1, 2].map(|j| (0..e.len()).map(|i| T(g.get(i).map_or(0, |x| x.0[j]), 0)).collect());
    let mut s = Slots { t, c, r: vec![], gamma, g };
    let mut up = s.level(pl, &q, &cb.c, groups);
    while s.r.len() < bits {
        up = s.level(pl, &q, &cb.c, &up);
    }
    let Slots { t, r, g, .. } = s;
    let mut w: Vec<T> = up[0].iter().map(|x| x.lanes()[0]).collect();
    let f: Vec<T> = pl.forms.iter().map(|f| f.iter().map(|e| w[e.0 as usize].scale(e.1)).sum()).collect();
    let mut a = f[..pl.firsts].to_vec();
    let mut b: Vec<T> = pl
        .start
        .windows(2)
        .map(|s| {
            let mut u = Sum::default();
            for i in s[0] as usize..s[1] as usize {
                u.add(f[pl.entry[i].0 as usize], q[i]);
            }
            u.value()
        })
        .collect();
    for v in [&mut a, &mut b] {
        v.resize(1 << pl.halvings(), T::ZERO);
    }
    let mut x = vec![];
    while a.len() > 1 {
        let (a1, b1) = (a.split_off(a.len() / 2), b.split_off(b.len() / 2));
        send(t, &[dot_t(&a, &b1), dot_t(&a1, &b)]);
        let z = T::of(t.coin(1));
        for i in 0..a.len() {
            (a[i], b[i]) = (a[i] + z * a1[i], z * b[i] + b1[i]);
        }
        x.push(z);
    }
    send(t, &[a[0], g[0][0], g[1][0], g[2][0]]);
    let k = lifted(&t.draw(Some(0), 4));
    let (mut d, scale) = closing(p, pl, cb, &x, a[0], k[0], &k[1..], added).unwrap();
    for x in &mut d {
        *x = *x * scale;
    }
    let mut tabs = [&mut d, &mut w].map(|v| {
        v.truncate(p.first_public());
        let aux = v.split_off(p.first_aux());
        [std::mem::take(v), aux]
    });
    let mut chi = vec![];
    for i in 0..6 + tile_bits(p) {
        let (mut a, mut b) = (Sum::default(), Sum::default());
        for k in 0..2 {
            let n = widths(i)[k];
            for v in &mut tabs {
                let l = v[k].len().div_ceil(2 * n) * 2 * n;
                v[k].resize(l, T::ZERO);
            }
            for (u, v) in tabs[0][k].chunks(2 * n).zip(tabs[1][k].chunks(2 * n)) {
                for j in 0..n {
                    a.add(u[j], v[j]);
                    b.add(u[j] + u[n + j], v[j] + v[n + j]);
                }
            }
        }
        send(t, &[a.value(), b.value()]);
        chi.push(t.coin(1));
        for v in &mut tabs {
            for k in 0..2 {
                fold_rows(&mut v[k], widths(i)[k], T::of(chi[i]));
            }
        }
    }
    let u = cubes(&tabs[0][0], &tabs[0][1]);
    let ([w0, w2], [w1, w3]) =
        (weights(p, lay, lane, &r, &chi, [K::ONE, K::ZERO]), weights(p, lay, lane, &r, &chi, [K::ZERO, K::ONE]));
    let f = [w0, w1, w2, w3].map(|w| fold(&w));
    let one = |v: &[Vec<K>]| mix(&v[0], &v[1], K::ONE).iter().zip(&v[0]).map(|(a, b)| *a + *b).collect::<Vec<K>>();
    t.send(&mut [
        dot(&u[0], &f[0]) + dot(&u[2], &f[2]),
        dot(&one(&u[..2]), &one(&f[..2])) + dot(&one(&u[2..]), &one(&f[2..])),
    ]);
    let s = t.coin(1);
    let [a, b] = weights(p, lay, lane, &r, &chi, [s + K::ONE, s]);
    vec![(a, mix(&u[0], &u[1], s), mix(&f[0], &f[1], s)), (b, mix(&u[2], &u[3], s), mix(&f[2], &f[3], s))]
}
