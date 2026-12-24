//! Link: a committed row g equals the polynomial behind a stand-alone tree U. A variant of pages (the stored polynomial
//! oracle): store and load under a natively checked root (Exact), a stored handle (Stored) or a canonical handle
//! (Canon).
//! U has t equal strata of q * A^h leaves, one query each; the root is a chain over the t*q top nodes.
use crate::{field::*, hash::*, pcs::*, poly::*};
use std::arch::x86_64::*;
/// Tree layouts: binary, or ternary with the first child in the key slot.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    Bin,
    Tern,
}
/// Inter(lm): 2^lm interleaved rows at one point. Pts(c): values of f at c points of an aligned coset.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Fmt {
    Inter(usize),
    Pts(usize),
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Exact,
    Stored,
    Canon,
}
/// What a query checks: the whole leaf, one uniform symbol, or the first symbol (weakened).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Chk {
    Whole,
    One,
    First,
}
/// 2^ln coefficients, t queries, u pins, g grinding bits.
#[derive(Clone, Copy, Debug)]
pub struct Lp {
    pub ln: usize,
    pub mode: Mode,
    pub fmt: Fmt,
    pub t: usize,
    pub q: usize,
    pub h: usize,
    pub u: usize,
    pub kind: Kind,
    pub chk: Chk,
    pub g: u32,
}
/// Each flag drops one condition; the default is the full protocol.
#[derive(Clone, Copy, Default, Debug)]
pub struct Weak {
    pub no_abs: bool,
    pub no_pin: bool,
    pub no_deg: bool,
    pub n_free: bool,
    pub extra_q: usize,
    pub biased: bool,
    pub any_chk: bool,
    pub z_no_root: bool,
    pub free_store: bool,
    pub any_prod: bool,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Role {
    Host,
    Store,
    Load,
}
fn lc(n: usize, k: usize) -> f64 {
    (0..k).map(|i| ((n - i) as f64 / (k - i) as f64).log2()).sum()
}
impl Lp {
    pub fn c(&self) -> usize {
        match self.fmt {
            Fmt::Inter(l) => 1 << l,
            Fmt::Pts(c) => c,
        }
    }
    pub fn ar(&self) -> usize {
        match self.mode {
            Mode::Bin => 2,
            Mode::Tern => 3,
        }
    }
    pub fn sub(&self) -> usize {
        self.ar().pow(self.h as u32)
    }
    pub fn s(&self) -> usize {
        self.q * self.sub()
    }
    pub fn n(&self) -> usize {
        self.t * self.s()
    }
    /// Domain index of symbol e of leaf i.
    pub fn pt(&self, i: usize, e: usize) -> u64 {
        match self.fmt {
            Fmt::Inter(_) => i as u64,
            Fmt::Pts(c) => (i << lg(c) | e) as u64,
        }
    }
    fn pack(&self, w: &Weak) -> u64 {
        let f = matches!(self.fmt, Fmt::Pts(_)) as usize;
        ((if w.n_free { 0 } else { self.ln }) << 27
            | (self.mode as usize) << 25
            | f << 24
            | (self.c() - 1) << 19
            | self.t << 11
            | self.h << 6
            | (self.q - 1) << 2
            | self.kind as usize) as u64
    }
    /// -log2 of the query term and of the pin term at agreement a leaves (list size by counting, or the Johnson bound);
    /// the host row is pinned, so its list has one member.
    pub fn bits(&self, a: usize, fbits: usize) -> (f64, f64) {
        let (n, k) = (self.n(), ((1usize << self.ln) + self.c() - 1) / self.c());
        if self.kind == Kind::Exact {
            let r = if self.chk == Chk::One {
                ((1 << self.ln) - 1) as f64 / (n * self.c()) as f64
            } else {
                (k - 1) as f64 / n as f64
            };
            return (-(self.t as f64) * r.log2() + self.g as f64, 1e9);
        }
        let mut ll = lc(n, k) - lc(a, k);
        if a * a > n * (k - 1) {
            ll = ll.min(((n * (a - k + 1)) as f64 / (a * a - n * (k - 1)) as f64).log2().max(0.));
        }
        let ll = if self.kind == Kind::Canon { 2. * ll - 1. } else { ll };
        (
            -(self.t as f64) * ((a - 1) as f64 / n as f64).log2() + self.g as f64,
            (self.u * (fbits - self.ln)) as f64 - ll,
        )
    }
    fn key(&self) -> Option<Dg> {
        (self.mode == Mode::Bin).then_some(Z)
    }
}
/// Chain of compressions over d; with no key the first four words fill the key slot. Block c uses tweak t + (c << 40).
fn chain(t: u64, key: Option<Dg>, d: &[u64]) -> Dg {
    let g = |o: usize| d.get(o).copied().unwrap_or(0);
    let o = if key.is_some() { 0 } else { 4 };
    let mut s = key.unwrap_or(std::array::from_fn(|i| g(i)));
    for c in 0..((d.len().max(o + 1) - o) + 7) / 8 {
        s = h(t + ((c as u64) << 40), &s, &std::array::from_fn(|i| g(o + 8 * c + i)));
    }
    s
}
/// First nw words of chain(t + i, key, item i), 16 items at a time.
fn chains(t: u64, key: Option<Dg>, d: &[u64], tw: usize, nw: usize) -> Vec<u64> {
    let n = d.len() / tw;
    let mut out = vec![0u64; n * nw + 4];
    let o = if key.is_some() { 0 } else { 4 };
    for p in (0..n / 16 * 16).step_by(16) {
        unsafe {
            let src = d.as_ptr().add(p * tw);
            let ld = |o: usize, n: usize| {
                let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
                let mut m: [V; 16] = std::array::from_fn(|l| {
                    _mm512_maskz_loadu_epi64(mk, src.add(l * tw).wrapping_add(o) as *const i64)
                });
                transpose16(&mut m);
                m
            };
            let mut k: [V; 8] = match &key {
                Some(k) => bcast(k),
                None => {
                    let m = ld(0, 4);
                    std::array::from_fn(|i| m[i])
                }
            };
            let mut st = [_mm512_setzero_si512(); 16];
            for c in 0..((tw.max(o + 1) - o) + 7) / 8 {
                let (a, b) = tw16(t + ((c as u64) << 40) + p as u64);
                st = compress16(&k, &ld(o + 8 * c, tw - o - 8 * c), a, b);
                k = std::array::from_fn(|i| st[i]);
            }
            transpose16(&mut st);
            for l in 0..16 {
                _mm256_storeu_si256(out.as_mut_ptr().add((p + l) * nw) as *mut _, _mm512_castsi512_si256(st[l]));
            }
        }
    }
    for i in n / 16 * 16..n {
        out[i * nw..(i + 1) * nw].copy_from_slice(&chain(t + i as u64, key, &d[i * tw..(i + 1) * tw])[..nw]);
    }
    out.truncate(n * nw);
    out
}
fn flat(d: &[Dg]) -> &[u64] {
    unsafe { std::slice::from_raw_parts(d.as_ptr() as *const u64, 4 * d.len()) }
}
const LEAF: u64 = tweak(9, 0, 0);
const fn node(l: usize) -> u64 {
    tweak(10, (l as u64) << 6, 0)
}
#[derive(Clone)]
pub struct U<F> {
    pub word: Vec<F>,
    lv: Vec<Vec<u64>>,
    pub root: Dg,
}
/// The honest word of f (f.len() a power of two).
pub fn word<F: Fld>(p: &Lp, f: &[F]) -> Vec<F> {
    let (c, n) = (p.c(), p.n());
    let (w, pts) = match p.fmt {
        Fmt::Inter(_) => (c, n),
        Fmt::Pts(_) => (1, n << lg(c)),
    };
    let k = f.len() / w;
    let t: Vec<F> = (0..f.len()).map(|i| f[i % w * k + i / w]).collect();
    let mut o = Vec::with_capacity(pts * w + f.len());
    for x in (0..pts).step_by(k) {
        o.extend(&t);
        ntt(&mut o[x * w..], lg(k), x as u64);
    }
    if w == 1 && !c.is_power_of_two() {
        let st = 1 << lg(c);
        for i in 0..n {
            o.copy_within(i * st..i * st + c, i * c);
        }
    }
    o.truncate(n * c);
    o
}
impl<F: Fld> U<F> {
    pub fn new(p: &Lp, w: &Weak, word: Vec<F>) -> Self {
        let (nw, k) = (4, p.key());
        let mut lv = vec![chains(LEAF, k, flat(&F::words(&word)), 4 * p.c(), nw)];
        for l in 0..p.h {
            let n = chains(node(l), k, &lv[l], p.ar() * nw, nw);
            lv.push(n);
        }
        U { root: chain(tweak(11, 0, p.pack(w)), k, &lv[p.h]), word, lv }
    }
    pub fn exact(p: &Lp, w: &Weak, f: &[F]) -> Self {
        assert!(f.len() == 1 << p.ln);
        Self::new(p, w, word(p, f))
    }
    fn open(&self, p: &Lp, xs: &[(usize, usize)], tr: &mut Tr) {
        let (nw, a) = (4, p.ar());
        let mut o = vec![];
        for &(i, _) in xs {
            tr.pf.extend(F::words(&self.word[i * p.c()..(i + 1) * p.c()]).iter());
            let mut i = i;
            for l in 0..=p.h {
                let a = if l == p.h { p.q } else { a };
                for e in i / a * a..(i / a + 1) * a {
                    if e != i {
                        o.extend(&self.lv[l][e * nw..(e + 1) * nw]);
                    }
                }
                i /= a;
            }
        }
        tr.pf.extend(o.chunks(4).map(|c| <Dg>::try_from(c).unwrap()));
    }
}
fn opened<F: Fld>(p: &Lp, w: &Weak, root: &Dg, xs: &[(usize, usize)], tr: &mut Tr) -> Res<Vec<Vec<F>>> {
    let (nw, a) = (4, p.ar());
    let k = p.key();
    let v = xs.iter().map(|_| (0..p.c()).map(|_| tr.hintf()).collect()).collect::<Res<Vec<Vec<F>>>>()?;
    let ns = xs.len() * (p.h * (a - 1) + p.q - 1) * nw;
    let sib = (0..(ns + 3) / 4).map(|_| tr.hint()).collect::<Res<Vec<Dg>>>()?;
    let mut it = flat(&sib).chunks(nw);
    let mut top = vec![];
    for (j, &(i, _)) in xs.iter().enumerate() {
        let mut cur = chain(LEAF + i as u64, k, flat(&F::words(&v[j])));
        let mut i = i;
        for l in 0..=p.h {
            let a = if l == p.h { p.q } else { a };
            let b: Vec<u64> = (0..a)
                .flat_map(|e| if e == i % a { cur[..nw].to_vec() } else { it.next().unwrap().to_vec() })
                .collect();
            i /= a;
            if l < p.h {
                cur = chain(node(l) + i as u64, k, &b)
            } else if j < p.t {
                top.extend(b)
            } else {
                need(top[i * b.len()..(i + 1) * b.len()] == b, "path")?
            }
        }
    }
    need(chain(tweak(11, 0, p.pack(w)), k, &top) == *root, "root")?;
    Ok(v)
}
/// Pin points, two per compression (full 64-byte output block).
pub fn pin_points<F: Fld>(p: &Lp, w: &Weak, root: &Dg, sigma: &Dg) -> Vec<F> {
    let m: [u8; 64] = unsafe { std::mem::transmute([if w.z_no_root { Z } else { *root }, Z]) };
    let mut o = blake3::Hasher::new_keyed(&unsafe { std::mem::transmute(*sigma) }).update(&m).finalize_xof();
    o.set_position(64 * tweak(12, 0, 0));
    tick(0, (p.u as u64 + 1) / 2);
    (0..p.u)
        .map(|_| {
            let mut b = [0u8; 32];
            o.fill(&mut b);
            F::from_w(unsafe { std::mem::transmute(b) })
        })
        .collect()
}
pub fn digest<F: Fld>(p: &Lp, root: &Dg, sigma: &Dg, y: &[F]) -> Dg {
    if p.kind == Kind::Exact {
        return *root;
    }
    let mut d = vec![*root];
    if p.kind == Kind::Stored {
        d.push(*sigma);
    }
    d.extend(F::words(y).iter());
    chain(tweak(13, 0, (p.u << 2 | p.kind as usize) as u64), p.key(), flat(&d))
}
/// What a loader holds besides the tree.
#[derive(Clone)]
pub struct Obj<F> {
    pub u: U<F>,
    pub sigma: Dg,
    pub y: Vec<F>,
}
impl<F: Fld> Obj<F> {
    pub fn d(&self, p: &Lp) -> Dg {
        digest(p, &self.u.root, &self.sigma, &self.y)
    }
    pub fn pinned(p: &Lp, w: &Weak, u: U<F>, sigma: Dg, f: &[F]) -> Self {
        let y = pin_points(p, w, &u.root, &sigma)
            .iter()
            .map(|z| F::dot(f, &tensor(&some(&spt(*z, lg(f.len()))), F::ONE)))
            .collect();
        Obj { u, sigma, y }
    }
}
/// (leaf, symbol) per query; 12 more bits when the stratum size is not a power of two.
fn draw(p: &Lp, w: &Weak, tr: &mut Tr, prover: bool) -> Res<Vec<(usize, usize)>> {
    let c = if p.chk == Chk::One { p.c() } else { 1 };
    let m = p.s() * c;
    let b = lg(m) + if m.is_power_of_two() || w.biased { 0 } else { 12 };
    Ok(tr.points(p.g, prover, &[(p.t + w.extra_q, b)])?[0]
        .iter()
        .enumerate()
        .map(|(j, &x)| {
            let x = if w.biased { x as usize % m } else { (x as usize * m) >> b };
            (j % p.t * p.s() + x / c, x % c)
        })
        .collect())
}
fn sel<F: Fld>(e: usize, n: usize) -> Pt<F> {
    (0..n).map(|b| if e >> b & 1 == 1 { None } else { Some(F::ZERO) }).collect()
}
fn bound(p: &Lp, nd: usize, lk: usize) -> usize {
    (p.ln + lg(nd)).min(lk)
}
fn pows<F: Fld>(g: F, n: usize) -> Vec<F> {
    let mut v = vec![F::ONE, g];
    for i in 2..=n {
        v.push(v[i - 1] * g);
    }
    v
}
#[derive(Clone, Debug)]
pub struct Acc<F> {
    pub root: Dg,
    pub rho: Vec<F>,
    pub v: F,
}
/// Transcript state after the host's pin (the seed of a stored handle).
pub fn start<F: Fld>(w: &Weak, ds: &[Dg], root: &Dg, g: &[F]) -> (Tr, F) {
    let mut tr = Tr::new([77, ds.len() as u64, 0, 0], vec![]);
    if !w.no_abs {
        for d in ds {
            tr.abs(*d);
        }
    }
    tr.send(*root);
    let z: F = tr.cf();
    if !w.no_pin {
        tr.sendf(&[eval(g, z)]);
    }
    (tr, z)
}
/// Host with one row. pick may swap the row after the positions (attacks). A Store takes one object whose sigma and y
/// are sent as given.
pub fn prove<F: Fld>(
    p: &Lp,
    w: &Weak,
    role: Role,
    os: &[&Obj<F>],
    root: &Dg,
    g0: &[F],
    pick: &mut dyn FnMut(&[(usize, usize)]) -> Option<Vec<F>>,
) -> Tr {
    let ds: Vec<Dg> = if role == Role::Load { os.iter().map(|o| o.d(p)).collect() } else { vec![] };
    let (mut tr, zeta) = start(w, &ds, root, g0);
    let (lk, mut zs, mut xs) = (lg(g0.len()), vec![], vec![]);
    if role != Role::Host && p.kind != Kind::Exact {
        let o = os[0];
        if role == Role::Store {
            tr.chal();
        }
        tr.pf.push(o.u.root);
        if role == Role::Load && p.kind == Kind::Stored {
            tr.pf.push(o.sigma);
        }
        tr.pf.extend(F::words(&o.y).iter());
        zs = pin_points(p, w, &o.u.root, &o.sigma);
        if role == Role::Store {
            tr.abs(o.d(p));
        }
    }
    if role == Role::Load {
        xs = draw(p, w, &mut tr, true).unwrap();
        for o in os {
            o.u.open(p, &xs, &mut tr);
        }
    }
    let mut f = pick(&xs).unwrap_or(g0.to_vec());
    let g: F = tr.cf();
    let gp = pows(g, p.c().max(2));
    let big = gp[p.c().max(2)];
    let mut wt = vec![F::ZERO; 1 << lk];
    let add = |wt: &mut [F], t: &[F]| {
        for (x, y) in wt.iter_mut().zip(t) {
            *x += *y;
        }
    };
    if !w.no_pin {
        let (s, b) = (some(&spt(zeta, lk)), bound(p, os.len(), lk));
        add(&mut wt, &tensor(&s, F::ONE));
        if role != Role::Host && !w.no_deg && b < lk {
            add(&mut wt, &tensor(&s[..b], g));
        }
    }
    let mut c = F::ONE;
    for z in zs {
        c = c * big;
        add(&mut wt, &tensor(&some(&spt(z, lk)), c));
    }
    let cs: Vec<F> = xs
        .iter()
        .map(|_| {
            c = c * big;
            c
        })
        .collect();
    let whole = p.chk == Chk::Whole;
    match p.fmt {
        _ if xs.is_empty() => {}
        Fmt::Pts(n) => {
            dom_weights(
                &mut xs
                    .iter()
                    .zip(&cs)
                    .flat_map(|(&(i, e), &c)| {
                        if whole { (0..n).map(|e| (p.pt(i, e), c * gp[e])).collect() } else { vec![(p.pt(i, e), c)] }
                    })
                    .collect(),
                &mut wt,
            )
        }
        Fmt::Inter(lm) => {
            let k = 1 << (p.ln - lm);
            if whole {
                let mut t = vec![F::ZERO; k];
                dom_weights(&mut xs.iter().zip(&cs).map(|(x, c)| (x.0 as u64, *c)).collect(), &mut t);
                for e in 0..1 << lm {
                    for (x, y) in wt[e * k..].iter_mut().zip(&t) {
                        *x += *y * gp[e];
                    }
                }
            } else {
                for (&(i, e), &c) in xs.iter().zip(&cs) {
                    dom_weights(&mut vec![(i as u64, c)], &mut wt[e * k..(e + 1) * k]);
                }
            }
        }
    }
    while f.len() > 1 {
        tr.sendf(&round(&f, &wt));
        let r = tr.cf();
        fold(&mut f, r);
        foldw(&mut wt, r);
    }
    tr
}
/// Returns the deferred claim on the host row (to be consumed) and, for a Store, the digest.
pub fn verify<F: Fld>(p: &Lp, w: &Weak, role: Role, ds: &[Dg], lk: usize, pf: Vec<Dg>) -> Res<(Acc<F>, Dg, Tr)> {
    let exact = p.kind == Kind::Exact;
    let pts = matches!(p.fmt, Fmt::Pts(_));
    let whole = p.chk == Chk::Whole;
    need(w.any_chk || whole || (p.chk == Chk::One && exact && pts), "leaf check")?;
    need(role != Role::Store || p.kind == Kind::Stored || w.free_store, "store")?;
    need(p.ln <= lk && (ds.len() < 2 || exact && pts && (w.any_prod || p.ln + lg(ds.len()) <= lk)), "sizes")?;
    let mut tr = Tr::new([77, ds.len() as u64, 0, 0], pf);
    if !w.no_abs {
        for d in ds {
            tr.abs(*d);
        }
    }
    let root = tr.recv()?;
    let zeta: F = tr.cf();
    let pin: F = if w.no_pin { F::ZERO } else { tr.recvf(1)?[0] };
    let (mut zs, mut vals, mut xs, mut out, mut rts) = (vec![], vec![], vec![], Z, ds.to_vec());
    if role != Role::Host && !exact {
        let st = if role == Role::Store { tr.chal() } else { Z };
        let rt = tr.hint()?;
        let sg = if p.kind == Kind::Canon {
            Z
        } else if role == Role::Store {
            st
        } else {
            tr.hint()?
        };
        vals = (0..p.u).map(|_| tr.hintf()).collect::<Res<Vec<F>>>()?;
        zs = pin_points::<F>(p, w, &rt, &sg);
        out = digest(p, &rt, &sg, &vals);
        if role == Role::Store {
            tr.abs(out)
        } else {
            need(out == ds[0], "digest")?;
            rts = vec![rt];
        }
    }
    let mut lv: Vec<Vec<F>> = vec![];
    if role == Role::Load {
        xs = draw(p, w, &mut tr, false)?;
        for rt in &rts {
            let mut o = opened::<F>(p, w, rt, &xs, &mut tr)?;
            if !whole {
                o = o.iter().zip(&xs).map(|(v, x)| vec![v[x.1]]).collect();
            }
            lv = if lv.is_empty() {
                o
            } else {
                lv.iter().zip(o).map(|(a, b)| a.iter().zip(b).map(|(x, y)| *x * y).collect()).collect()
            };
        }
    }
    let g: F = tr.cf();
    let gp = pows(g, p.c().max(2));
    let big = gp[p.c().max(2)];
    let b = bound(p, ds.len(), lk);
    let zc = role != Role::Host && !w.no_deg && !w.no_pin && b < lk;
    vals.extend(lv.iter().map(|v| v[0] + F::dot(&v[1..], &gp[1..])));
    let horner = |v: &mut dyn Iterator<Item = F>, s: F| v.fold(s, |s, x| big * (s + x));
    let mut claim = horner(&mut vals.into_iter().rev(), F::ZERO) + if zc { pin * (g + F::ONE) } else { pin };
    let mut r = vec![F::ZERO; lk];
    for i in (0..lk).rev() {
        let m = tr.recvf(2)?;
        r[i] = tr.cf();
        claim = next(claim, &m, r[i]);
    }
    let wq = match p.fmt {
        _ if xs.is_empty() => F::ZERO,
        Fmt::Pts(n) => {
            let j = lg(n);
            horner(
                &mut xs.iter().rev().map(|&(i, e)| {
                    if !whole {
                        wfold(&dpt(p.pt(i, e), lk), &r, None)
                    } else {
                        wfold(
                            &dpt(i as u64, lk - j),
                            &r[j..],
                            Some((0..n).fold(F::ZERO, |s, e| {
                                s + wfold(&dpt(p.pt(i, e), j), &r, Some(gp[e]).filter(|_| e > 0))
                            })),
                        )
                    }
                }),
                F::ZERO,
            )
        }
        Fmt::Inter(lm) => {
            let lo = p.ln - lm;
            let mut up = sel(0, lk - lo);
            if whole {
                for b in 0..lm {
                    up[b] = Some(gp[1 << b]);
                }
            } else {
                for b in 0..lm {
                    up[b] = None;
                }
            }
            wfold(
                &up,
                &r[lo..],
                Some(horner(
                    &mut xs.iter().rev().map(|&(i, e)| {
                        wfold(
                            &dpt(i as u64, lo),
                            &r,
                            if whole { None } else { Some(wfold(&sel(e, lm), &r[lo..], None)) },
                        )
                    }),
                    F::ZERO,
                )),
            )
        }
    };
    let mut wt = horner(&mut zs.iter().rev().map(|z| wfold(&some(&spt(*z, lk)), &r, None)), wq);
    if !w.no_pin {
        let s = some(&spt(zeta, lk));
        wt += if zc {
            wfold(&s[..b], &r, Some(wfold(&s[b..], &r[b..], None) + wfold(&sel(0, lk - b), &r[b..], Some(g))))
        } else {
            wfold(&s, &r, None)
        };
    }
    need(wt != F::ZERO, "zero weight")?;
    Ok((Acc { root, rho: r, v: claim * wt.inv() }, out, tr))
}
/// The relation the deferred claim is in: g is a list member of the host word and meets the claim.
pub fn racc<F: Fld>(a: &Acc<F>, hw: &[F], cd: Code, g: &[F]) -> bool {
    mle(g, &a.rho) == a.v
        && encode(&[g], cd.b).iter().zip(hw).filter(|(x, y)| x == y).count() as f64 >= alpha(cd.b) * hw.len() as f64
}
/// Consumes the deferred claim with the closing tail.
pub fn close_prove<F: Fld>(a: &Acc<F>, tr: &mut Tr, com: &Com<F>, cd: Code, tl: &Tail) {
    tail_prove(tr, com, cd, &[(F::ONE, some(&a.rho))], tl)
}
pub fn close_verify<F: Fld>(a: &Acc<F>, tr: &mut Tr, cd: Code, tl: &Tail) -> Res<()> {
    tail_verify(tr, a.root, 1, cd, &[(F::ONE, some(&a.rho))], a.v, tl)?;
    tr.done()
}
