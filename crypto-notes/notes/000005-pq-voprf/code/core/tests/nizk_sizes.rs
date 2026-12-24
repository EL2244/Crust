//! Vectors of known size are allocated once, at that size, since a growing one leaves a copy of its contents in freed memory.
mod common;
use common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use sylvanite_core::nizk::*;
use sylvanite_core::nizk_a::*;
use sylvanite_core::nizk_b::*;
use sylvanite_core::nizk_decs::*;
use sylvanite_core::nizk_pk::*;
use sylvanite_core::nizk_proj::*;
use sylvanite_core::nizk_stmt::*;
use sylvanite_core::nizk_vec::*;
use sylvanite_core::ntt::Ntt;
use sylvanite_core::zq::Zq;

thread_local!(static GROWN: Cell<usize> = const { Cell::new(0) });
struct Counting;
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        GROWN.set(GROWN.get() + 1);
        unsafe { System.realloc(p, l, n) }
    }
}
#[global_allocator]
static A: Counting = Counting;

/// Checks that f grows a vector at most that many times and that its result has no spare room.
#[track_caller]
fn exact<T>(grown: usize, f: impl FnOnce() -> Vec<T>) -> Vec<T> {
    let before = GROWN.get();
    let v = f();
    assert!(GROWN.get() - before <= grown);
    assert_eq!(v.capacity(), v.len());
    v
}

#[track_caller]
fn full<T>(v: &[Vec<T>]) {
    assert!(v.iter().all(|x| x.capacity() == x.len()));
}

#[test]
fn client_proof() {
    for s in [V192T, B192] {
        let (e, mut r) = (env(&s), Rng::new(1));
        let pk = Pk::random(&e, &mut r);
        let c = client(&e, &pk, &mut r);
        let (z, t, p, sh) = (&e.z, &e.t, &c.p, &c.p.shape);
        full(&exact(0, || key_matrix(z, sh, &pk.stmt(&e), &e.th)));
        full(&exact(0, || ntt_many(z, t, &c.w, sh.deg, 3, false)));
        exact(0, || intt_many(z, t, &c.w, sh.deg, 3, false));
        // A copy's working vectors grow once, plus once more for the tag rows.
        let tagged = (sh.nx > 0) as usize;
        let mw = exact(sh.copies * (1 + tagged), || forward(z, t, sh, &c.key, &c.hh, &e.th, &c.w));
        exact(sh.copies * (1 + tagged), || adjoint(z, t, sh, &c.key, &c.hh, &e.th, &mw));
        let (h, st) = (r.digest(), Stmt { x0: c.hh.clone(), x1: e.th.clone(), ct: mw });
        let (r1, r2, gam) = (expand_r(&p.decs, &h, 0, &p.p1), expand_r(&p.decs, &h, 1, &p.p2), batching(z, p, &h).unwrap());
        exact(0, || project(z, &p.p2, &r2, &st.ct));
        exact(0, || transposed(z, &p.p2, &r2, &gam, 0));
        let g = exact(0, || pull_back(z, p, &r1, &r2, &gam));
        exact(0, || target(z, p, &st.ct, &g, &gam, &c.y));
        let (a, sl) = (form(z, t, p, &c.key, &st, &g, &gam), exact(0, || slots(p.mu, p.m)));
        assert_eq!(a.capacity(), p.e);
        exact(0, || cube_a(p, &sl, &a));
        let eq = eq_table(z, p, &cut(&c.w, 0, p.mu as usize, p.e));
        assert_eq!(v_matrix(z, p, &eq, &sl).capacity(), p.e);
        exact(0, || kmat(z, &p.ext, &c.w[..p.e]));
        exact(0, || kacc_finish(z, p.e, p.beta, &kacc_new(p.e, 20)));
        exact(0, || kacc_new(p.e, 20));
        let rows = exact(0, || cut(&c.w, 0, p.decs.nr + p.decs.eta, 8));
        exact(0, || dots(z, &rows, 6, &c.w));
        exact(0, || open_columns(z, &p.decs, &rows, &[1, 2, 3]));
    }
}

#[test]
fn key_proof() {
    let (e, mut r) = (env(&P192T), Rng::new(2));
    let (z, p, pk) = (&e.z, params_pk(&e.s, &e.z, &COS_T), Pk::random(&e, &mut r));
    let (d, h) = (&p.b.decs, r.digest());
    full(&p.b.quad);
    let rows = rows_b(z, &p.b, &r.fs(z, p.b.m * p.b.k), &r.fs(z, coins_b(&p.b)));
    exact(0, || degree_test(z, d, &gamma_rows(z, d, &h).unwrap(), &rows));
    let (co, ts) = pk_forms(z, &e.t, &p, &pk.stmt(&e), &h, &expand_r(d, &h, 0, &p.guard), &r.fs(z, p.guard.rows)).unwrap();
    assert_eq!((co.capacity(), ts.capacity()), (p.b.rho, p.b.rho));
    assert_eq!(q_polys(z, &p.b, &rows, &co).capacity(), p.b.rho * p.b.dq1);
}

#[test]
fn more_copies_than_rank() {
    let (z, s) = (Zq::new(V192.q), Shape { deg: 8, copies: 3, n: 1, m: 1, nb: 2, nx: 1 });
    let (t, key, x) = (Ntt::new(&z, 3, z.pow(3, (z.q - 1) >> 4)), vec![vec![vec![1; 8]; 3]; 2], [1; 72]);
    exact(6, || forward(&z, &t, &s, &key, &x[..8], &x[..8], &x));
    exact(6, || adjoint(&z, &t, &s, &key, &x[..8], &x[..8], &x));
}
