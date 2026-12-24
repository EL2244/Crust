//! The parts of the two proofs, each at the edges of what it accepts.
mod common;
use common::*;
use sylvanite_core::ext::Ext;
use sylvanite_core::nizk::*;
use sylvanite_core::nizk_a::*;
use sylvanite_core::nizk_b::*;
use sylvanite_core::nizk_decs::*;
use sylvanite_core::nizk_pk::*;
use sylvanite_core::nizk_proj::*;
use sylvanite_core::nizk_stmt::*;
use sylvanite_core::nizk_vec::*;
use sylvanite_core::ntt::{Ntt, roots};
use sylvanite_core::pack::{packed_words, unpack};
use sylvanite_core::params::HW;
use sylvanite_core::tags::{N_CHAL, SYS_CLIENT};
use sylvanite_core::zq::Zq;

fn proj(off: usize, rows: usize, cols: usize) -> Proj {
    Proj { rows, cols, zb: 10, zsq: 1 << 16, segs: vec![Seg { off, len: cols, weight: 1 }] }
}

/// A client proof with no witness rows, one round and all 16 leaves opened.
fn least(z: &Zq, e: usize) -> ParamsA {
    let decs = Decs { suite: 0, sys: SYS_CLIENT, psi: z.pow(3, (z.q - 1) >> 5), logn: 4, lc: 2, d1: 4, nopen: e, nr: 2 * e, eta: 1, ell: 16, grind: 0 };
    let shape = Shape { deg: 2, copies: 0, n: 0, m: 0, nb: 0, nx: 0 };
    ParamsA { decs, k: 2, m: 0, mu: 1, e, beta: 3, ext: Ext::new(z, e, 3), nw: 0, ne: 24, p1: proj(0, 8, 8), p2: proj(8, 16, 16), shape }
}

#[test]
fn same_compares_every_entry() {
    assert!(same(&[1, 2, 3], &[1, 2, 3]));
    for b in [[0, 2, 3], [1, 0, 3], [1, 2, 0], [0, 3, 3]] {
        assert!(!same(&[1, 2, 3], &b));
    }
}

#[test]
fn vectors_over_the_extension() {
    let z = Zq::new(V192.q);
    let mr = kmat(&z, &Ext::new(&z, 2, 3), &[5, 7]);
    assert!(kv_fold(&z, &mr, &[], &[], 2).is_empty());
    assert_eq!(kv_fold(&z, &mr, &[vec![1, 2]], &[], 2), [[1, 2], [0, 0]]);
    assert_eq!(kv_fold(&z, &mr, &[], &[vec![1, 2]], 2), [[5, 10], [7, 14]]);
    assert_eq!(kacc_new(3, 4).len(), 5);
    assert_eq!(dots(&z, &[vec![1, 2], vec![3]], 2, &[10, 100, 1000]), [210, 30]);
}

#[test]
fn norm_test_at_its_bounds() {
    for bound in [0, 1, 6, 7, 1 << 100] {
        assert_eq!((exceeds(bound, bound), exceeds(bound + 1, bound)), (0, 1));
    }
    assert_eq!(exceeds((1 << 120) - 1, u128::MAX), 0);
    // Entries are shifted by 8. The first value too large for four bits is 16.
    for u in [[11, 8, 8], [8, 5, 8], [8, 8, 11], [10, 6, 9]] {
        assert!(z_ok(4, 9, &u) && !z_ok(4, 8, &u));
    }
    assert!(z_ok(4, 1000, &[15, 0, 15]));
    for u in [[16, 8, 8], [8, 16, 8], [8, 8, 16], [16, 16, 8]] {
        assert!(!z_ok(4, 1000, &u) && !z_ok(4, 0, &u));
    }
    let (z, y) = (Zq::new(V192.q), [3, 0, 0, 0, 0, 0, 0, 0]);
    let p = |zsq| Proj { zsq, ..proj(0, 8, 8) };
    assert!(masked(&z, &p(9), &[0; 2], &[0; 8], &y).is_some() && masked(&z, &p(8), &[0; 2], &[0; 8], &y).is_none());
}

#[test]
fn transposed_is_the_adjoint_of_project() {
    let (z, p, mut r) = (Zq::new(V192.q), proj(0, 16, 64), Rng::new(1));
    let m = expand_r(&least(&z, 1).decs, &r.digest(), 0, &p);
    assert_eq!(m.len(), 16 * 64 * 2 / 64, "two bits an entry");
    let x = r.fs(&z, 64);
    for planes in 1..=8 {
        let gam: Vec<_> = (0..planes).map(|_| r.fs(&z, 16)).collect();
        assert_eq!(dots(&z, &transposed(&z, &p, &m, &gam, 0), planes, &x), dots(&z, &gam, planes, &project(&z, &p, &m, &x)));
    }
}

#[test]
fn adjoint_with_tags_and_copies() {
    let (z, mut r) = (Zq::new(V192.q), Rng::new(2));
    let (t, s) = (Ntt::new(&z, 3, z.pow(3, (z.q - 1) >> 4)), Shape { deg: 8, copies: 3, n: 2, m: 1, nb: 2, nx: 1 });
    let key: Vec<Vec<_>> = (0..3).map(|_| (0..4).map(|_| r.fs(&z, 8)).collect()).collect();
    let (x0, x1, w, g) = (r.fs(&z, 8), r.fs(&z, 8), r.fs(&z, 96), r.fs(&z, 96));
    assert_eq!(z.dot(&adjoint(&z, &t, &s, &key, &x0, &x1, &g), &w), z.dot(&g, &forward(&z, &t, &s, &key, &x0, &x1, &w)));
}

/// On a true statement with 24 committed and 16 derived values, the batched form equals the target.
#[test]
fn batched_claim_holds() {
    let (z, mut r) = (Zq::new(V192.q), Rng::new(5));
    let (t, shape) = (Ntt::new(&z, 3, z.pow(3, (z.q - 1) >> 4)), Shape { deg: 8, copies: 1, n: 1, m: 1, nb: 2, nx: 0 });
    let p = ParamsA { k: 8, m: 6, nw: 24, ne: 16, p1: proj(0, 8, 32), p2: proj(24, 16, 16), shape, ..least(&z, 2) };
    let key: Vec<Vec<_>> = (0..2).map(|_| (0..3).map(|_| r.fs(&z, 8)).collect()).collect();
    let (st, w, y, h) = (Stmt { x0: vec![], x1: vec![], ct: r.fs(&z, 16) }, r.fs(&z, 24), r.fs(&z, 24), r.digest());
    let s = [w.clone(), vsub(&z, &st.ct, &forward(&z, &t, &shape, &key, &[], &[], &w))].concat();
    let (r1, r2, gam) = (expand_r(&p.decs, &h, 0, &p.p1), expand_r(&p.decs, &h, 1, &p.p2), batching(&z, &p, &h).unwrap());
    let zv = vadd(&z, &[project(&z, &p.p1, &r1, &s[..32]), project(&z, &p.p2, &r2, &s[24..])].concat(), &y);
    let g = pull_back(&z, &p, &r1, &r2, &gam);
    assert_eq!(dots(&z, &form(&z, &t, &p, &key, &st, &g, &gam), 2, &[w, y].concat()), target(&z, &p, &st.ct, &g, &gam, &zv));
}

#[test]
fn cube_points() {
    assert_eq!((slots(2, 9), slots(3, 9), slots(3, 1)), (vec![], vec![1, 6], vec![1]));
    let z = Zq::new(V192.q);
    assert_eq!(cube_a(&least(&z, 2), &[], &[]), [[[1, 0]], [[0, 1]]]);
}

/// Over F_3 every challenge occurs.
#[test]
fn challenges_are_neither_zero_nor_one() {
    let z = Zq::new(3);
    let (p, mut seen) = (least(&z, 4), std::collections::BTreeSet::new());
    for round in 0..2000 {
        let r = uniform_vec(&z, dtag(&p.decs, N_CHAL, round), &[1; HW], 4).unwrap();
        let refused = r == [0, 0, 0, 0] || r == [1, 0, 0, 0];
        assert_eq!(challenge(&z, &p, round, &[1; HW]), (!refused).then(|| r.clone()));
        seen.insert(r);
    }
    assert_eq!(seen.len(), 81);
}

#[test]
fn provers_use_every_coin() {
    for (_, s) in suites() {
        let z = Zq::new(s.q);
        let (a, b) = (params_a(&s, &z), params_pk(&s, &z, &COS_T).b);
        let count = |n: usize| (0..n as u64).collect::<Vec<_>>();
        let last = |rows: Vec<Vec<u64>>| *rows.last().unwrap().last().unwrap() as usize + 1;
        assert_eq!(last(rows_a(&z, &a, &[], &[], &count(coins_a(&a)))), coins_a(&a));
        assert_eq!(last(rows_b(&z, &b, &vec![0; b.m * b.k], &count(coins_b(&b)))), coins_b(&b));
    }
}

/// The coins put q - 1 into C, the sumcheck message, V and the opened columns.
#[test]
fn client_proof_with_the_largest_values() {
    let z = Zq::new(V192.q);
    let (p, t, top) = (least(&z, 2), Ntt::new(&z, 1, z.pow(3, (z.q - 1) >> 2)), z.q - 1);
    let coins = [[5, 1, top, 0], [top, 0, 0, 0], [0, 6, top, 0], [0, 7, 0, 0], [8, 9, 10, top]].concat();
    let st = Stmt { x0: vec![], x1: vec![], ct: (0..24).map(|i| i % 3).collect() };
    let rt = roots(&z, 4, p.decs.psi);
    let (h0, pf) = (0..50).find_map(|i| Some(([i; HW], prove_a(&z, &t, &rt, &p, &[], &st, &[i; HW], &[], &st.ct, &[0; 24], &coins)?))).unwrap();
    let l = layout(&z, &p);
    for (at, n) in [(HW, 4), (l.s, 4), (l.v, 8), (l.nonce + 1, 32)] {
        assert!(unpack(z.bits, n, z.q, &pf, at).unwrap().contains(&top));
    }
    assert_eq!(pf.len(), l.sibs);
    assert!(verify_a(&z, &t, &p, &[], &st, &h0, &pf));
    assert!(!verify_a(&z, &t, &p, &[], &st, &h0, &pf[..l.sibs - 1]));
}

#[test]
fn client_restarts_above_each_bound() {
    let (e, mut r) = (env(&small(P192T)), Rng::new(3));
    let (z, pk) = (&e.z, Pk::random(&e, &mut r));
    let norm = |v: Vec<u64>| v.iter().map(|&x| (z.centre(x) as i128).pow(2) as u128).sum::<u128>();
    let mut parities = [[false; 2]; 2];
    for _ in 0..200 {
        if parities == [[true; 2]; 2] {
            return;
        }
        let c = client(&e, &pk, &mut r);
        let (x0, x1) = (pointwise(z, &c.hh, &e.tinv), vscale(z, &e.tinv, z.q - 1));
        let ev = vsub(z, &offsets(z, &e.t, &c.p, &e.th, &c.u, &c.v), &forward(z, &e.t, &c.p.shape, &c.key, &x0, &x1, &c.w));
        let s = [&c.w[..], &ev].concat();
        let (n1, n2) = (norm(gather(z, &c.p.p1.segs, &s)), norm(gather(z, &c.p.p2.segs, &s)));
        let prove = |b1, b2| client_prove(z, &e.t, &c.p, &c.key, &e.th, &e.tinv, &c.hh, &c.h0(), &c.u, &c.v, &c.w, &c.y, b1, b2, &[1; HW]).is_some();
        if prove(u128::MAX, u128::MAX) {
            assert!(prove(n1, n2) && !prove(n1 - 1, n2) && !prove(n1, n2 - 1));
            parities[0][n1 as usize % 2] = true;
            parities[1][n2 as usize % 2] = true;
        }
    }
    panic!("too many restarts");
}

#[test]
fn key_parameters_follow_the_groups() {
    let z = Zq::new(V192.q);
    for (spectral, jg) in [([true, true, false], 383), ([true, false, true], 384), ([false, true, true], 385)] {
        let mut s = V192;
        s.pk.jg = jg;
        for (g, group) in s.pk.groups.iter_mut().enumerate() {
            group.spectral = spectral[g];
            group.bd = std::array::from_fn(|c| (1000 * g + c) as u32);
        }
        let p = params_pk(&s, &z, &COS_T);
        assert_eq!(p.bo, (p.nel * s.deg + s.deg + jg).next_multiple_of(s.pk.k));
        assert_eq!(p.nc, jg + s.deg - s.d + (s.n + s.m) * s.m * s.deg + 2 * s.deg + 3 + s.pk.rows * s.pk.k - p.bo);
        assert_eq!(p.guard.zsq, s.pk.tg2);
        let class = |i: usize| (i % s.d).min(s.d - 1 - i % s.d);
        let bd: Vec<Vec<_>> = (0..3).map(|g| (0..s.deg / 2).map(|i| (1000 * g + class(i)) as u64).collect()).collect();
        assert_eq!(p.bd, bd);
    }
}

/// With the zero key, the range tests see the bounds themselves.
#[test]
fn key_witness_fails_on_any_range_test() {
    let e = env(&P192T);
    let fits = |groups: &[usize], embeddings: &[usize]| {
        let mut p = params_pk(&e.s, &e.z, &COS_T);
        groups.iter().for_each(|&g| p.groups[g].f2 = 1 << p.groups[g].fb);
        embeddings.iter().for_each(|&i| p.bd[0][i] = 1 << p.groups[0].nb);
        let w = pk_witness(&e.z, &e.t, &p, &vec![vec![0; p.deg]; p.nel], &vec![0; p.guard.rows]);
        w.inspect(|w| assert_eq!(w.len(), p.b.m * p.b.k)).is_some()
    };
    assert!(fits(&[], &[]));
    for (g, i) in [(&[0][..], &[][..]), (&[1], &[]), (&[2], &[]), (&[1, 2], &[]), (&[], &[0]), (&[], &[127]), (&[], &[3, 4]), (&[0], &[5])] {
        assert!(!fits(g, i), "{g:?} {i:?}");
    }
}

#[test]
fn every_sum_is_checked() {
    let z = Zq::new(V192.q);
    let mut p = params_pk(&V192, &z, &COS_T).b;
    p.k = 256;
    let qs: Vec<Vec<u64>> = (0..p.rho).map(|j| (0..512).map(|i| if i == 256 { 1 } else { j as u64 + 2 }).collect()).collect();
    let t: Vec<u64> = (0..p.rho).map(|j| 256 * (j as u64 + 1)).collect();
    assert!(sums_ok(&z, &p, &qs, &t));
    for j in 0..p.rho {
        let mut t = t.clone();
        t[j] += 1;
        assert!(!sums_ok(&z, &p, &qs, &t));
    }
}

/// The coins make q - 1 the top coefficient of Q_0.
#[test]
fn key_proof_with_the_largest_value() {
    let (e, mut r) = (env(&small(P192T)), Rng::new(4));
    let (z, p, mut pk) = (&e.z, params_pk(&e.s, &e.z, &COS_T), Pk::random(&e, &mut r));
    let (x, _, _) = keygen(&e, &p, &mut pk, &mut r);
    let (d, rt, st) = (&p.b.decs, roots(z, p.b.decs.logn as usize, p.b.decs.psi), pk.stmt(&e));
    let mut coins = r.fs(z, coins_b(&p.b));
    (1..=p.b.m).for_each(|i| coins[i * (d.ell + 1) - 1] = 0);
    coins[p.b.m * (d.ell + 1) + 3 * d.d1 - 1] = z.q - 1;
    let prove = |y: Vec<u64>| prove_pk(z, &e.t, &rt, &p, &st, &pk.h0(), &to_ntt(&e, &x), &y, &coins);
    let pf = (0..50).find_map(|_| prove(guard_mask(&e, &p, &x, &mut r))).unwrap();
    let at = HW + packed_words(z.bits, d.eta * d.d1) + packed_words(p.guard.zb, p.guard.rows);
    assert_eq!(unpack(z.bits, p.b.rho * p.b.dq1, z.q, &pf, at).unwrap()[p.b.dq1 - 1], z.q - 1);
    assert!(verify_pk(z, &e.t, &p, &st, &pk.h0(), &pf));
}

#[test]
fn tree_has_two_nodes_a_leaf() {
    let z = Zq::new(V192.q);
    let d = least(&z, 1).decs;
    assert_eq!(commit(&z, &d, &roots(&z, 4, d.psi), &[vec![1, 2, 3]]).len(), 32);
}

/// The two rounds take all four entries of a row for their unit vectors.
#[test]
fn client_proof_with_the_shortest_rows() {
    let (z, mut r) = (Zq::new(V192.q), Rng::new(6));
    let (p, t) = (ParamsA { k: 4, mu: 2, ..least(&z, 2) }, Ntt::new(&z, 1, z.pow(3, (z.q - 1) >> 2)));
    let st = Stmt { x0: vec![], x1: vec![], ct: (0..24).map(|i| i % 3).collect() };
    let (rt, coins) = (roots(&z, 4, p.decs.psi), r.fs(&z, coins_a(&p)));
    let (h0, pf) = (0..50).find_map(|i| Some(([i; HW], prove_a(&z, &t, &rt, &p, &[], &st, &[i; HW], &[], &st.ct, &[0; 24], &coins)?))).unwrap();
    assert!(verify_a(&z, &t, &p, &[], &st, &h0, &pf));
}

/// Rows of two values, without blinding, under 16 leaves that are all opened.
#[test]
fn key_proof_without_siblings() {
    let mut s = small(P192T);
    (s.pk.rows, s.pk.k, s.pk.ell, s.pk.log_d) = (s.pk.rows * s.pk.k / 2, 2, 1, 4);
    let (e, mut r) = (env(&s), Rng::new(7));
    let (z, mut p, mut pk) = (&e.z, params_pk(&s, &e.z, &COS_T), Pk::random(&e, &mut r));
    let (x, _, _) = keygen(&e, &p, &mut pk, &mut r);
    p.b.decs.ell = 16;
    let (d, rt, st) = (&p.b.decs, roots(z, 4, p.b.decs.psi), pk.stmt(&e));
    let mut coins = r.fs(z, coins_b(&p.b));
    coins[..p.b.m * 17].fill(0);
    let pf = (0..50).find_map(|_| prove_pk(z, &e.t, &rt, &p, &st, &pk.h0(), &to_ntt(&e, &x), &guard_mask(&e, &p, &x, &mut r), &coins)).unwrap();
    let head = HW + packed_words(z.bits, d.eta * d.d1) + packed_words(p.guard.zb, p.guard.rows) + packed_words(z.bits, p.b.rho * p.b.dq1);
    assert_eq!(pf.len(), head + 1 + packed_words(z.bits, 16 * d.nopen));
    assert!(verify_pk(z, &e.t, &p, &st, &pk.h0(), &pf));
}

#[test]
fn wide_rows_of_the_key_proof() {
    let (z, mut s) = (Zq::new(V192.q), V192);
    s.pk.k = 256;
    assert_eq!(z.mul(params_pk(&s, &z, &COS_T).b.kinv, 256), 1);
}
