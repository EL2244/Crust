use reproof::{block::*, circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
fn sh(zk: bool, k0: usize) -> Shape {
    Shape {
        nb: 7,
        rows: 200 >> (8 - k0),
        lanes: 2,
        zk,
        ns: if zk && k0 == 6 { 7 } else { 0 },
        bin: (k0 + zk as usize) % 3,
        nfin: [29, 15][k0 - 5],
        lv: vec![
            Level { k: k0, d: 7, t: 20, g: 4 },
            Level { k: 2, d: 6, t: 11, g: 3 },
            Level { k: 3, d: 5, t: 9, g: 0 },
        ],
    }
}
fn circ(c: &mut Cx, s: u64) {
    let mut acc = c.digest(&[s, 2, 3, 4]);
    let z = c.ck(0);
    let mut tot = c.word(s);
    for i in 0..40u64 {
        let p = (acc[0].v() % 3) as usize;
        let e1 = c.bit(p == 1);
        let e2 = c.bit(p == 2);
        c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i));
        let nx = c.node(&t, &acc, &e1, &e2, [&[i, s, 1, 2], &[9, 9, s, i]]);
        if i % 8 == 0 {
            let l = c.less(&acc, &nx);
            tot = c.alu(&tot, &nx[1], &l).0;
        }
        acc = nx;
    }
    for p in 0..4 {
        let (b0, b1) = (c.bit(p & 1 == 1), c.bit(p & 2 == 2));
        let mut m = [s; 8];
        m[2 * p] = acc[0].v();
        m[2 * p + 1] = acc[1].v();
        let t = c.ck(tweak(T_APP, 1, 0, 0));
        acc = c
            .node4(&t, [In::New(1), In::New(2), In::Zero, In::Zero], &[acc[0].clone(), acc[1].clone()], &b0, &b1, &m)
            .1;
    }
    let a = Fv::pack(&acc);
    let b = c.mul(&a, &a);
    let q = c.div(&b, &a);
    let u = c.dot([(&a, &b), (&q, &b), (&q, &q)], &a);
    c.eq(&u, &a.add(&b));
    for i in 0..4 {
        c.public(1 + i, &acc[i]);
    }
    c.public(5, &tot);
}
fn setup(s: &Shape) -> Circuit {
    let mut c = Cx::new(Mode::Setup, s);
    circ(&mut c, 1);
    assert!(c.ok);
    c.finish().1.unwrap()
}
fn wit(s: &Shape, x: u64) -> Witness {
    let mut c = Cx::new(Mode::Witness, s);
    circ(&mut c, x);
    c.finish().0
}
#[test]
fn hash_is_keyed_blake3_xof() {
    let k: Dg = [1, 2, 3, 1 << 60];
    let m = [5u64, 6, 7, 8, 9, 10, 11, !0];
    let t = tweak(T_APP, 3, 9, 77);
    let kb: [u8; 32] = unsafe { std::mem::transmute(k) };
    let mb: [u8; 64] = unsafe { std::mem::transmute(m) };
    let mut x = blake3::Hasher::new_keyed(&kb).update(&mb).finalize_xof();
    x.set_position(64 * t);
    let mut o = [0u8; 32];
    x.fill(&mut o);
    assert_eq!(unsafe { std::mem::transmute::<_, Dg>(o) }, h(t, &k, &m));
}
#[test]
fn field_laws() {
    let v = prg(&[1; 4], 0, 9);
    let (a, b, c) = (F([v[0], v[1], v[2]]), F([v[3], v[4], v[5]]), F([v[6], v[7], v[8]]));
    assert_eq!(a * (b + c), a * b + a * c);
    assert_eq!((a * b) * c, a * (b * c));
    assert_eq!(a * a.inv(), F::ONE);
    assert_eq!(a.frob(192), a);
    assert_ne!(a.frob(64), a);
    assert_ne!(a.frob(96), a);
    assert_eq!(F::Y * F::Y2, F::Y + F::ONE);
    assert_eq!(kmul(1 << 63, 2), 0x1b);
    assert_ne!(F::k(2).frob(32), F::k(2));
}
#[test]
fn block_matrices_match_and_pin_sampled_bits() {
    let mut z = prg(&[7; 4], 0, 200);
    z[J_LF] = z[J_LF] & 0xff_0000_00ff | 25 << CTL;
    for w in 0..4 {
        z[J_CUR + w] = z[J_M + w];
    }
    trace(&mut z, &mut [0; RW], &mut [0; RW]);
    assert!(check(&z));
    assert_eq!(
        &z[J_OUT..J_OUT + 4],
        &compress(
            &z[J_K..J_K + 4].try_into().unwrap(),
            &z[J_M..J_M + 8].try_into().unwrap(),
            z[J_T],
            z[J_LF] & !(127 << CTL)
        )
    );
    for j in (0..J_LF).chain(J_M..J_X).chain(J_C..J_AUX) {
        for i in (j % 7..64).step_by(7) {
            z[j] ^= 1 << i;
            assert!(!check(&z), "free bit {j} {i}");
            z[j] ^= 1 << i;
        }
    }
}
#[test]
fn encoding_is_reed_solomon() {
    // basis polynomial p has degree p: the 2^b-th finite difference over span(b_0..b_{b-1}) kills degree < 2^b - 1
    for p in 0..15usize {
        assert_eq!((0..16).fold(0, |s, x| s ^ tensor(48 + x, 4)[p]), 0);
    }
    assert_ne!((0..16).fold(0, |s, x| s ^ tensor(48 + x, 4)[15]), 0);
}
#[test]
fn complete_and_sampled_words_matter() {
    for (zk, k0) in [(true, 5), (false, 5), (true, 6), (false, 6)] {
        let s = sh(zk, k0);
        let ci = setup(&s);
        let w = wit(&s, 5);
        let x = w.x;
        let mut p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap();
        assert!(verify(&ci, &x, &p).0);
        for i in (0..p.len()).step_by(5) {
            p[i] ^= 1 << (i % 64);
            assert!(!verify(&ci, &x, &p).0, "word {i}");
            p[i] ^= 1 << (i % 64);
        }
        for i in 0..8 {
            let mut y = x;
            y[i] ^= 1;
            assert!(!verify(&ci, &y, &p).0);
        }
        p.push(0);
        assert!(!verify(&ci, &x, &p).0);
        p.truncate(p.len() - 2);
        assert!(!verify(&ci, &x, &p).0);
    }
}
#[test]
fn bad_witnesses_fail() {
    let s = sh(true, 5);
    let ci = setup(&s);
    let st = s.stride();
    let b = s.zb();
    let mut w = wit(&s, 5);
    w.w[(b + 3) * st + J_M] ^= 1;
    assert!(prove(&ci, &ci.vk, w, &[3; 4], false).is_none());
    for (blk, j) in [
        (3, J_M),
        (3, J_K + 1),
        (4, J_CUR),
        (5, J_T),
        (5, J_LF),
        (0, J_X),
        (0, J_AUX),
        (9, J_AUX + 1),
        (41, J_M + 1),
        (42, J_M + 2),
        (43, J_M + 5),
        (44, J_M + 6),
    ] {
        let mut w = wit(&s, 5);
        w.w[(b + blk) * st + j] ^= 1;
        let x = w.x;
        let p = prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap();
        assert!(!verify(&ci, &x, &p).0, "{blk} {j}");
    }
    for (j, m) in [(J_LF, 1 << CTL), (J_LF, 2 << CTL), (J_LF, 16 << CTL), (J_CO, 2)] {
        let mut w = wit(&s, 5);
        w.w[(b + 1) * st + j] ^= m;
        let x = w.x;
        assert!(!verify(&ci, &x, &prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap()).0);
    }
    let mut w = wit(&s, 5);
    w.ab[2][1].0 += F::ONE;
    let x = w.x;
    assert!(!verify(&ci, &x, &prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap()).0);
    let mut w = wit(&s, 5);
    w.x[2] ^= 4;
    let x = w.x;
    let p = prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap();
    assert!(!verify(&ci, &x, &p).0);
    let mut w = wit(&s, 5);
    for e in w.w.iter_mut() {
        *e = 0;
    }
    for e in w.ab.iter_mut().flatten() {
        *e = (F::ZERO, F::ZERO);
    }
    w.x = [1, 0, 0, 0, 0, 0, 0, 0]; // homogeneous all-zero witness
    let x = w.x;
    let p = prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap();
    assert!(!verify(&ci, &x, &p).0);
}

/// Solve sum_k x_k v_k = t over F2 for each target.
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> {
    let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop {
        let t = top(x)?;
        match &piv[t] {
            Some((y, d)) => {
                *x += *y;
                for (a, b) in c.iter_mut().zip(d) {
                    *a ^= b;
                }
            }
            None => return Some(t),
        }
    };
    for (k, e) in v.iter().enumerate() {
        let (mut x, mut c) = (*e, vec![false; v.len()]);
        c[k] = true;
        if let Some(t) = red(&piv, &mut x, &mut c) {
            piv[t] = Some((x, c));
        }
    }
    ts.iter()
        .map(|t| {
            let (mut x, mut c) = (*t, vec![false; v.len()]);
            assert!(red(&piv, &mut x, &mut c).is_none());
            c
        })
        .collect()
}
/// For two witnesses of one statement and the masks of the first proof, construct masks for the second witness that
/// give the same proof (all messages, the folded vector and the opened columns); only the level-0 root and paths,
/// hidden by the leaf coding, differ.
#[test]
fn any_witness_explains_the_view() {
    for k0 in [5, 6] {
        let s = sh(true, k0);
        let (st, lo, wd) = (s.stride(), s.lo(), s.words());
        let g = |c: &mut Cx, x: u64| {
            let mut a = c.digest(&[x, 1, 2, 3]);
            for i in 0..30 {
                a = c.hw(tweak(T_APP, 0, 0, i), &a);
                let u = Fv::pack(&a);
                c.mul(&u, &u);
                c.alu(&a[0], &a[1], &Kv::default());
                c.dot([(&u, &u), (&u, a[3].f())], &u);
            }
            let k = c.ck(5);
            c.public(1, &k);
        };
        let mut c = Cx::new(Mode::Setup, &s);
        g(&mut c, 0);
        let ci = c.finish().1.unwrap();
        let run = |x: u64, r: &(Vec<u64>, Vec<F>), rp: &[u64]| {
            let mut c = Cx::new(Mode::Witness, &s);
            g(&mut c, x);
            let mut d = Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
            (prove_dbg(&ci, &ci.vk, c.finish().0, &[x; 4], false, &mut d).unwrap(), d)
        };
        let mut r = (
            prg(&[1; 4], 0, s.zb() * st),
            prg(&[1; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>(),
        );
        let (p, d) = run(11, &r, &[]);
        assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
        let df = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]);
        let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
        let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let (q, _) = run(22, &r, &p);
        assert_ne!(q[d.s_off..d.s_off + 192], p[d.s_off..d.s_off + 192]);
        for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() {
            for (k, &b) in c.iter().enumerate() {
                r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i;
            }
        }
        let (_, e) = run(22, &r, &p);
        for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() {
            r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64);
        }
        for _ in 0..2 {
            let (q, _) = run(22, &r, &p);
            for &(o, pos, c) in &d.pads {
                r.1[pos] += df(&q, o) * c.inv();
            }
        }
        let (_, e) = run(22, &r, &p);
        for (i, c) in solve2(&span, &(97..256).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() {
            for (k, &b) in c.iter().enumerate() {
                r.0[at(k / 64, 97 + i)] ^= (b as u64) << (k % 64);
            }
        }
        let (_, e) = run(22, &r, &p);
        let t = d.xs.len();
        let mut m: Vec<Vec<u64>> = (0..t)
            .map(|j| {
                tensor(d.xs[j], 6)[..t]
                    .iter()
                    .cloned()
                    .chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q]))
                    .collect()
            })
            .collect();
        for i in 0..t {
            let k = (i..t).find(|&k| m[k][i] != 0).unwrap();
            m.swap(i, k);
            let v = kinv(m[i][i]);
            for x in m[i].iter_mut() {
                *x = kmul(*x, v);
            }
            for k in 0..t {
                if k != i {
                    let (u, mi) = (m[k][i], m[i].clone());
                    for (x, y) in m[k].iter_mut().zip(mi) {
                        *x ^= kmul(u, y);
                    }
                }
            }
        }
        for i in 0..t {
            for q in 0..s.rows {
                r.0[at(q, i)] ^= m[i][t + q];
            }
        }
        let (_, e) = run(22, &r, &p);
        for i in 0..r.1.len() {
            r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv();
        }
        let (q, e) = run(22, &r, &p);
        let h = d.pads[0].0;
        assert_eq!(e.f, d.f);
        assert_eq!(e.cols, d.cols);
        assert_eq!(q[h..d.open0.0], p[h..d.open0.0]);
        assert_eq!(q[d.open0.1..], p[d.open0.1..]);
    }
}
#[test]
fn recursion_accepts_and_rejects() {
    use reproof::recursion::*;
    let s = sh(true, 5);
    let g = |c: &mut Cx, x: u64| {
        let a = c.digest(&[x, 1, 2, 3]);
        let o = c.hw(tweak(T_APP, 0, 0, 0), &a);
        for i in 0..4 {
            c.public(1 + i, &o[i]);
        }
    };
    let mut c = Cx::new(Mode::Setup, &s);
    g(&mut c, 0);
    let m = Shape::parse("11,56,2,0,0,0,128,6,9,24,2,3,7,12,2,3,5,10,0");
    let r = registry(
        vec![(1, c.finish().1.unwrap())],
        vec![
            (2, Node { sh: m.clone(), k: 2, child: 1, two: false, ib: 2 }),
            (3, Node { sh: m, k: 2, child: 2, two: true, ib: 2 }),
        ],
    );
    let l = r.c[1].as_ref().unwrap();
    let lf = |x| {
        let mut c = Cx::new(Mode::Witness, &s);
        g(&mut c, x);
        let w = c.finish().0;
        Agg {
            stmt: w.x[1..5].try_into().unwrap(),
            proof: prove(l, &l.vk, w, &[x; 4], false).unwrap(),
            acc: vec![],
            id: 1,
            height: 0,
        }
    };
    let (a, b) = (lf(1), lf(2));
    let p = aggregate(&r, 2, &[&a, &b], false).unwrap();
    let q = aggregate(&r, 3, &[&p, &p], false).unwrap();
    let u = aggregate(&r, 3, &[&p, &q], false).unwrap();
    assert!(verify_agg(&r, &u, 3) && !verify_agg(&r, &u, 2));
    let mut x = b.clone();
    x.stmt[1] ^= 1;
    assert!(aggregate(&r, 2, &[&a, &x], false).is_none());
    let mut x = p.clone();
    x.id = 3;
    assert!(aggregate(&r, 3, &[&x, &q], false).is_none() && !verify_agg(&r, &x, 3));
    for i in (0..u.acc.len()).step_by(7) {
        let mut x = u.clone();
        x.acc[i] ^= 2;
        assert!(!verify_agg(&r, &x, 3));
    }
    // a proof made against wrong matrices (an all-accepting leaf) passes the circuit with false hints, and the decision
    // rejects it
    let mut r2 = Registry { c: r.c.clone(), node: r.node.clone(), key: r.key, n: vec![] };
    let mut e = Circuit::empty(&s);
    e.vk = l.vk;
    let mut c = Cx::new(Mode::Witness, &s);
    let k = c.word(9);
    c.public(1, &k);
    let f = Agg {
        stmt: [9, 0, 0, 0],
        proof: prove(&e, &e.vk, c.finish().0, &[1; 4], false).unwrap(),
        acc: vec![],
        id: 1,
        height: 0,
    };
    r2.c[1] = Some(e);
    let p2 = aggregate(&r2, 2, &[&f, &f], false).unwrap();
    assert!(verify_agg(&r2, &p2, 3) && !verify_agg(&r, &p2, 3));
    let q2 = aggregate(&r2, 3, &[&p2, &p2], false).unwrap();
    assert!(!verify_agg(&r, &q2, 3));
}
#[test]
fn simulation_branch_needs_a_preimage() {
    let tau = h(tweak(T_APP + 7, 15, 0, 0), &[1; 4], &[1; 8]);
    for (x, s, ok) in [(4, 0, true), (5, 0, false), (5, 1, true)] {
        let mut c = Cx::native();
        let i = c.digest(&[1, 2, 3, 4]);
        c.publish_or_preimage(&[1, 2, 3, x], &i, [s; 12], &tau);
        assert_eq!(c.ok, ok);
    }
}
