//! The verifier of Section C and of the control, written once over Cx: it runs directly or as a circuit.
use crate::{conj::*, twist::*, zerocheck, Front, FIRST_PAD};
use prover::{circuit::*, field::*, hash::*, verify::*};

enum Op {
    Scale(Fv),
    Add(usize, Fv),
}

/// What a run of V' leaves to be accumulated.
pub struct Claims {
    pub st: Dv,
    /// the zerocheck's point, and the point x' as (word, block)
    pub xi: Vec<Fv>,
    pub col: Vec<Fv>,
    pub sel: [Fv; 3],
    pub coef: Vec<Fv>,
    /// the hint of the skew system, or the control's v_2
    pub v: [Kv; 3],
    pub glue: Mv,
    pub lam: Vec<Fv>,
    pub m_hat: Vec<[F; 64]>,
    /// the control's lincheck point and v_1
    pub lin: Option<(Vec<Fv>, [Kv; 3], Mv)>,
    /// the error of the final equation
    pub residual: F,
}

/// sigma^n(x) by n squarings
pub fn squarings(c: &mut Cx, x: &Fv, n: usize) -> Fv {
    (0..n).fold(x.clone(), |y, _| c.mul(&y, &y))
}

/// Runs V' on the true hint, which makes it V, or on the given one.
pub fn verify_in(fe: Front, c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64], hint: Option<F>) -> Claims {
    let sh = &ci.sh;
    sh.check();
    let (nu, ln, k0, lo, zk) = (sh.nb, sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let skew = fe == Front::Skew;
    assert!(ci.reg.is_none() && ci.alt.is_empty() && ci.gate.is_none(), "no regions, families or gates");
    let rd = &mut Rd { p: proof, i: 0 };
    let tr = &mut Tr::new(key, T_TR, sh.sid());
    let (mut ops, mut next) = (vec![], FIRST_PAD);
    let z = Fv::default();
    let mut pad = || {
        next += 1;
        assert!(next <= 256);
        next - 1
    };
    let tab = |r: &[Fv]| eq_table(&vals(r), F::ONE);
    // step 0
    let mut xs = vec![c.ck(1)];
    xs.extend_from_slice(x);
    tr.wired(c, &xs);
    let f0 = fmt(sh, 0);
    let mut root = tr.fresh(c, &rd.n(if sh.ns > 0 { 3 + f0.w + f0.ns } else { 4 }));
    let ha = root.split_off(4);
    let one = c.cf(F::ONE);
    let (r, m1) = zerocheck::point(nu, tr.chal(), |p| c.mul(p, p), |v| one.scale(v));
    let mut mu = powers(c, &m1, ln + 1);
    // step 1
    let (mut t, mut xi) = (Fv::default(), vec![]);
    for rb in &r {
        let m = tr.elems(c, rd, 2);
        let x = tr.chal();
        let (w1, w2) = (rb.add(&x), c.mul_add(&x, &x, rb));
        t = c.dot([(&w1, &m[0]), (&w2, &m[1])], &t);
        xi.push(x);
        if zk {
            ops.push(Op::Add(pad(), w1));
            ops.push(Op::Add(pad(), w2));
        }
    }
    // step 2
    let mut l1 = Fv::default();
    if zk {
        let m = tr.elems(c, rd, 2);
        l1 = tr.chal();
        let u = c.mul_add(&l1, &m[1], &m[0]);
        t = c.mul_add(&l1, &u, &t);
        ops.push(Op::Add(pad(), l1.clone()));
        ops.push(Op::Add(pad(), c.mul(&l1, &l1)));
    }
    // step 3; in a hiding skew proof the sum is then multiplied by alpha_0 = alpha
    let shift = (zk && skew) as usize;
    let ev = tr.elems(c, rd, 4 + 2 * ln + shift);
    let ap = powers(c, &tr.chal(), 5 + 3 * ln + shift);
    for q in 0..ln + 2 {
        let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) };
        t = c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &t);
        if zk {
            for i in [ca, cb] {
                ops.push(Op::Add(pad(), c.mul(&l1, &ap[i])));
            }
        }
    }
    let xp = fold(c, &xs.iter().map(|k| k.f().clone()).collect::<Vec<_>>(), &xi[..3]);
    t = c.mul_add(&xp, &ap[5 + 3 * ln], &t);
    if shift == 1 {
        t = c.mul_add(&t, &ap[1], &ev[4 + 2 * ln]);
        ops.push(Op::Scale(ap[1].clone()));
        ops.push(Op::Add(pad(), one.clone()));
        for m in mu[1..].iter_mut() {
            *m = c.mul(m, &ap[1]);
        }
    }
    let ap = &ap[shift..];
    let coef = slot_coef(c, ln, ap, &mu, &xi[nu + 3..nu + 6]);
    let sel = [ap[1].clone(), ap[2].clone(), ap[0].clone()];
    macro_rules! padded {
        () => {{
            let r = round(c, tr, rd, &mut t);
            if zk {
                ops.push(Op::Scale(r.clone()));
                ops.push(Op::Add(pad(), one.clone()));
                ops.push(Op::Add(pad(), c.mul_add(&r, &r, &r)));
            }
            r
        }};
    }
    let (mut lam, mut lin, mut ring) = (vec![], None, None);
    if skew {
        // step 4
        for s in 0..6 {
            let y = tr.elems(c, rd, 1).pop().unwrap();
            let l = tr.chal();
            let u = squarings(c, &y, (1 << s) - 1);
            t = c.dot([(&u, &u), (&l, &y)], &t);
            if zk {
                ops.push(Op::Add(pad(), l.clone()));
            }
            lam.push(l);
        }
    } else {
        // lincheck, mask value and ring switch
        let rl: Vec<Fv> = (0..14).map(|_| padded!()).collect();
        let mv = Mv::block(&tab(&rl[..8]), &tab(&rl[8..]));
        let v1 = mv.dot(&vals(&sel), &tab(&[&xi[nu + 6..], &xi[nu..nu + 6]].concat())).0.map(|w| c.word(w));
        let v1f = Fv::pack(&v1);
        let (mut l2, mut wst) = (Fv::default(), Fv::default());
        if zk {
            let m = tr.elems(c, rd, 1);
            l2 = tr.chal();
            wst = c.mul(&v1f, &l2);
            t = c.mul_add(&wst, &m[0], &t);
            ops.push(Op::Add(pad(), wst.clone()));
        }
        let s = tr.elems(c, rd, 64);
        let sg = [tr.chal(), Fv::pack(&tr.more(c))];
        let e = mle(c, &s, &rl[8..]);
        t = c.mul_add(&v1f, &e, &t);
        let mut a = Fv::default();
        for j in (0..64).rev() {
            let mut y = Fv::default();
            for i in 0..64 {
                y.acc(&s[i].scalek(moore()[j][i]));
            }
            a = c.dot([(&sg[j / 32], &y), (&a, &a)], &z);
        }
        t.acc(&a);
        lin = Some((rl, v1, mv));
        ring = Some((l2, wst, sg));
    }
    // steps 5 and 6
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect();
    let mut comb = eq_tab(c, &rr, sh.rows);
    let mut l3 = Fv::default();
    if zk {
        let m = tr.elems(c, rd, 2);
        l3 = tr.chal();
        let u = c.mul_add(&l3, &m[1], &t);
        t = c.mul_add(&l3, &u, &m[0]);
        comb.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]);
    }
    let us: Vec<Fv> = (0..sh.ns).map(|k| c.dot(comb.iter().zip(ha[k..].iter().map(|x| x.f())), &z)).collect();
    if zk {
        comb.truncate(sh.rows + 1);
    }
    let star = comb[star_row(sh)].clone();
    let mut comb = [us, comb].concat();
    // step 7, as in the base system
    let nl = sh.lv.len();
    let mut rp: Vec<Fv> = vec![];
    let (mut fin, mut qs) = (vec![], vec![]);
    for l in 0..nl {
        let lv = sh.lv[l];
        let m = sh.m(l);
        let (mut vs, mut nroot) = (vec![], vec![]);
        let mut pts: Vec<Vec<Fv>> = vec![];
        let nw = if l + 1 < nl {
            nroot = tr.fresh(c, &rd.n(4));
            let mut s = vec![tr.chal()];
            for b in 1..m {
                let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]);
                s.push(u);
            }
            pts.push(s);
            3
        } else {
            3 * sh.nfin
        };
        let w = rd.n(nw);
        let cut = nw - nw % 8;
        let mut wv = tr.fresh(c, &w[..cut]);
        let nonce = rd.w();
        wv.extend(
            tr.step(
                c,
                (0..8)
                    .map(|i| {
                        if i == 7 {
                            In::New(nonce)
                        } else if cut + i < nw {
                            In::New(w[cut + i])
                        } else {
                            In::Zero
                        }
                    })
                    .collect(),
            ),
        );
        let fv: Vec<Fv> = wv[..nw].chunks(3).map(Fv::pack).collect();
        if l + 1 < nl {
            vs = fv;
        } else {
            fin = fv;
        }
        let (bits, g) = query_bits(c, tr, &lv);
        let f = fmt(sh, l);
        let mut roots = vec![];
        for j in 0..lv.t {
            let b = &bits[j * lv.d..(j + 1) * lv.d];
            let (data, rt) = open(c, rd, f, lv.d, j, b, &Kv::default());
            roots.extend(rt);
            let nk = if l == 0 { sh.ns + sh.rows } else { 0 };
            let dv: Vec<Fv> =
                data[..nk].iter().map(|k| k.f().clone()).chain(data[nk..].chunks(3).map(Fv::pack)).collect();
            vs.push(c.dot(comb.iter().zip(&dv), &z));
            pts.push(
                (0..m)
                    .map(|s| {
                        let mut k = c.ck(omega((j as u64) << lv.d >> s));
                        for i in s..lv.d {
                            k.acc_bit(&b[i], cantor()[i - s]);
                        }
                        k.f().clone()
                    })
                    .collect(),
            );
        }
        let mut cur: Vec<Kv> = roots[..4].to_vec();
        for (i, ch) in roots[4..].chunks(8).enumerate() {
            cur.extend_from_slice(ch);
            cur = c.hw(f.tw(T_ROOT, 0, i as u64), &cur).to_vec();
        }
        for i in 0..4 {
            c.eqk(&cur[i], &root[i]);
        }
        root = nroot;
        let g = powers(c, &g, vs.len());
        t = c.dot(vs.iter().zip(&g[1..]), &t);
        qs.push((pts, g, rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } {
            rp.push(round(c, tr, rd, &mut t));
        }
        if l + 1 < nl {
            let k = sh.lv[l + 1].k;
            comb = eq_tab(c, &rp[rp.len() - k..], 1 << k);
        }
    }
    c.ok &= rd.i == proof.len();
    // the final weight
    let col: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let ej = tab(&col[..8]);
    let glue = Mv::glue(ci, &ej, &tab(&col[8..]));
    let mut v = glue.dot(&vals(&coef), &tab(&[&xi[nu + 6..nu + 8], &xi[..nu]].concat()));
    let mut mh = vec![];
    if skew {
        mh = m_hat([sel[0].v, sel[1].v, sel[2].v], &vals(&xi[nu..nu + 6]), &vals(&xi[nu + 6..]));
        let (k, b) = (contract(&mh, &ej), block_factor(&vals(&xi[..nu]), zk.then_some(k0), &vals(&col[8..])));
        v = phi(&vals(&lam)).iter().enumerate().fold(v, |s, (j, p)| s + *p * k[j] * b[j]);
    }
    let v = hint.unwrap_or(v).0.map(|w| c.word(w));
    let u = eq_pt(c, &xi[..3], &col[..3]);
    let w = eq_at(c, &col[3..], sh.one() as usize >> 3);
    let u = c.mul(&u, &w);
    let mut wt = c.mul_add(&u, &ap[5 + 3 * ln], &Fv::pack(&v));
    let (n1, n2) = (8 + k0 - 3, 8 + k0);
    let zh = if zk { eq_at(c, &col[n2..], 0) } else { Fv::default() };
    let mut star = star;
    if let (Some((rl, _, _)), Some((l2, wst, sg))) = (&lin, ring) {
        // the weight of the ring switch
        let sc = prod(c, rl);
        wt = c.mul(&wt, &sc);
        let mut cv: Vec<Fv> = rl[..8].iter().chain(&xi[..nu]).cloned().collect();
        let nv = 8 + nu;
        let mut ih = Fv::default();
        if zk {
            let k = eq_at(c, &cv[n2..], 0);
            cv.push(k);
            cv.push(l2);
            let u = eq_at(c, &col[n1..n2], 2);
            ih = c.mul(&u, &zh);
            star = c.mul(&wst, &star);
        }
        cv.push(sg[1].clone());
        cv.push(sg[0].clone());
        let col1: Vec<Fv> = col.iter().map(|x| c.not(x)).collect();
        for j in 0..64 {
            if j == 32 {
                cv.pop();
            }
            if j > 0 {
                for x in cv.iter_mut() {
                    *x = c.mul(x, x);
                }
            }
            let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&col1[b])).collect();
            let mut u;
            if zk {
                u = prod(c, &f[n2..]);
                u = c.mul_add(&cv[nv], &zh, &u);
                for b in n1..n2 {
                    u = c.mul(&u, &f[b]);
                }
                u = c.mul_add(&cv[nv + 1], &ih, &u);
                for b in 0..n1 {
                    u = c.mul(&u, &f[b]);
                }
            } else {
                u = prod(c, &f);
            }
            wt = c.mul_add(&u, cv.last().unwrap(), &wt);
        }
    }
    if zk {
        let et = eq_tab(c, &rp[..8], next);
        let u = c.mul(&star, &et[P_STAR]);
        wt = c.mul_add(&u, &zh, &wt);
        let mut q = vec![];
        for o in &ops {
            match o {
                Op::Add(p, w) => q.push((w.clone(), et[*p].clone())),
                Op::Scale(r) => {
                    let u = c.dot(q.iter().map(|x| (&x.0, &x.1)), &z);
                    q = vec![(u, r.clone())];
                }
            }
        }
        let b = c.dot(q.iter().map(|x| (&x.0, &x.1)), &z);
        let u = c.mul(&b, &zh);
        wt = c.mul_add(&wt, &l3, &u);
    }
    let kap: Vec<Fv> = rp
        .iter()
        .map(|x| {
            let n = c.not(x);
            c.div(&n, x)
        })
        .collect();
    let mut acc = Fv::default();
    for (l, (pts, g, off)) in qs.iter().enumerate() {
        let e: Vec<Fv> = pts
            .iter()
            .map(|s| {
                let f: Vec<Fv> = s.iter().zip(&kap[*off..]).map(|(a, b)| a.add(b)).collect();
                prod(c, &f)
            })
            .collect();
        acc = c.dot(e.iter().zip(&g[1..]), &acc);
        for b in *off..if l + 1 < nl { qs[l + 1].2 } else { rp.len() } {
            acc = c.mul(&acc, &rp[b]);
        }
    }
    wt.acc(&acc);
    let fe = mle(c, &fin, &rp[qs[nl - 1].2..]);
    let residual = fe.v * wt.v + t.v;
    c.enforce(&fe, &wt, &t);
    Claims { st: tr.st.clone(), xi, col, sel, coef, v, glue, lam, m_hat: mh, lin, residual }
}

/// V on a wallet proof.
pub fn verify(fe: Front, ci: &Circuit, x: &[u64; 8], proof: &[u64]) -> (bool, Count) {
    let mut c = Cx::native();
    let key = c.cd(&fe.key(&ci.vk));
    let xs = std::array::from_fn(|i| c.ck(x[i + 1]));
    verify_in(fe, &mut c, ci, key, &xs, proof, None);
    (c.ok && x[0] == 1, c.n)
}
