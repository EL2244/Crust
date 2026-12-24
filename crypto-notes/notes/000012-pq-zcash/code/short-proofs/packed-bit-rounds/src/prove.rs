//! The prover of Section C, and of the control.
use crate::{conj::*, twist::*, verify::verify_in, zerocheck, Front, FIRST_PAD};
use prover::{
    block::*,
    circuit::*,
    field::*,
    hash::*,
    pcs::*,
    prove::{build_id, fold1, sc_msg},
    verify::*,
};
use rayon::prelude::*;
use std::time::Instant;

struct Channel {
    c: Cx,
    tr: Tr,
    p: Vec<u64>,
}
impl Channel {
    fn words(&mut self, w: &[u64]) {
        self.p.extend(w);
        self.tr.fresh(&mut self.c, w);
    }
    fn send(&mut self, e: &[F]) -> F {
        self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>());
        self.tr.chal().v
    }
}
/// The random row G, the next unused pad, and the weights Xi of the pads.
struct Pads {
    g: Vec<F>,
    next: usize,
    w: Vec<F>,
    log: Vec<(usize, usize)>,
}
impl Pads {
    /// Takes n pads for the elements that start at word o of the proof.
    fn take(&mut self, n: usize, o: usize) -> Vec<usize> {
        if self.g.is_empty() {
            return vec![0; n];
        }
        self.next += n;
        assert!(self.next <= 256);
        let p: Vec<usize> = (self.next - n..self.next).collect();
        self.log.extend(p.iter().enumerate().map(|(i, p)| (o + 3 * i, *p)));
        p
    }
    fn get(&self, p: usize) -> F {
        *self.g.get(p).unwrap_or(&F::ZERO)
    }
    fn scale(&mut self, r: F) {
        for e in self.w.iter_mut() {
            *e = *e * r;
        }
    }
}
/// Times of the phases, and what the tests read.
#[derive(Default)]
pub struct Trace {
    pub laps: Vec<(&'static str, f64)>,
    /** (word of the proof, pad position) */
    pub pads: Vec<(usize, usize)>,
    pub g: Vec<F>,
    /** for tests: the level at which the prover sends a nonce that fails the proof of work */
    pub idle: Option<usize>,
}

/// Refuses an invalid witness, and verifies a hiding proof before returning it.
pub fn prove(fe: Front, ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, tr: &mut Trace) -> Option<Vec<u64>> {
    if !wit.ok {
        return None;
    }
    let zk = ci.sh.zk;
    let mut os = [0u8; 32];
    if zk {
        std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").ok()?, &mut os).ok()?;
    }
    let os = std::array::from_fn(|i| u64::from_le_bytes(os[8 * i..8 * i + 8].try_into().unwrap()));
    let seed = h3(tweak(T_PRG, 3, 0, ci.sh.sid()), seed, &os, &if zk { build_id() } else { [0; 4] });
    let x = wit.x;
    let p = prove_unchecked(fe, ci, key, wit, &seed, tr)?;
    if zk {
        let t = Instant::now();
        let mut c = Cx::native();
        let (k, x) = (c.cd(key), std::array::from_fn(|i| c.ck(x[i + 1])));
        verify_in(fe, &mut c, ci, k, &x, &p, None);
        tr.laps.push(("check", t.elapsed().as_secs_f64()));
        if !c.ok {
            return None;
        }
    }
    Some(p)
}

/// The prover without the abort rule's two checks, deterministic in the seed. For tests.
pub fn prove_unchecked(fe: Front, ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, tr: &mut Trace) -> Option<Vec<u64>> {
    rayon::scope(|_| inner(fe, ci, key, wit, seed, tr))
}

fn inner(fe: Front, ci: &Circuit, key: &Dg, mut wit: Witness, seed: &Dg, tr: &mut Trace) -> Option<Vec<u64>> {
    let sh = &ci.sh;
    let (nu, ln, k0, lo, zk, st, zb, m0) = (sh.nb, sh.lanes, sh.k0(), sh.lo(), sh.zk, sh.stride(), sh.zb(), sh.m(0));
    assert!(ci.reg.is_none() && ci.alt.is_empty() && ci.gate.is_none());
    let mut t0 = Instant::now();
    let mut laps = vec![];
    let mut lap = |s: &'static str| {
        laps.push((s, t0.elapsed().as_secs_f64()));
        t0 = Instant::now();
    };
    let eq = |r: &[F]| eq_table(r, F::ONE);
    let skew = fe == Front::Skew;
    // the randomness depends on front end, key, statement and witness
    let mut sd = h3(tweak(T_PRG, 2, 0, fe.word()), seed, key, &ci.own);
    sd = h(tweak(T_PRG, 2, 2, wit.used as u64), &sd, &wit.x);
    if zk {
        for (i, c) in wit.w.chunks(st).take(wit.used).flat_map(|b| b[160..].chunks(8)).enumerate() {
            sd = h(tweak(T_PRG, 2, 1, i as u64), &sd, c.try_into().unwrap());
        }
    }
    let seed = &sd;

    // step 0
    let mut ab = vec![0u64; wit.used.div_ceil(128) * 128.min(1 << nu) * 2 * RW];
    wit.w
        .par_chunks_mut(st)
        .zip(ab.par_chunks_mut(2 * RW))
        .enumerate()
        .take(wit.used)
        .skip(zb)
        .with_min_len(8)
        .for_each(|(_, (w, o))| {
            let (a, b) = o.split_at_mut(RW);
            trace(w, a.try_into().unwrap(), b.try_into().unwrap());
        });
    let mut pads = Pads { g: vec![], next: FIRST_PAD, w: vec![F::ZERO; 256], log: vec![] };
    if zk {
        let r = prg(seed, 0, zb * st);
        pads.g = prg(seed, 1, 3 << m0).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
        for e in pads.g[sh.dim(0)..].iter_mut() {
            *e = F::ZERO;
        }
        for b in 0..zb {
            for j in 0..sh.words() {
                wit.w[b * st + j] = r[b * st + j];
            }
        }
    }
    let f0 = fmt(sh, 0);
    let mut msg = vec![0u64; (f0.w << m0) + 8];
    msg[..f0.w << m0].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| {
        let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows {
            o[r] = wit.w[s + (r << lo)];
        }
        if zk {
            o[sh.rows..].copy_from_slice(&pads.g[p].0);
        }
    });
    let mut ha = prg(seed, 2, f0.w + f0.ns - 1);
    ha.resize(f0.w + 8, 0);
    lap("trace");
    let mut cm = commit(&msg, f0, m0, sh.lv[0].d, sh.lv[0].t, &ha, seed, &[]);
    lap("commit");
    let c = Cx::native();
    let mut ch = Channel { tr: Tr::new(c.cd(key), T_TR, sh.sid()), c, p: vec![] };
    ch.tr.fresh(&mut ch.c, &wit.x);
    ch.words(&[&cm.root[..], &ha[..if sh.ns > 0 { f0.w + f0.ns - 1 } else { 0 }]].concat());
    let rho = ch.tr.chal().v;
    if rho.is_zero() || rho == F::ONE {
        return None;
    }
    let (r, m1) = zerocheck::point(nu, rho, |x| x.sq(), |x| x);
    let mut mu = vec![F::ONE];
    for l in 0..=ln {
        mu.push(mu[l] * m1);
    }

    // step 1
    let mut b = 0;
    let zerocheck::Outcome { xi, mut ev, zbar } = zerocheck::prove(sh, &wit, ab, &r, &mu, |g| {
        let p = pads.take(2, ch.p.len());
        let x = ch.send(&[g[0] + pads.get(p[0]), g[1] + pads.get(p[1])]);
        pads.w[p[0]] = r[b] + x;
        pads.w[p[1]] = r[b] + x * x;
        b += 1;
        x
    });
    let (xb, xbit, xw) = (&xi[..nu], &xi[nu..nu + 6], &xi[nu + 6..]);
    lap("zerocheck");

    // steps 2 and 3
    let mut l1 = F::ZERO;
    let pf = pads.take(2, ch.p.len());
    let pm = pads.take(ev.len(), ch.p.len() + 6);
    if zk {
        let (mut f1, mut f2) = (pads.g[pf[0]], pads.g[pf[1]]);
        for q in 0..ln + 2 {
            let (a, b) = (pads.g[pm[2 * q]], pads.g[pm[2 * q + 1]]);
            f1 += mu[q] * (ev[2 * q] * b + ev[2 * q + 1] * a);
            f2 += mu[q] * a * b;
        }
        l1 = ch.send(&[f1, f2]);
        if l1.is_zero() {
            return None;
        }
        pads.w[pf[0]] = l1;
        pads.w[pf[1]] = l1 * l1;
        for i in 0..ev.len() {
            ev[i] += l1 * pads.g[pm[i]];
        }
    }
    let star = F::k(msg[P_STAR * f0.w + star_row(sh)]);
    let mut pt = vec![];
    let mut ps = 0;
    if zk && skew {
        let o = ch.p.len() + 3 * ev.len();
        ps = pads.take(1, o)[0];
        pt = (0..6).map(|t| pads.take(1, o + 3 + 3 * t)[0]).collect();
        ev.push((0..6).fold(pads.g[ps] + star, |s, t| s + frob(pads.g[pt[t]], 1 << t)));
    }
    let al = ch.send(&ev);
    let a0 = if zk && skew { al } else { F::ONE };
    let mut ap = vec![a0];
    for i in 0..5 + 3 * ln {
        ap.push(ap[i] * al);
    }
    pads.scale(a0);
    if zk && skew {
        pads.w[ps] = F::ONE;
    }
    for q in 0..ln + 2 {
        let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        pads.w[pm[2 * q]] = l1 * ap[ca];
        pads.w[pm[2 * q + 1]] = l1 * ap[cb];
    }
    let coef = {
        let w = |v: &[F]| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x)).collect() };
        let (a, m, x) = (w(&ap), w(&mu.iter().map(|m| *m * a0).collect::<Vec<_>>()), w(&xbit[3..]));
        vals(&slot_coef(&mut ch.c, ln, &a, &m, &x))
    };
    macro_rules! padded {
        ($h:expr) => {{
            let h = $h;
            let p = pads.take(2, ch.p.len());
            let r = ch.send(&[h[0] + pads.get(p[0]), h[1] + pads.get(p[1])]);
            if zk {
                pads.scale(r);
                pads.w[p[0]] = F::ONE;
                pads.w[p[1]] = r + r * r;
            }
            r
        }};
    }
    let mut eb = eq(xb);
    for b in 0..zb {
        eb[b] = F::ZERO;
    }
    let (nr, nl) = (1usize << k0, 1usize << lo);
    let sel = [ap[1], ap[2], ap[0]];

    // From bits to words. The bits' part of the weight at (row, block, low word l) is sum_j left[row][64 l + j]
    // sigma^(+-j)(u(block, l)), and its inner product with row q of the witness is <left[row], right[q]>.
    let (mut left_t, mut right_t): (Vec<F>, Vec<F>);
    let (mut sc, mut wst, mut el) = (F::ONE, F::ONE, vec![F::ONE; nl]);
    if skew {
        // step 4
        let (mut mh, mut zh) = (m_hat(sel, xbit, xw), transform(&zbar, sh.words(), false));
        let mut u = {
            let mut s = [Wide::zero(); 64];
            for (m, z) in mh.iter().zip(&zh) {
                for j in 0..64 {
                    s[j].acc(m[j].wide(&z[j]));
                }
            }
            s.map(|w| w.red())
        };
        for (t, p) in pt.iter().enumerate() {
            u[1 << t] += pads.g[*p];
        }
        let mut tw = Twisted::down(&[F::ONE; 6], &u);
        let mut lam = vec![];
        for t in 0..6 {
            let l = ch.send(&[tw.halves().1]);
            tw.fold(l);
            lam.push(l);
            if zk {
                pads.w[pt[t]] = l;
            }
        }
        let ph = phi(&lam);
        mh.resize(256, [F::ZERO; 64]);
        zh.resize(256, [F::ZERO; 64]);
        left_t = mh.iter().flat_map(|m| m.iter().zip(&ph).map(|(a, b)| *a * *b)).collect();
        right_t = zh.concat();
    } else {
        // lincheck, mask value and ring switch, as in the base system
        let mut mm = left_mul(sel, &eq(xbit), &eq(xw));
        let (mut zz, mut zlo, mut rl) = (zbar, vec![], vec![]);
        for b in 0..14 {
            if b == lo {
                zlo = zz.clone();
            }
            let r = padded!(sc_msg(&mm, &zz));
            mm = fold1(&mm, r);
            zz = fold1(&zz, r);
            rl.push(r);
        }
        if zk {
            let (mb, em) = (64 >> lo, eq(&xb[..k0 - 3]));
            let mut zm = vec![F::ZERO; 1 << 14];
            for (b, e) in em.iter().enumerate() {
                for j in 0..sh.words() {
                    let w = wit.w[(mb + b) * st + j];
                    for i in 0..64 {
                        if w >> i & 1 == 1 {
                            zm[256 * i + j] += *e;
                        }
                    }
                }
            }
            for b in 0..lo {
                zm = fold1(&zm, rl[b]);
            }
            let p = pads.take(1, ch.p.len())[0];
            let l2 = ch.send(&[dot(&zm, &eq(&rl[lo..])) + pads.g[p] + star]);
            wst = mm[0] * l2;
            pads.w[p] = wst;
            for (a, b) in zlo.iter_mut().zip(&zm) {
                *a += l2 * *b;
            }
            for (i, e) in em.iter().enumerate() {
                eb[mb + i] = l2 * *e;
            }
            let ej = eq(&rl[..8]);
            let all: Vec<F> = em.iter().flat_map(|e| ej[..sh.words()].iter().map(move |j| *e * *j)).collect();
            if wst.is_zero() || rank_f2(&all) < 192 {
                return None;
            }
        }
        let er = eq(&rl[lo..8]);
        let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>());
        let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
        left_t = er
            .iter()
            .flat_map(|e| {
                let (a, b) = (conjugates(s0 * *e), conjugates(s1 * *e));
                (0..64).map(move |j| if j < 32 { a[j] } else { b[j] })
            })
            .collect();
        right_t = (0..nr)
            .into_par_iter()
            .flat_map_iter(|q| {
                let zlo = &zlo;
                (0..64).map(move |j| {
                    let mut s = Wide::zero();
                    if q < sh.rows {
                        for i in 0..64 {
                            s.acc(zlo[i * nr + q].widek(moore()[j][i]));
                        }
                    }
                    frob(s.red(), j as i32)
                })
            })
            .collect();
        sc = rl.iter().fold(F::ONE, |s, x| s * *x);
        el = eq(&rl[..lo]);
    }
    lap("bridge");

    // step 5; ag holds Omega_0 on the words from J_IO on
    let cw = sh.words() - J_IO;
    let mut ag = vec![F::ZERO; cw << nu];
    let eg = eq(&[&xw[..2], xb].concat());
    {
        let (rh, rl) = marg(&eg, ci.kb);
        let (kb, mut al) = (ci.kb, vec![F::ZERO; if ci.tb > 0 { cw * sh.cap() >> ci.kb } else { 0 }]);
        for s in 0..NS {
            left(ci, s, coef[s] * sc, &eg, &rh, |v, loc, u| {
                if loc { al[cix(cw, v >> 8 >> kb << 8 | v & 255)] += u } else { ag[cix(cw, v)] += u }
            });
        }
        ag.par_chunks_mut(cw << kb).zip(al.par_chunks(cw)).for_each(|(o, a)| {
            for (o, e) in o.chunks_mut(cw).zip(&rl) {
                for (x, y) in o.iter_mut().zip(a) {
                    *x += *y * *e;
                }
            }
        });
    }
    for (i, e) in eq_table(&xi[..3], sc * ap[5 + 3 * ln]).iter().enumerate() {
        ag[cix(cw, sh.one() + i as u32)] += *e;
    }
    if zk {
        ag[cix(cw, ((P_STAR >> lo) * 256 + (star_row(sh) << lo)) as u32)] += wst;
    }
    // per position, the rows [ga, gb) on which Omega_0 lives, as (weight, witness) pairs
    let (mut ga, mut gb) = ((J_IO >> lo) & !1, sh.rows);
    let d0 = sh.dim(0);
    let mut aw: Vec<[F; 2]> = (0..d0 * (gb - ga))
        .into_par_iter()
        .with_min_len(4096)
        .map(|i| {
            let (p, q) = (i / (gb - ga), ga + i % (gb - ga));
            let j = (q << lo) + (p & (nl - 1));
            [if j >= J_IO { ag[(p >> lo) * cw + j - J_IO] } else { F::ZERO }, F::k(msg[p * f0.w + q])]
        })
        .collect();
    drop(ag);
    let inner = left_t.len() / nr;
    let mut rr = vec![];
    for b in 0..k0 {
        let (mut h0, mut h2) = (Wide::zero(), Wide::zero());
        for (a, z) in left_t.chunks(2 * inner).zip(right_t.chunks(2 * inner)) {
            for i in 0..inner {
                h0.acc(a[i].wide(&z[i]));
                h2.acc((a[i] + a[inner + i]).wide(&(z[i] + z[inner + i])));
            }
        }
        let s = aw
            .par_chunks(gb - ga)
            .with_min_len(512)
            .fold(
                || [Wide::zero(); 2],
                |mut s, c| {
                    for p in c.chunks(2) {
                        let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
                        s[0].acc(p[0][0].wide(&p[0][1]));
                        s[1].acc((p[0][0] + q[0]).wide(&(p[0][1] + q[1])));
                    }
                    s
                },
            )
            .map(|s| [s[0].red(), s[1].red()])
            .reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let r = padded!([h0.red() + s[0], h2.red() + s[1]]);
        rr.push(r);
        let (w0, odd, e) = (gb - ga, ga / 2 % 2, eq(&rr));
        (ga, gb) = (ga / 2 - odd, (gb + 1) / 2);
        let mut nw: Vec<[F; 2]> = zeroed(d0 * (gb - ga));
        nw.par_chunks_mut(gb - ga).zip(aw.par_chunks(w0)).with_min_len(512).enumerate().for_each(|(p, (o, c))| {
            if odd == 1 {
                let mut s = Wide::zero();
                for (x, k) in e.iter().zip(&msg[p * f0.w + (ga << (b + 1))..]) {
                    s.acc(x.widek(*k));
                }
                o[0] = [F::ZERO, s.red()];
            }
            for (o, p) in o[odd..].iter_mut().zip(c.chunks(2)) {
                let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
                *o = [p[0][0] + r * (p[0][0] + q[0]), p[0][1] + r * (p[0][1] + q[1])];
            }
        });
        aw = nw;
        for t in [&mut left_t, &mut right_t] {
            *t = t.chunks(2 * inner).flat_map(|p| (0..inner).map(move |i| p[i] + r * (p[i] + p[inner + i]))).collect();
        }
    }
    let comb = eq(&rr);
    let mut f: Vec<F> = aw.iter().map(|x| x[1]).collect();
    f.resize(1 << m0, F::ZERO);
    let maps: Vec<LinMap> = left_t.chunks(64).map(|c| frobenius_sum(c, skew)).collect();
    let mut a = vec![F::ZERO; 1 << m0];
    for l in 0..nl {
        let m = &maps[l % maps.len()];
        a.par_chunks_mut(nl).enumerate().with_min_len(256).for_each(|(b, o)| {
            o[l] = aw.get(b * nl + l).map_or(F::ZERO, |x| x[0]) + apply_map(m, if skew { eb[b] } else { el[l] * eb[b] })
        });
    }

    // step 6
    if zk {
        let sp: Vec<F> = comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let l3 = ch.send(&[dot(&f, &pads.w), dot(&pads.g, &a)]);
        if l3.is_zero() || a[P_STAR].is_zero() || rank_f2(&sp) < 192 {
            return None;
        }
        for p in 0..f.len() {
            f[p] += l3 * pads.g[p];
            a[p] = a[p] * l3;
        }
        for p in 0..256 {
            a[p] += pads.w[p];
        }
    }
    drop(aw);
    drop(wit);
    lap("rows");

    // step 7, as in the base system
    let levels = sh.lv.len();
    for l in 0..levels {
        let lv = sh.lv[l];
        let m = sh.m(l);
        let fw: Vec<u64> = f.iter().flat_map(|x| x.0).chain([0; 8]).collect();
        let (mut next, mut tz) = (None, vec![]);
        let w = if l + 1 < levels {
            let n = sh.lv[l + 1];
            let c = commit(&fw, fmt(sh, l + 1), sh.m(l + 1), n.d, n.t, &[], seed, &[]);
            ch.words(&c.root);
            next = Some(c);
            let mut s = ch.tr.chal().v;
            tz = vec![F::ONE; 1 << m];
            for b in 0..m {
                for i in 0..1 << b {
                    tz[i + (1 << b)] = tz[i] * s;
                }
                s = s * s + s;
            }
            dot(&f, &tz).0.to_vec()
        } else {
            fw[..3 * sh.nfin].to_vec()
        };
        let cut = w.len() - w.len() % 8;
        ch.words(&w[..cut]);
        let mut blk = [0u64; 8];
        blk[..w.len() - cut].copy_from_slice(&w[cut..]);
        lap("commit");
        blk[7] = grind(ch.tr.next_tweak(), &std::array::from_fn(|i| ch.tr.st[i].v()), &blk, lv.g)?;
        if tr.idle == Some(l) {
            blk[7] ^= 1 << 63;
        }
        ch.p.extend(&w[cut..]);
        ch.p.push(blk[7]);
        ch.tr.fresh(&mut ch.c, &blk);
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv);
        let ff = fmt(sh, l);
        let xs: Vec<u64> =
            (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        for (j, col) in open_columns(&cm, &msg, ff.w, m, &xs, sh.dim(l)).iter().enumerate() {
            let mut o = vec![0; ff.total()];
            unsafe {
                dress(ff, &ha, &salts(seed, xs[j]), col.as_ptr(), o.as_mut_ptr());
            }
            ch.p.extend(&o[ff.zero..]);
            cm.path(j, xs[j] as usize & ((1 << lv.d) - 1), &mut ch.p);
        }
        let mut gp = vec![gam.v];
        for i in 0..lv.t {
            gp.push(gp[i] * gam.v);
        }
        let o = (l + 1 < levels) as usize;
        for (p, (e, u)) in a.iter_mut().zip(weights(&xs, &gp[o..], m, lv.d)).enumerate() {
            *e += if o == 1 { u + gp[0] * tz[p] } else { u };
        }
        for _ in 0..if o == 1 { sh.lv[l + 1].k } else { m } {
            let r = ch.send(&sc_msg(&a, &f));
            if r.is_zero() {
                return None;
            }
            a = fold1(&a, r);
            f = fold1(&f, r);
        }
        if let Some(c) = next {
            cm = c;
            msg = fw;
        }
        lap("open");
    }
    tr.laps.extend(laps);
    tr.pads = pads.log;
    tr.g = pads.g;
    Some(ch.p)
}
