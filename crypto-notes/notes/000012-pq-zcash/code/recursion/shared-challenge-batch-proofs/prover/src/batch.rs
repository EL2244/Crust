//! Aggregator and batch verifier.
use crate::{client::*, common::*, field::*, hash::*, pcs::*};

pub struct Orc { pub v: Vec<F>, w: usize, msg: Vec<u64>, lv: Vec<Vec<Dg>>, pub root: Dg }
fn rows_of(p: &Par, len: usize) -> usize { (len + (1 << p.kap) - 1) >> p.kap }
fn chain(level: u64, r: &[Dg], calls: &mut usize) -> Dg { let mut s = r[0]; for (i, c) in r[1..].chunks(2).enumerate() { s = h3(tweak(T_ROOT, level, 0, i as u64), &s, &c[0], c.get(1).unwrap_or(&[0; 4])); *calls += 1; } s }
fn orc(p: &Par, level: u64, mut v: Vec<F>) -> Orc { let e = if level == 8 { 1 } else { 3 }; let rows = rows_of(p, v.len()); let kp = 1 << p.kap; v.resize(rows * kp, F::ZERO); let mut msg = vec![0u64; rows * e * kp + 16];
    for r in 0..rows { for c in 0..kp { msg[(c * rows + r) * e..(c * rows + r + 1) * e].copy_from_slice(&v[r * kp + c].0[..e]); } }
    let (l0, msg) = leaf_keep(&msg, rows * e, p.kap, p.t2 * 3usize.pow(p.e2 as u32), level); let lv = tern(l0, p.e2, level, 0); let root = chain(level, lv.last().unwrap(), &mut 0); Orc { v, w: rows * e, msg, lv, root } }
fn climb(level: u64, s0: u64, mut d: Dg, mut x: usize, path: &[Dg], calls: &mut usize) -> Dg { for (s, c) in path.chunks(2).enumerate() { let mut k = vec![c[0], c[1]]; k.insert(x % 3, d); x /= 3; d = h3(tweak(T_NODE, level, s0 + s as u64, x as u64), &k[0], &k[1], &k[2]); *calls += 1; } d }
fn leaf(level: u64, x: usize, col: &[u64], sp: Option<(&[Dg; 2], &Dg)>, calls: &mut usize) -> Dg { let mut b: Vec<u64> = vec![]; let mut st;
    if let Some((s, pre)) = sp { st = s[0]; b.extend(pre); b.extend(col); b.resize(((b.len() + 11) & !7) - 4, 0); b.extend(s[1]); } else { st = [0; 4]; let n = col.len().min(4); st[..n].copy_from_slice(&col[..n]); b.extend(&col[n..]); }
    b.resize(((b.len() + 7) & !7).max(8), 0); for (c, m) in b.chunks(8).enumerate() { st = h(tweak(T_LEAF, level, c as u64, x as u64), &st, m.try_into().unwrap()); *calls += 1; } st }
const LC: u64 = 9; // level of the tree over column digests
#[derive(Clone)] pub enum Slot { In(Vec<Open>), Out(Vec<Dg>) }
#[derive(Clone)] pub struct Proof { pub xs: Vec<Dg>, pub r0: Dg, pub ctr: Vec<u64>, pub roots: Vec<Dg>, pub grp: Vec<u64>, pub ng: usize, pub ab: Vec<F>, pub ood: F, pub ood0: F, pub n1: u64, pub alive: u128, pub slots: Vec<Slot>, pub cpath: Vec<Vec<Dg>>,
    pub v: Vec<F>, pub sc: Vec<F>, pub f: Vec<F>, pub n2: u64, pub op: Vec<Vec<(Vec<u64>, Vec<Dg>)>> }
fn lg(n: usize) -> usize { n.next_power_of_two().trailing_zeros() as usize }
fn act(grp: &[u64], alive: u128, i: usize) -> bool { grp[i] < 128 && alive >> grp[i] & 1 == 1 }
struct Ch { q: Pub4, s: Pub5, r: F, om: Vec<F>, gam: Vec<F>, zeta: Vec<F>, zeta0: Vec<F>, pos: Vec<usize>, gp: Vec<F>, mu: F }
fn cvals(p: &Par, seed: &Dg, pos: &[usize]) -> Vec<Vec<u64>> { let (c, lc) = pin_c(p, seed); pos.iter().map(|&x| { let mut v = column(&c, 32, &tensor(x as u64, lc)[..p.s0 + 1]); v[WU] = 1; v.truncate(WD); v }).collect() }
fn oodw(p: &Par, len: usize, z: &[F]) -> Vec<F> { pows(z[0], rows_of(p, len)).iter().flat_map(|s| tens(z[1], p.kap, *s)).collect() }
fn tw(c: &Ch, i: usize, m: usize) -> [F; 64] { let mut e = [c.gp[i] * [F::ONE, c.mu, c.mu * c.mu][m]; 64]; for j in 1..64 { e[j] = ifrob(1, e[j - 1]); } e }
/// weights on the eight oracles and the claimed value; gq[i][q] = folded column of client i
fn weights(p: &Par, c: &Ch, pf: &Proof, d: &[F], gq: &[Vec<F>], zq: &[Vec<u64>]) -> (Vec<Vec<F>>, F) { let n = pf.xs.len(); let l = p.lens(); let o = p.poff(); let dp = pows(d[0], 68 + p.t); let dg = pows(d[1], pf.ng + 1);
    let mut w: Vec<Vec<F>> = l.iter().map(|x| vec![F::ZERO; rows_of(p, n * x) << p.kap]).collect(); let lh = lagp(HL, c.r);
    let mut val = dot(&dp[..64], &pf.v) + dp[65] * pf.ood + dp[66] * pf.ood0; let mut w0: Vec<F> = oodw(p, n * p.zl(), &c.zeta0).iter().map(|x| *x * dp[66]).collect();
    let mut tz = vec![F::ZERO; p.zl()]; for (q, &x) in c.pos.iter().enumerate() { for (a, t) in tz.iter_mut().zip(tensor(x as u64, p.lk() + 1)) { *a += dp[67 + q].mulk(t); } }
    for i in 0..n { if !act(&pf.grp, pf.alive, i) { continue; } let a = dp[64] * c.gp[i]; let b = dg[pf.grp[i] as usize + 1] * c.gam[i];
        for r in 0..4 { for k in 0..l[r] { w[r][i * l[r] + k] = a * c.s.mw[o[r] + k]; } }
        let m2 = c.gp[i] * c.mu * c.mu; for k in 0..l[3] { w[3][i * l[3] + k] += m2 * c.q.lam[3][k]; }
        for m in 0..3 { let e = tw(c, i, m); for j in 0..64 { w[4][i * 192 + m * 64 + j] = dp[j] * e[j] + a * c.s.sy[m * 64 + j]; } }
        for k in 0..HL { w[5][i * 64 + k] = b * dp[66] * lh[k] + if k < M { a } else { F::ZERO }; }
        val += a * (c.s.v0 + dotk(&c.s.vx, &pf.xs[i])) + b * dot(&dp[67..], &gq[i]) + c.gp[i] * dotk(&dp[67..], &zq[i]);
        for k in 0..p.zl() { w0[i * p.zl() + k] += c.gp[i] * tz[k]; } }
    let u: Vec<F> = c.om.iter().zip(&tz).map(|(x, t)| *x * dp[66] + *t).collect();
    let mut w7: Vec<F> = oodw(p, pf.ng * p.k(), &c.zeta).iter().map(|x| *x * dp[65]).collect();
    for g in 0..pf.ng { if pf.alive >> g & 1 == 1 { for k in 0..p.k() { w7[g * p.k() + k] += dg[g + 1] * u[k]; } } } w.push(w7); w.push(w0); (w, val) }
fn cpos(p: &Par, x: usize) -> (usize, usize) { let j = x / p.sub(); (j, j / p.cp * 3usize.pow(p.f() as u32) + j % p.cp) }
#[derive(Default, Debug)] pub struct Stats { pub client_s: [f64; 10], pub up: usize, pub agg_leaf_s: f64, pub agg_shared_s: f64, pub grind_s: f64, pub tries: u64 }
/// drop(i, step): client i is silent from step on (0 pin, 1..7 messages, 8 opening). filter = the aggregator checks natively; tamper edits messages.
pub fn run(p: &Par, cl: &mut [Client], caps: &[Vec<Dg>], ng: usize, drop: &dyn Fn(usize, usize) -> bool, filter: bool, tamper: &dyn Fn(usize, usize, &mut Vec<F>), st: &mut Stats) -> Proof { run_retry(p, cl, caps, ng, false, drop, filter, tamper, st).swap_remove(0) }
/// retry = repeat steps 8 to 10 with groups of one for admitted slots that are not live (drop step 9 = silent at the retry)
pub fn run_retry(p: &Par, cl: &mut [Client], caps0: &[Vec<Dg>], ng: usize, retry: bool, drop: &dyn Fn(usize, usize) -> bool, filter: bool, tamper: &dyn Fn(usize, usize, &mut Vec<F>), st: &mut Stats) -> Vec<Proof> {
    let zc = vec![[0u64; 4]; p.caps()]; let caps: Vec<&Vec<Dg>> = caps0.iter().map(|c| if c.len() == p.caps() { c } else { &zc }).collect();
    let n = cl.len(); let l = p.lens(); let mut tr = Tr::new(); let xs: Vec<Dg> = cl.iter().map(|c| c.x).collect(); let mut t0 = Instant::now();
    macro_rules! lap { ($f:expr) => { $f += t0.elapsed().as_secs_f64(); t0 = Instant::now(); } }
    let mut col = vec![[0u64; 4]; p.caps()]; let z = col.clone();
    for i in (0..n).step_by(2) { let s = col.clone(); nodes([&s, caps[i], caps.get(i + 1).copied().unwrap_or(&z)], 1, tweak(T_ACC, 0, i as u64 / 2, 0), &mut col); } lap!(st.agg_leaf_s);
    let mut l0 = vec![[0u64; 4]; p.t * 3usize.pow(p.f() as u32)]; for j in 0..p.caps() { l0[cpos(p, j * p.sub()).1] = col[j]; }
    let ct = tern(l0, p.f(), LC, 0); let r0 = chain(LC, ct.last().unwrap(), &mut 0);
    tr.absorb(&p.words()); tr.absorb(&[n as u64]); tr.absorb(&xs.concat()); tr.absorb(&r0); st.up += p.caps() * 32;
    let mut live: Vec<bool> = (0..n).map(|i| caps0[i].len() == p.caps()).collect(); let cs = tr.sq(0); let mut v0 = vec![F::ZERO; n * p.zl()]; lap!(st.agg_shared_s);
    for i in 0..n { match if !live[i] || drop(i, 0) { None } else { cl[i].pin(&cs) } { None => live[i] = false, Some(z) => { let mut m = z.iter().map(|&a| F::k(a)).collect(); tamper(i, 0, &mut m); let m: Vec<F> = m; if m.len() == p.zl() { v0[i * p.zl()..(i + 1) * p.zl()].copy_from_slice(&m) } else { live[i] = false } } } } st.up += 8 * p.zl(); lap!(st.client_s[9]);
    let o0 = orc(p, 8, v0); tr.absorb(&o0.root); let zeta0 = tr.ch(2); let ood0 = dot(&oodw(p, n * p.zl(), &zeta0), &o0.v); tr.absorb_f(&[ood0]); lap!(st.agg_leaf_s);
    let mut os: Vec<Orc> = vec![]; let mut chs = vec![tr.ch(8 + p.d3 + p.d4)]; let mut us = vec![vec![]; n]; let mut ctr = vec![]; assert!(ng <= p.gmax || !filter); lap!(st.agg_shared_s);
    for r in 1..=7 { let mut v = vec![F::ZERO; if r < 7 { n * l[r - 1] } else { 0 }];
        for i in 0..n { if !live[i] { continue; } let m = if drop(i, r) { None } else { cl[i].round(&chs[r - 1]) };
            match m { None => live[i] = false, Some(mut m) => { tamper(i, r, &mut m); if m.len() != if r < 7 { l[r - 1] } else { p.k() } { live[i] = false } else if r < 7 { v[i * l[r - 1]..(i + 1) * l[r - 1]].copy_from_slice(&m) } else { us[i] = m } } } }
        st.up += 24 * if r < 6 { l[r - 1] } else if r == 6 { HL } else { p.k() }; lap!(st.client_s[r]);
        if r < 7 { let o = orc(p, r as u64, v); lap!(st.agg_leaf_s);
            for c in 0.. { let mut t = tr.clone(); t.absorb(&[&o.root[..], &[c]].concat()); let ch = t.ch(if r == 5 { 2 } else { 1 }); // redraw on a public abort
                if (r != 4 || zk_ok(&pub4(p, &chs[0], &[chs[1][0], chs[2][0], chs[3][0], ch[0]]))) && (r != 6 || !fold_w(ch[0])[M].is_zero()) { tr = t; chs.push(ch); ctr.push(c); break; } } os.push(o); lap!(st.agg_shared_s); } }
    let q = pub4(p, &chs[0], &[chs[1][0], chs[2][0], chs[3][0], chs[4][0]]); let s = pub5(p, &q, chs[5][0], chs[5][1]); let r = chs[6][0]; let om = omega_r(p, &q, &s, r); let lh = lagp(HL, r); lap!(st.agg_shared_s);
    // admission: private spot check (not part of the proof)
    let fw = fold_w(r); let good = |i: usize, o: &[Open], pos: &[usize]| o.len() == pos.len() && o.iter().zip(pos).all(|(a, &x)| a.col.len() == WD && a.path.len() == 2 * p.e && climb(LV0, 0, leaf(LV0, x, &a.col, Some((&a.salt, &xs[i])), &mut 0), x, &a.path, &mut 0) == caps[i][x / p.sub()]);
    let coins = prg(&os_rand(), 0, 8);
    if filter { let sp: Vec<usize> = (0..SPOT).map(|j| (coins[j] % p.n() as u64) as usize).collect(); let cv = cvals(p, &cs, &sp); let tq: Vec<Vec<u64>> = sp.iter().map(|&x| tensor(x as u64, p.lk() + 1)).collect(); lap!(st.agg_shared_s);
        let so: Vec<_> = (0..n).map(|i| if live[i] { cl[i].open(&sp) } else { None }).collect(); st.up += SPOT * (WD * 8 + 64 + 64 * p.e); lap!(st.client_s[8]);
        for i in 0..n { live[i] = so[i].as_ref().map_or(false, |o| good(i, o, &sp) && (0..SPOT).all(|j| dotk(&us[i], &tq[j]) == dotk(&fw, &o[j].col) && dotk(&o0.v[i * p.zl()..(i + 1) * p.zl()], &tq[j]) == F::k(kdot(&cv[j], &o[j].col)))); } }
    let mut ab = vec![F::ZERO; 2 * n]; let mut grp = vec![255u64; n]; let mut cnt = 0; let o = p.poff();
    let mut ord: Vec<usize> = (0..n).collect(); if p.shuffle { let r = prg(&os_rand(), 1, n + 8); for i in (1..n).rev() { ord.swap(i, (r[i] % (i as u64 + 1)) as usize); } }
    for i in ord { if !live[i] { continue; } let y = &os[4].v[i * 192..]; let (a, b, c) = (fsum(&y[..64]), fsum(&y[64..128]), fsum(&y[128..192])); let hh = &os[5].v[i * 64..];
        let sv = (0..4).fold(s.v0 + dotk(&s.vx, &xs[i]) + dot(&s.sy, y), |t, r| t + dot(&s.mw[o[r]..o[r + 1]], &os[r].v[i * l[r]..]));
        let ok = a * b + c == dot(&q.lam[3], &os[3].v[i * l[3]..]) && hh[..M].iter().fold(F::ZERO, |t, v| t + *v) == sv && dot(&lh, hh) == dot(&om, &us[i]);
        if (ok && !(0..n).any(|j| grp[j] != 255 && xs[j] == xs[i])) || !filter { grp[i] = (cnt % ng) as u64; cnt += 1; ab[2 * i] = a; ab[2 * i + 1] = b; } }
    let (tr7, mut ng, mut o0, mut out) = (tr, ng, o0, vec![]); let mut keep = Some((q, s, om));
    for att in 0..2 { let mut tr = tr7.clone(); let (q, s, om) = keep.take().unwrap(); let zeta0 = zeta0.clone();
    tr.absorb(&[ng as u64]); tr.absorb(&pack(&grp)); tr.absorb_f(&ab); let gam = eq_table(&tr.ch(lg(n)), F::ONE);
    let mut uu = vec![F::ZERO; ng * p.k()]; for i in 0..n { if grp[i] < 128 { for (a, b) in uu[grp[i] as usize * p.k()..].iter_mut().zip(&us[i]) { *a += gam[i] * *b; } } } lap!(st.agg_leaf_s);
    let o7 = orc(p, 7, uu); tr.absorb(&o7.root); let zeta = tr.ch(2); let ood = dot(&oodw(p, ng * p.k(), &zeta), &o7.v); tr.absorb_f(&[ood]); os.push(o7); os.push(o0);
    lap!(st.agg_shared_s); let n1 = tr.grind(p.g + lg(ng) as u32); st.tries += n1; lap!(st.grind_s); let pos = tr.pos(p.t, p.cp * p.sub()); let cv = cvals(p, &cs, &pos); let tq: Vec<Vec<u64>> = pos.iter().map(|&x| tensor(x as u64, p.lk() + 1)).collect();
    let pr = pows(F([coins[4], coins[5], coins[6]]), p.t); let mut tz = vec![F::ZERO; p.zl()]; for q in 0..p.t { for (a, t) in tz.iter_mut().zip(&tq[q]) { *a += pr[q].mulk(*t); } } lap!(st.agg_shared_s);
    let ops: Vec<Option<Vec<Open>>> = (0..n).map(|i| if grp[i] < 128 && !drop(i, 8 + att) { cl[i].open(&pos) } else { None }).collect(); st.up += p.t * (WD * 8 + 64 + 64 * p.e); lap!(st.client_s[8]);
    let ops: Vec<_> = ops.into_iter().enumerate().map(|(i, o)| o.filter(|o| !filter || good(i, o, &pos))).collect();
    let mut alive = u128::MAX >> (128 - ng); let mut gs = vec![vec![F::ZERO; p.t]; ng]; let mut gq = vec![vec![]; n]; let mut zq = vec![vec![]; n];
    for i in 0..n { if grp[i] < 128 { match &ops[i] { None => alive &= !(1 << grp[i]), Some(o) => for (q, a) in o.iter().enumerate() { let g = dotk(&fw, &a.col); gq[i].push(g); zq[i].push(kdot(&cv[q], &a.col)); gs[grp[i] as usize][q] += gam[i] * g; } }
        if filter && ops[i].is_some() && dotk(&pr, &zq[i]) != dot(&tz, &os[7].v[i * p.zl()..]) { alive &= !(1 << grp[i]); } } } lap!(st.agg_leaf_s);
    if filter { for (q, &x) in pos.iter().enumerate() { let t = tensor(x as u64, p.lk()); for g in 0..ng { if dotk(&os[6].v[g * p.k()..], &t) != gs[g][q] { alive &= !(1 << g); } } } }
    let slots = (0..n).map(|i| if act(&grp, alive, i) { Slot::In(ops[i].clone().unwrap()) } else { Slot::Out(pos.iter().map(|x| caps[i][x / p.sub()]).collect()) }).collect();
    let cpath = pos.iter().map(|&x| tpath(&ct, cpos(p, x).1)).collect();
    tr.absorb(&[alive as u64, (alive >> 64) as u64]); let c2 = tr.ch(lg(n) + 1); let c = Ch { q, s, r, om, gam, zeta, zeta0, pos, gp: eq_table(&c2[1..], F::ONE), mu: c2[0] }; lap!(st.agg_shared_s);
    let mut v = vec![F::ZERO; 64]; for i in 0..n { if act(&grp, alive, i) { for m in 0..3 { let e = tw(&c, i, m); for j in 0..64 { v[j] += e[j] * os[4].v[i * 192 + m * 64 + j]; } } v[0] += c.gp[i] * c.mu * c.mu * dot(&c.q.lam[3], &os[3].v[i * l[3]..]); } }
    tr.absorb_f(&v); let d = tr.ch(2);
    let mut pf = Proof { xs: xs.clone(), r0, ctr: ctr.clone(), roots: os.iter().map(|o| o.root).collect(), grp: grp.clone(), ng, ab: ab.clone(), ood, ood0, n1, alive, slots, cpath, v, sc: vec![], f: vec![], n2: 0, op: vec![] };
    let (w, _) = weights(p, &c, &pf, &d, &gq, &zq); let kp = 1 << p.kap; let mut w = w.concat(); let mut f: Vec<F> = os.iter().flat_map(|o| o.v.iter().cloned()).collect();
    while f.len() > kp { if f.len() / kp % 2 == 1 { let m = f.len() + kp; f.resize(m, F::ZERO); w.resize(m, F::ZERO); } let (mut h0, mut h2) = (Wide::zero(), Wide::zero()); let hr = f.len() / kp / 2;
        for r in 0..hr { for k in 2 * r * kp..(2 * r + 1) * kp { h0.acc(f[k].wide(&w[k])); h2.acc((f[k] + f[k + kp]).wide(&(w[k] + w[k + kp]))); } }
        let m = [h0.red(), h2.red()]; tr.absorb_f(&m); pf.sc.extend(m); let x = tr.ch(1)[0];
        for t in [&mut f, &mut w] { for r in 0..hr { for k in 0..kp { let (a, b) = (t[2 * r * kp + k], t[(2 * r + 1) * kp + k]); t[r * kp + k] = a + x * (a + b); } } t.truncate(hr * kp); } } lap!(st.agg_leaf_s);
    tr.absorb_f(&f); pf.f = f; lap!(st.agg_shared_s); pf.n2 = tr.grind(p.g1()); st.tries += pf.n2; lap!(st.grind_s); let p2 = tr.pos(p.t2, 3usize.pow(p.e2 as u32));
    pf.op = p2.iter().map(|&x| os.iter().map(|o| (o.msg[x * o.w..(x + 1) * o.w].to_vec(), tpath(&o.lv, x))).collect()).collect(); lap!(st.agg_shared_s); out.push(pf);
    let mut cnt = 0; for i in 0..n { if grp[i] < 128 && !act(&grp, alive, i) && cnt < p.gmax as u64 { grp[i] = cnt; cnt += 1 } else { grp[i] = 255 } }
    if !retry || cnt == 0 { break; } ng = cnt as usize; o0 = os.pop().unwrap(); os.pop(); keep = Some((c.q, c.s, c.om)); } let _ = t0; out }
fn os_rand() -> Dg { use std::io::Read; let mut b = [0u8; 32]; std::fs::File::open("/dev/urandom").unwrap().read_exact(&mut b).unwrap(); unsafe { std::mem::transmute(b) } }
fn pack(g: &[u64]) -> Vec<u64> { g.chunks(8).map(|c| c.iter().rev().fold(0, |s, v| s << 8 | v)).collect() }
#[derive(Default, Debug)] pub struct Calls { pub leaf: usize, pub column: usize, pub per_slot_tr: usize, pub shared: usize, pub oracles: usize, pub f_clear: usize, pub pin_xof: usize }
/// Returns the accepted statements.
pub fn verify(p: &Par, pf: &Proof, k: &mut Calls) -> Option<Vec<Dg>> { macro_rules! need { ($e:expr) => { if !($e) { return None; } } }
    let n = pf.xs.len(); let l = p.lens(); need!(n >= 1 && n <= 2048 && pf.roots.len() == 8 && pf.grp.len() == n && pf.ab.len() == 2 * n && pf.slots.len() == n && pf.ng >= 1 && pf.ng <= p.gmax && p.ok() && pf.ctr.len() == 6 && rows_of(p, n * p.zl()) < 8000 && (pf.ng == 128 || pf.alive >> pf.ng == 0) && pf.v.len() == 64 && pf.f.len() == 1 << p.kap && pf.cpath.len() == p.t && pf.op.len() == p.t2);
    need!(pf.grp.iter().all(|&g| g == 255 || g < pf.ng as u64)); need!(!p.seeded || (0..pf.ng as u64).all(|g| pf.grp.iter().filter(|&&x| x == g).count() <= 1));
    let mut tr = Tr::new(); tr.absorb(&p.words()); tr.absorb(&[n as u64]); let c0 = tr.calls; tr.absorb(&pf.xs.concat()); k.per_slot_tr += tr.calls - c0; tr.absorb(&pf.r0);
    let cs = tr.sq(0); tr.absorb(&pf.roots[7]); let zeta0 = tr.ch(2); tr.absorb_f(&[pf.ood0]);
    let mut chs = vec![tr.ch(8 + p.d3 + p.d4)]; for r in 1..7 { tr.absorb(&[&pf.roots[r - 1][..], &[pf.ctr[r - 1]]].concat()); chs.push(tr.ch(if r == 5 { 2 } else { 1 })); }
    tr.absorb(&[pf.ng as u64]); let c0 = tr.calls; tr.absorb(&pack(&pf.grp)); tr.absorb_f(&pf.ab); k.per_slot_tr += tr.calls - c0; let gam = eq_table(&tr.ch(lg(n)), F::ONE);
    tr.absorb(&pf.roots[6]); let zeta = tr.ch(2); tr.absorb_f(&[pf.ood]); need!(tr.pow(pf.n1, p.g + lg(pf.ng) as u32)); let pos = tr.pos(p.t, p.cp * p.sub());
    let r = chs[6][0]; let fw = fold_w(r); let mut gq = vec![vec![]; n]; let mut zq = vec![vec![]; n]; let cv = cvals(p, &cs, &pos); k.pin_xof += if p.seeded { (2 * (p.s0 + 1) + 7) / 8 } else { (p.s0 + 1) * 4 }; let mut cap = vec![vec![]; n + 1]; cap[n] = vec![[0u64; 4]; p.t];
    for i in 0..n { match (&pf.slots[i], act(&pf.grp, pf.alive, i)) { (Slot::Out(c), false) => { need!(c.len() == p.t); cap[i] = c.clone() }
        (Slot::In(o), true) => { need!(o.len() == p.t); for (q, a) in o.iter().enumerate() { need!(a.col.len() == WD && a.path.len() == 2 * p.e); gq[i].push(dotk(&fw, &a.col)); zq[i].push(kdot(&cv[q], &a.col));
            let d = leaf(LV0, pos[q], &a.col, Some((&a.salt, &pf.xs[i])), &mut k.leaf); cap[i].push(climb(LV0, 0, d, pos[q], &a.path, &mut k.leaf)); } } _ => return None } }
    let mut sr = vec![]; for q in 0..p.t { let (j, y) = cpos(p, pos[q]); let mut s = [0; 4]; for i in (0..n).step_by(2) { s = h3(tweak(T_ACC, 0, i as u64 / 2, j as u64), &s, &cap[i][q], &cap[i + 1][q]); k.column += 1; }
        need!(pf.cpath[q].len() == 2 * p.f()); sr.push(climb(LC, 0, s, y, &pf.cpath[q], &mut k.shared)); }
    need!(chain(LC, &sr, &mut k.shared) == pf.r0);
    tr.absorb(&[pf.alive as u64, (pf.alive >> 64) as u64]); let c2 = tr.ch(lg(n) + 1);
    let q = pub4(p, &chs[0], &[chs[1][0], chs[2][0], chs[3][0], chs[4][0]]); let s = pub5(p, &q, chs[5][0], chs[5][1]); let om = omega_r(p, &q, &s, r);
    let c = Ch { q, s, r, om, gam, zeta, zeta0, pos, gp: eq_table(&c2[1..], F::ONE), mu: c2[0] };
    let mut e = F::ZERO; for i in 0..n { if act(&pf.grp, pf.alive, i) { let (a, b) = (pf.ab[2 * i], pf.ab[2 * i + 1]); e += c.gp[i] * (a + c.mu * (b + c.mu * a * b)); } } need!(fsum(&pf.v) == e);
    tr.absorb_f(&pf.v); let d = tr.ch(2); let (w, mut val) = weights(p, &c, pf, &d, &gq, &zq); let w = w.concat(); let kp = 1 << p.kap; let nr = w.len() / kp; need!(pf.sc.len() == 2 * lg(nr));
    let mut xs = vec![]; for m in pf.sc.chunks(2) { tr.absorb_f(m); let x = tr.ch(1)[0]; val = m[0] + x * (val + m[1]) + x * x * m[1]; xs.push(x); }
    let eq = eq_table(&xs, F::ONE); need!((0..nr).fold(F::ZERO, |s, r| s + eq[r] * dot(&w[r * kp..(r + 1) * kp], &pf.f)) == val);
    let c0 = tr.calls; tr.absorb_f(&pf.f); k.f_clear += tr.calls - c0; need!(tr.pow(pf.n2, p.g1())); let p2 = tr.pos(p.t2, 3usize.pow(p.e2 as u32)); let mut sr = vec![vec![]; 8];
    for (q, &x) in p2.iter().enumerate() { need!(pf.op[q].len() == 8); let (mut s, mut r) = (F::ZERO, 0);
        for (o, (col, path)) in pf.op[q].iter().enumerate() { let e = if o == 7 { 1 } else { 3 }; need!(col.len() == e * rows_of(p, if o < 6 { n * l[o] } else if o == 6 { pf.ng * p.k() } else { n * p.zl() }) && path.len() == 2 * p.e2);
            for v in col.chunks(e) { s += eq[r] * if e == 1 { F::k(v[0]) } else { F([v[0], v[1], v[2]]) }; r += 1; } let d = leaf(o as u64 + 1, x, col, None, &mut k.oracles); sr[o].push(climb(o as u64 + 1, 0, d, x, path, &mut k.oracles)); }
        need!(s == dotk(&pf.f, &tensor(x as u64, p.kap))); }
    for o in 0..8 { need!(chain(o as u64 + 1, &sr[o], &mut k.oracles) == pf.roots[o]); }
    k.shared += tr.calls - k.per_slot_tr - k.f_clear; Some((0..n).filter(|&i| act(&pf.grp, pf.alive, i)).map(|i| pf.xs[i]).collect()) }
