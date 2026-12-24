//! Forgers against this crate's own scheme; they use only signatures seen and hash queries.
//! Grafting a subtree under a reused one-time key is the technique of Castelnovi, Martinelli and Prest (ePrint 2018/102).
use crate::{hash::*, profile::*, *}; use std::collections::HashMap;
pub fn first(p: &Params, ak: &Dg, m: &Dg, s: &Sig, k: usize) -> Dg { let pre = index(p, &digest(&s.r, ak, m)) >> p.below(k);
    let r = if k == p.d() { &s.bot[0] } else { &s.segs[k].sel[0] }; node(p, ak[2], k, 0, 0, pre, &r.0, &r.1) }
/// Everything opened so far.
#[derive(Default)] pub struct View { pub lad: HashMap<(usize, u128), (Sig, HashMap<(usize, usize), Sec>)>, pub bot: HashMap<u128, (Sig, HashMap<(usize, usize), (Sec, Blk)>)> }
impl View {
    /// The first signature seen at a node is kept as the template for upper segments; further ones only add secrets.
    pub fn add(&mut self, p: &Params, ak: &Dg, m: &Dg, s: &Sig) { let d = digest(&s.r, ak, m); let idx = index(p, &d);
        for k in 0..p.d() { let e = link(p, &first(p, ak, m, s, k + 1)).0; let t = self.lad.entry((k, idx >> p.below(k + 1))).or_insert((s.clone(), HashMap::new()));
            for j in 0..p.t() { for (i, &e) in e[j].iter().enumerate() { t.1.insert((j + 1, e), s.segs[k].xs[j][i]); } } }
        let t = self.bot.entry(idx).or_insert((s.clone(), HashMap::new())); for j in 0..=p.lp { t.1.insert((j, win(p, &d, j)), s.bot[j]); } }
    /// Exact chance that one link query is valid and covered at ladder (k, at).
    pub fn p_link(&self, p: &Params, k: usize, at: u128) -> f64 { let o = &self.lad[&(k, at)].1;
        (1..=p.t()).map(|j| { let c = (0..p.wd(j)).filter(|&e| o.contains_key(&(j, e))).count(); (0..p.b(j)).map(|i| (c - i) as f64 / p.wd(j) as f64).product::<f64>() }).product::<f64>() / (1u64 << p.g) as f64 }
    /// Exact chance that one digest query is covered.
    pub fn p_bot(&self, p: &Params) -> f64 { let mask = (1 << 2 * p.w) - 1;
        self.bot.values().map(|(_, o)| { let mut a = vec![0.; mask + 1]; a[0] = 1.;
            for j in 1..=p.lp { let mut b = vec![0.; mask + 1]; for v in 0..=mask { if a[v] > 0. { for c in 0..4 { let u = (v << 2 | c) & mask; if o.contains_key(&(j, u)) { b[u] += a[v] / 4.; } } } } a = b; }
            a.iter().sum::<f64>() }).sum::<f64>() / 2f64.powi((p.below(0) + p.g0) as i32) }
    /// One digest trial; rows from layer 'cut' down are fabricated (cut > lp: none).
    pub fn try_bot(&self, p: &Params, ak: &Dg, m: &Dg, r: &Dg, cut: usize) -> Option<Sig> { let d = digest(r, ak, m); let idx = index(p, &d); let (t, o) = self.bot.get(&idx)?;
        let mut bot = vec![([0; 3], [0; 8]); p.lp + 1]; for j in 0..cut.min(p.lp + 1) { bot[j] = *o.get(&(j, win(p, &d, j)))?; }
        for j in (cut..p.lp).rev() { let l = lab(p, &node(p, ak[2], p.d(), j + 1, win(p, &d, j + 1), idx, &bot[j + 1].0, &bot[j + 1].1)); bot[j].1 = blk(&[l; 4]); }
        Some(Sig { r: *r, segs: t.segs.clone(), bot }) }
    /// Graft an own subtree under ladder (k, at). 'open' turns link digits into a segment. Returns the forgery and the number of link trials.
    pub fn graft(&self, p: &Params, ak: &Dg, m: &Dg, k: usize, at: u128, rng: &mut Rng, max: u64, mut open: impl FnMut(&Dg) -> Option<Seg>) -> Option<(Sig, u64)> {
        let mut s = own(p, ak, m, k + 1, at, rng); let t = &self.lad[&(k, at)].0; for j in 0..k { s.segs[j] = t.segs[j].clone(); }
        let b = if k + 1 == p.d() { s.bot[0].1 } else { s.segs[k + 1].sel[0].1 };
        for c in 0..max { if let Some(g) = open(&node(p, ak[2], k + 1, 0, 0, at, &[c, 1, 0], &b)) { s.segs[k] = g;
            if k + 1 == p.d() { s.bot[0].0 = [c, 1, 0] } else { s.segs[k + 1].sel[0].0 = [c, 1, 0] } return Some((s, c + 1)); } } None }
    /// Opening from known secrets; a skipped check is exploited and must be needed.
    pub fn cover(&self, p: &Params, k: usize, at: u128, y: &Dg, skip: Skip) -> Option<Seg> { if (y[0] & ((1 << p.g) - 1) == 0) == (skip == Skip::G) { return None; }
        let (e, _, dis) = link(p, y); if !dis { return None; } let (t, o) = &self.lad[&(k, at)];
        for j in 1..=p.t() { for (i, &e) in e[j - 1].iter().enumerate() { if o.contains_key(&(j, e)) == (skip == Skip::Row(k, p.sel(k) + j, i)) { return None; } } }
        let mut g = t.segs[k].clone(); for j in 1..=p.t() { for (i, e) in e[j - 1].iter().enumerate() { g.xs[j - 1][i] = *o.get(&(j, *e)).unwrap_or(&[0; 3]); } } Some(g) }
    /// Without the distinctness check: repeat one opened node at the first layer j with b = 2, put own labels in block 0 below it.
    pub fn repeat(&self, p: &Params, pid: u64, k: usize, at: u128, y: &Dg) -> Option<Seg> { if y[0] & ((1 << p.g) - 1) != 0 { return None; } let e = link(p, y).0; let (t, o) = &self.lad[&(k, at)];
        let j = (1..p.t()).find(|&j| p.b(j) == 2)?; if e[j - 1][0] != e[j - 1][1] || e[j].iter().any(|&a| a >= 4) { return None; }
        let mut g = t.segs[k].clone(); for a in 1..=j { for i in 0..p.b(a) { g.xs[a - 1][i] = *o.get(&(a, e[a - 1][i]))?; } }
        let want = Code::new(&g.labs[j]).at(e[j - 1][0]);
        for a in (j + 1..=p.t()).rev() { let c = Code::new(if a < p.t() { &g.labs[a] } else { &[] }); g.xs[a - 1].fill([0; 3]);
            for i in 0..p.wd(a) { g.labs[a - 1][i] = lab(p, &node(p, pid, k, p.sel(k) + a, i, at, &[0; 3], &c.at(i))); } }
        let zi = kinv(e[j - 1][0] as u64 ^ 16); for i in 0..8 { let p0 = g.labs[j][i / 2][i % 2]; g.labs[j][4 + i / 2][i % 2] = p0 ^ kmul(p0 ^ want[i], zi); } Some(g) }
}
/// A signature made with the forger's own seed and the victim's pid, through prefix 'pre' of segment k (2^(prefix bits) digest searches).
pub fn own(p: &Params, ak: &Dg, m: &Dg, k: usize, pre: u128, rng: &mut Rng) -> Sig { let mut dev = Device::new(&rng.dg(), 0, p); dev.pid = ak[2];
    let r = loop { let r = grind0(p, &rng.dg(), ak, m); if index(p, &digest(&r, ak, m)) >> p.below(k) == pre { break r; } };
    let cache = dev.gen().2; let c = dev.run_r(&r, ak, m, Opt::default()); Key { dev, ak: *ak, tau: Z, cache }.finish(m, &c, None) }
/// log2 of E[p_link] after r independent uniform openings (exact, layer by layer).
pub fn link_after(p: &Params, r: usize) -> f64 { let ch = |n: usize, k: usize| if k > n { 0. } else { (0..k).map(|i| (n - i) as f64 / (i + 1) as f64).product::<f64>() };
    (1..=p.t()).map(|j| { let (w, b) = (p.wd(j), p.b(j)); let mut a = vec![0.; w + 1]; a[0] = 1.;
        for _ in 0..r { let mut n = vec![0.; w + 1]; for o in 0..=w { for x in 0..=b.min(w - o) { n[o + x] += a[o] * ch(w - o, x) * ch(o, b - x) / ch(w, b); } } a = n; }
        (b..=w).map(|o| a[o] * (0..b).map(|i| (o - i) as f64 / w as f64).product::<f64>()).sum::<f64>().log2() }).sum::<f64>() - p.g as f64 }
/// log2 of the first-moment cover bound averaged over Bin(q, 2^-H).
pub fn pbar(p: &Params, lq: f64) -> f64 { let (q, mi, w) = (lq.exp2(), 2f64.powi(-(p.below(0) as i32)), 4f64.powi(p.w as i32)); let mut l = q * (-mi).ln_1p(); let mut v = vec![];
    for r in 1..(q.min(5000.) as usize + 1) { let r = r as f64; l += ((q - r + 1.) / r * mi / (1. - mi)).ln(); v.push(l + (r.ln() - w.ln() + (p.lp - p.w) as f64 * (0.25 + 0.75 * (r - 1.) / w).ln()).min(0.)); }
    let m = v.iter().cloned().fold(f64::MIN, f64::max); (m + v.iter().map(|x| (x - m).exp()).sum::<f64>().ln()) / 2f64.ln() - p.g0 as f64 }
