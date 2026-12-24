//! Tile certificates: the sorted tile holds the same keys as the chain segment that consensus keeps.
pub mod recursion; pub mod shard; pub mod native;
use base::*; use prover::circuit::*; use recursion::*; use shard::*; use payment::{ledger::*, proofs::CertFn, schedule::{self, Params}, tile::*, tree::pads};
/// s = subtree height of a shard, k = arity; shapes of shard, combiner, wrap, terminal wrap
#[derive(Clone)] pub struct Config { pub s: usize, pub k: usize, pub sh: [&'static str; 4] }
pub const FULL: Config = Config { s: 8, k: 9, sh: ["15,52,1,0,0,0,260,6,12,96,18,4,11,51,18,4,10,34,15@128", "15,51,1,0,0,0,480,6,12,118,18,4,11,58,18,4,10,38,15@129", "12,52,1,0,0,0,440,6,15,35,24,5,15,22,22@130", "11,52,1,0,0,1,400,6,14,36,19,4,14,23,21@131"] };
/// insecure shapes for tests
pub const TEST: Config = Config { s: 2, k: 3, sh: ["7,64,1,0,0,0,8,6,8,8,0,6,4,4,0@132", "12,64,1,0,0,0,256,6,12,8,0,6,7,4,0@133", "12,64,1,0,0,0,64,6,10,8,0,6,5,4,0@134", "11,64,1,0,0,1,40,6,9,8,0,6,4,4,0@135"] };
pub const MAX_HEIGHT: u64 = 12; pub const TERM: usize = 8;
pub struct Certifier { pub cfg: Config, pub r: Registry }
/// The product test's two challenges (gamma, delta) in GF(2^192): a 256-bit key maps to gamma + its low 192 bits + delta * its top word.
pub fn gamma(n: &schedule::Node, root: &Dg, e: &[(Dg, u64)], closing: &Dg) -> [u64; 6] { let r = if on("cert.n.gamma.root") { root } else { &Z };
    words(&shake("tile", &bytes(&[&[n.id, n.a, n.b, n.slot as u64, e[0].1, e[1].1][..], &e[0].0, &e[1].0, closing, r].concat()), 48)).try_into().unwrap() }
impl Certifier {
    pub fn new(cfg: Config) -> Certifier { let sh = cfg.sh.map(Shape::parse); let mut c = Cx::new(Mode::Setup, &sh[0]); shard(&mut c, cfg.s, &Job::default()); let n = c.n.clone(); let nd = |i: usize, k, ch, two, ib| Node { sh: sh[i].clone(), k, ch, two, ib };
        let mut r = registry(c.finish().1.unwrap(), vec![(2, nd(1, cfg.k, 1, false, 2)), (3, nd(1, cfg.k, 2, true, 2)), (4, nd(2, 1, 2, true, 2)), (5, nd(2, 1, 1, false, 2)), (TERM, nd(3, 1, 4, true, 3))]); r.n[1] = n; Certifier { cfg, r } }
    pub fn count(&self, groups_in: u64) -> u64 { groups_in.div_ceil(groups(self.cfg.s) as u64).max(1) }
    /// Independent jobs. inp: chain keys, each epoch padded to whole groups; arr: the tile's sorted array with its leading zero.
    pub fn jobs(&self, mut st: Dg, inp: &[Key], arr: &[Key], g: [u64; 6]) -> Vec<Job> { let (m, n) = (keys(self.cfg.s), 8 * groups(self.cfg.s));
        (0..self.count(inp.len() as u64 / 8) as usize).map(|i| { let cut = |v: &[Key], a: usize, l: usize| v[a.min(v.len())..(a + l).min(v.len())].to_vec(); let mut x = cut(inp, i * n, n); x.resize(n, KMAX);
            let j = Job { st, out: cut(arr, i * m, m + 1), g, ..Default::default() }; st = absorb(st, &x); Job { inp: x, ..j } }).collect() }
    pub fn prove(&self, j: &Job, force: bool) -> Option<Agg> { let ci = self.r.c[1].as_ref()?; let mut c = Cx::new(Mode::Witness, &ci.sh); let pay = shard(&mut c, self.cfg.s, j); failed(); if !c.ok && !force { return None; }
        Some(Agg { proof: prover::prove::prove_dbg(ci, &ci.vk, c.finish().0, &Z, false, &mut Default::default())?, pay, acc: vec![], id: 1, height: 0 }) }
    pub fn merge(&self, v: &[Agg], force: bool) -> Option<Agg> { let k = self.cfg.k; step(&self.r, 2 + (v[0].id > 1) as usize, &(0..k).map(|i| &v[i.min(v.len() - 1)]).collect::<Vec<_>>(), &vec![1; v.len()], 1 + v.iter().map(|a| a.height).max()?, force) }
    pub fn finish(&self, mut v: Vec<Agg>, force: bool) -> Option<Vec<u8>> { while v.len() > 1 { v = v.chunks(self.cfg.k).map(|c| self.merge(c, force)).collect::<Option<_>>()?; }
        let w = step(&self.r, 4 + (v[0].id == 1) as usize, &[&v[0]], &[], v[0].height + 1, force)?; let t = step(&self.r, TERM, &[&w], &[], w.height + 1, force)?; Some(bytes(&[&[t.height][..], &t.pay, &t.acc, &t.proof].concat())) }
    /// A builder's inputs from the archive.
    pub fn input(ch: &Chain, n: &schedule::Node) -> Vec<Key> { let mut v = vec![]; for e in ch.ar.filed.range(n.a..n.b) { v.extend(e.1.iter().map(|x| ext(&ch.p, x, n))); v.resize((v.len() + 7) / 8 * 8, KMAX); } v }
    pub fn certify(&self, ch: &mut Chain, id: u64) -> Option<Cert> { let (t, n) = (ch.build(id), ch.p.node(id)); let e = ch.ends(&n); let g = gamma(&n, &t.rec.root, &e, &ch.hash[ch.p.closed(n.b - 1) as usize - 1]);
        let v = self.jobs(e[0].0, &Self::input(ch, &n), &t.arr, g).iter().map(|j| self.prove(j, false)).collect::<Option<_>>()?; Some(Cert { id, root: t.rec.root, proof: self.finish(v, false)? }) }
    pub fn verify(&self, p: &Params, n: &schedule::Node, root: &Dg, e: &[(Dg, u64)], closing: &Dg, b: &[u8]) -> bool { let (w, al) = (words(b), 3 * self.r.node[TERM].as_ref().unwrap().1.len());
        if !need("cert.n.length", b.len() % 8 == 0) || w.len() < 1 + PAY + al || b.len() > 81920 || w[0] > 15 || w[PAY] > 63 { return false; } let y = &w[1..1 + PAY]; let (gi, lv) = (e[1].1 - e[0].1, y[36] as usize);
        let fill = self.count(gi) * groups(self.cfg.s) as u64 - gi; let pad = pads(D_TILE, lv.max(p.dtile)); let up = |x: &[u64], a: usize| (a..lv.max(p.dtile)).fold(x.try_into().unwrap(), |x: Dg, l| h3(app(D_TILE, l as u64 + 1), &x, &pad[l], &pad[l]));
        need("cert.n.height", w[0] <= MAX_HEIGHT) && need("cert.n.start", y[..4] == e[0].0) && need("cert.n.end", y[4..8] == absorb(e[1].0, &vec![KMAX; 8 * fill as usize])) && need("cert.n.root", up(&y[8..12], lv) == up(root, p.dtile))
            && need("cert.n.first", y[16..20] == [0; 4]) && need("cert.n.last", y[20..24] == KMAX) && need("cert.n.product", y[24..27] == y[27..30]) && need("cert.n.nonzero", y[24..27] != [0; 3]) && need("cert.n.gamma", y[30..36] == gamma(n, root, e, closing))
            && verify_agg(&self.r, &Agg { proof: w[1 + PAY + al..].to_vec(), pay: y.to_vec(), acc: w[1 + PAY..1 + PAY + al].to_vec(), id: TERM, height: w[0] }) }
    /// for Real.cert
    pub fn plug(self: &std::sync::Arc<Self>) -> CertFn { let s = self.clone(); Box::new(move |p, n, r, e, c, b| s.verify(p, n, r, e, c, b)) }
}
