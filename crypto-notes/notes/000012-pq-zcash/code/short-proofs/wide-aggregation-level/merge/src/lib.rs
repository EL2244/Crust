//! The registry design's tree of merges, with wide or narrow merge proofs.
#[path = "../../../../shared/blake3-proof/stamp/src/tree.rs"] pub mod tree;
pub mod recursion; pub mod wallet;
use base::*; use prover::circuit::*; use recursion::*; pub use tree::Tree;
/// nb,rows,lanes,zk,ns,bin,nfin,(k,d,t,g)*. The last three are the design's.
pub const WIDE: &str = "17,100,1,0,0,0,784,7,10,323,16,4,9,109,15,4,7,69,13";
pub const DOWN: &str = "14,100,1,0,0,0,160,7,11,78,17,4,10,45,16,3,9,35,13";
pub const NARROW_64: &str = "17,52,1,0,0,0,784,6,12,211,16,5,11,68,15,4,9,48,14";
pub const NARROW_32: &str = "16,52,1,0,0,0,784,6,11,211,16,4,10,85,15,4,10,42,14";
pub const NARROW_DOWN: &str = "14,52,1,0,0,0,296,6,11,97,17,4,9,63,15,3,9,39,15";
pub const NARROW_16: &str = "15,52,1,0,0,0,392,6,12,107,19,4,12,46,20,4,12,28,18";
pub const PAIR: &str = "12,52,1,0,0,0,404,6,13,46,21,5,13,25,20";
pub const FINAL: &str = "11,52,1,0,0,1,416,6,14,35,20,4,13,25,21";
/// merge: shape of first merges (of first[g] wallet proofs of group g) and upper merges (of upper proofs); down: shapes between the last merge and the wrap, one height each.
#[derive(Clone)] pub struct Config { pub merge: &'static str, pub first: Vec<usize>, pub upper: usize, pub down: Vec<&'static str>, pub pair: &'static str, pub last: &'static str }
impl Config { pub fn of(name: &str) -> Config { let (merge, k, down) = match name { "wide" => (WIDE, 64, vec![DOWN]), "narrow64" => (NARROW_64, 64, vec![NARROW_DOWN]), "narrow32" => (NARROW_32, 32, vec![NARROW_DOWN]), "narrow16" => (NARROW_16, 16, vec![]), _ => panic!() };
    Config { merge, first: vec![k], upper: 8, down, pair: PAIR, last: FINAL } } }
#[derive(Clone, PartialEq, Debug)] pub struct Stamp { pub agg: Agg, pub tree: Tree }
impl Stamp { pub fn height(&self) -> u64 { self.agg.height } pub fn active(&self) -> Vec<Dg> { self.tree.active() }
    /// id, height, tree, accumulator, proof
    pub fn encode(&self) -> Vec<u8> { [&[self.agg.id as u8, self.agg.height as u8][..], &self.tree.encode(), &bytes(&self.agg.acc), &bytes(&self.agg.proof)].concat() } }
/// pairs, pair: merges of two in the small shape; lift: a merge of such proofs in the large shape
#[derive(Default, Clone, Debug)] pub struct Ids { pub groups: Vec<Vec<usize>>, pub first: Vec<usize>, pub upper: usize, pub down: Vec<usize>, pub pairs: Vec<usize>, pub pair: usize, pub lift: usize, pub wrap: usize, pub last: usize }
pub struct Tower { pub r: Registry, pub ids: Ids }
impl Tower {
    /// groups: wallet circuits with ids 1, 2, .., one shape per group. Heights: merges and down proofs 1 to 8, the wrap 9, the final proof 10.
    pub fn new(groups: Vec<Vec<Circuit>>, cfg: &Config) -> Tower { let (mut ids, mut lv, mut nd, mut n, mut seen) = (Ids::default(), vec![], vec![], 1, vec![]);
        let mut number = |sh: Shape| { let sh = Shape { dom: 0, ..sh }; let g = seen.iter().position(|s| *s == sh).unwrap_or_else(|| { seen.push(sh.clone()); seen.len() - 1 }); assert!(g < 16); Shape { dom: 1 << 12 | g as u64, ..sh } };
        for g in groups { ids.groups.push((n..n + g.len()).collect()); for mut c in g { c.sh = number(c.sh); lv.push((n, c)); n += 1; } } let (ng, top) = (ids.groups.len(), 8 - cfg.down.len() as u64);
        let mut next = |k: usize| -> Vec<usize> { n += k; (n - k..n).collect() }; let (small, large) = (next(ng + 2), next(ng + 2)); (ids.down, ids.last) = (next(cfg.down.len()), next(1)[0]);
        (ids.pairs, ids.pair, ids.wrap, ids.first, ids.upper, ids.lift) = (small[..ng].to_vec(), small[ng], small[ng + 1], large[..ng].to_vec(), large[ng], large[ng + 1]);
        let mut add = |id: usize, sh: &str, k: usize, ch: &[usize], lv: (u64, u64)| nd.push((id, Node { sh: number(Shape::parse(sh)), k, ch: ch.to_vec(), lv }));
        for g in 0..ng { add(ids.pairs[g], cfg.pair, 2, &ids.groups[g], (1, 8)); add(ids.first[g], cfg.merge, cfg.first[g.min(cfg.first.len() - 1)], &ids.groups[g], (1, top)); }
        add(ids.pair, cfg.pair, 2, &small, (1, 8)); add(ids.upper, cfg.merge, cfg.upper, &large, (1, top)); add(ids.lift, cfg.merge, cfg.upper, &small, (1, top)); let mut ch = large;
        for (i, d) in cfg.down.iter().enumerate() { add(ids.down[i], d, 1, &ch, (2 + i as u64, top + 1 + i as u64)); ch = vec![ids.down[i]]; }
        add(ids.wrap, cfg.pair, 1, &ch, (9, 9)); add(ids.last, cfg.last, 1, &small, (10, 10));
        Tower { r: registry(lv, nd), ids } }
    pub fn circuit(&self, id: usize) -> &Circuit { self.r.c[id].as_ref().unwrap() }
    fn node(&self, id: usize) -> &Node { &self.r.node[id].as_ref().unwrap().0 }
    /// One proving step with circuit id over 1..=k children; the last child fills the free places, which the tree shows as cuts.
    pub fn step(&self, id: usize, ch: &[&Stamp]) -> Option<Stamp> { let nd = self.node(id); if ch.is_empty() || ch.len() > nd.k { return None; }
        let hi = Hints { height: nd.lv.0.max(1 + ch.iter().map(|s| s.height()).max()?), ..Default::default() }; if hi.height > nd.lv.1 { return None; }
        let mut l: Vec<Tree> = (0..nd.k).map(|i| ch.get(i).map_or(Tree::Cut(ch[ch.len() - 1].agg.stmt), |s| s.tree.clone())).collect(); while l.len() > 1 { l = l.chunks(2).map(|p| Tree::node(p[0].clone(), p[1].clone())).collect(); }
        let (tree, agg) = (l.pop()?, aggregate(&self.r, id, &(0..nd.k).map(|i| &ch[i.min(ch.len() - 1)].agg).collect::<Vec<_>>(), &hi)?); (agg.stmt == tree.root()).then_some(Stamp { agg, tree }) }
    /// Merge wallet proofs of group g into one proof; log(id, seconds) after each step.
    pub fn merge(&self, g: usize, v: &[Stamp], mut log: impl FnMut(usize, f64)) -> Option<Stamp> { let mut level = |id: usize, v: &[Stamp]| v.chunks(self.node(id).k).map(|c| { let t = std::time::Instant::now(); let s = self.step(id, &c.iter().collect::<Vec<_>>()); log(id, t.elapsed().as_secs_f64()); s }).collect::<Option<Vec<_>>>();
        let mut v = level(self.ids.first[g], v)?; while v.len() > 1 { v = level(self.ids.upper, &v)?; } v.pop() }
    /// The steps from a merge proof to the final proof.
    pub fn closing(&self) -> Vec<usize> { [&self.ids.down[..], &[self.ids.wrap, self.ids.last]].concat() }
    pub fn finalize(&self, s: &Stamp) -> Option<Stamp> { self.closing().iter().try_fold(s.clone(), |s, id| self.step(*id, &[&s])) }
    /// active: the digests that the validator recomputed from the transactions, in traversal order.
    pub fn verify(&self, b: &[u8], active: &[Dg]) -> bool { (|| { let id = *b.first()? as usize; if b.len() < 8 * min_len(&self.r.c[id].as_ref()?.sh) { return None; }
        let (tree, n) = Tree::decode(b.get(2..)?, &mut |i| active.get(i).copied())?; let (r, al) = (&b[2 + n..], 3 * self.r.node[id].as_ref().map_or(0, |x| x.1.len())); if r.len() % 8 != 0 || r.len() < 8 * al { return None; } let w = words(r);
        Some(tree.active() == active && tree.tolls().is_empty() && (b[1] > 0 || matches!(tree, Tree::Leaf(_))) && verify_agg(&self.r, &Agg { proof: w[al..].to_vec(), stmt: tree.root(), acc: w[..al].to_vec(), id, height: b[1] as u64 })) })().unwrap_or(false) }
}
