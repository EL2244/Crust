//! Entries, table keys, tiles, range serving.
use crate::{schedule::*, tree::*}; use base::*;
/// Published data of one input slot; bridge is zero (and not sent) outside the last B epochs of an era.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)] pub struct Entry { pub id: Dg, pub lab: [u32; SLOTS], pub bridge: Dg }
/// 256 bits, most significant word first
pub type Key = [u64; 4];
pub const KMAX: Key = [!0; 4];
fn prf(t: u64, mk: &Dg) -> Dg { base::prf(mk, t, 0) }
pub fn publish(p: &Params, mk: &Dg, e: u64) -> Entry { let j = p.era(e);
    Entry { id: prf(eid(j), mk), lab: p.label_tweaks(e).map(|t| prf(t, mk)[0] as u32), bridge: if p.bridged(e) { prf(eid(j + 1), mk) } else { Z } } }
pub fn mkkey(id: &Dg, lab: Option<u32>) -> Key { [lab.map_or(id[3], |l| (l as u64) << 32 | id[3] & 0xffff_ffff), id[2], id[1], id[0]] }
pub fn ext(p: &Params, x: &Entry, n: &Node) -> Key { mkkey(&x.id, (!p.is_era(n)).then(|| x.lab[n.slot])) }
impl Entry { pub fn words(&self) -> Vec<u64> { [&self.id[..], &[self.lab[0] as u64 | (self.lab[1] as u64) << 32, self.lab[2] as u64 | (self.lab[3] as u64) << 32], &self.bridge].concat() } }
/// t = tweak of the node's label (or era id); tid = tweak of the era id for inner nodes, 0 for era nodes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub struct Rec { pub root: Dg, pub t: u64, pub a: u64, pub b: u64, pub tid: u64 }
pub const NULL: Rec = Rec { root: Z, t: 0, a: 1 << 63, b: 0, tid: 0 };
impl Rec { pub fn words(&self) -> Vec<u64> { [&(if *self == NULL { hk("empty", &[]) } else { self.root })[..], &[self.t, self.a, self.b, self.tid]].concat() }
    pub fn of(p: &Params, n: &Node, a: u64, b: u64, root: Dg) -> Rec { let id = eid(p.era(n.a)); if p.is_era(n) { Rec { root, t: id, a, b, tid: 0 } } else { Rec { root, t: nid(n), a, b, tid: id } } }
    /// longest bucket prefix: the label, or 48 bits of a closed era's id
    pub fn max_bits(&self) -> u32 { if self.tid == 0 { 48 } else { 32 } }
    pub fn key(&self, mk: &Dg) -> Key { let o = prf(self.t, mk); if self.tid == 0 { mkkey(&o, None) } else { mkkey(&prf(self.tid, mk), Some(o[0] as u32)) } } }
pub fn cover_leaf(r: &[Rec]) -> Dg { r.iter().enumerate().fold(hk("empty", &[]), |s, (i, r)| hw(app(D_COV, i as u64), &[&s[..], &r.words()].concat())) }
pub fn leaf_hash(k: &[Key]) -> Dg { hw(app(D_TILE, 0), &k[..3].concat()) }
#[derive(Clone)] pub struct Tile { pub rec: Rec, pub n: usize, pub arr: Vec<Key>, pub tree: Tree }
#[derive(Clone)] pub struct Range { pub j0: usize, pub arr: Vec<Key>, pub left: Path, pub right: Path }
#[derive(Clone, Default)] pub struct Absent { pub keys: [Key; 3], pub gap: u8, pub path: Path }
fn ends(prefix: u64, pb: u32) -> (Key, Key) { if pb == 0 { ([0; 4], KMAX) } else { ([prefix << (64 - pb), 0, 0, 0], [prefix << (64 - pb) | !0 >> pb, !0, !0, !0]) } }
impl Tile {
    pub fn build(p: &Params, n: &Node, a: u64, b: u64, mut keys: Vec<Key>) -> Tile { keys.sort_unstable(); let cnt = keys.len(); let nl = cnt / 2 + 1; let mut arr = vec![[0; 4]]; arr.extend(keys); arr.resize(2 * nl + 1, KMAX);
        let tree = Tree::new(D_TILE, 0, p.dtile, (0..nl).map(|j| leaf_hash(&arr[2 * j..])).collect()); Tile { rec: Rec::of(p, n, a, b, tree.root()), n: cnt, arr, tree } }
    /// prefix length that leaves about 64 keys per bucket
    pub fn bits(&self) -> u32 { (self.n / 64).max(1).ilog2().min(self.rec.max_bits()) }
    /// checked entry point for remote clients
    pub fn try_serve(&self, prefix: u64, pb: u32) -> Option<Range> { need("serve.bits", pb == self.bits()).then(|| self.serve(prefix, pb)) }
    /// The server learns (tile, prefix, pb) only.
    pub fn serve(&self, prefix: u64, pb: u32) -> Range { let (lo, hi) = ends(prefix, pb.min(48)); let nl = self.tree.len();
        let j0 = (self.arr.partition_point(|k| *k < lo).max(1) - 1) / 2; let j1 = ((self.arr.partition_point(|k| *k <= hi) - 1) / 2).min(nl - 1).max(j0);
        Range { j0, arr: self.arr[2 * j0..2 * j1 + 3].to_vec(), left: self.tree.path(j0), right: self.tree.path(j1) } } }
impl Range {
    /// bytes on the wire, padding siblings left out
    pub fn bytes(&self) -> usize { let pad = pads(D_TILE, self.left.len()); 8 + 32 * self.arr.len() + 32 * (0..self.left.len().min(self.right.len())).map(|l| (self.left[l].0 as usize) + self.right[l].1[self.right[l].0.min(2) as usize..].iter().filter(|x| **x != pad[l]).count()).sum::<usize>() }
    /// Checks the whole range independently of k. Err: bad reply; Ok(None): k is present.
    pub fn open(&self, p: &Params, rec: &Rec, prefix: u64, pb: u32, k: &Key) -> Result<Option<Absent>, ()> { let (lo, hi) = ends(prefix, pb.min(48)); let a = &self.arr; let m = a.len() / 2;
        if m == 0 || m > 1 << 16 || pb > rec.max_bits() || self.j0 as u128 + m as u128 > 3u128.pow(p.dtile as u32) || a.len() != 2 * m + 1 || self.left.len() != p.dtile || self.right.len() != p.dtile || !need("range.ends", (a[0] < lo || a[0] == [0; 4] && self.j0 == 0) && (a[2 * m] > hi || a[2 * m] == KMAX)) { return Err(()); }
        let mut cur: Vec<Dg> = (0..m).map(|j| leaf_hash(&a[2 * j..])).collect(); let mut s = self.j0; let mut ls = vec![];
        for l in 0..p.dtile { let (pl, pr) = (s % 3, (s + cur.len() - 1) % 3); let mut row = self.left[l].1[..pl].to_vec(); row.extend(&cur); row.extend(&self.right[l].1[pr..]); s -= pl;
            cur = row.chunks(3).map(|c| h3(app(D_TILE, l as u64 + 1), &c[0], &c[1], &c[2])).collect(); ls.push((s, row)); s /= 3; }
        if !need("range.root", s == 0 && cur == [rec.root]) { return Err(()); }
        let g = a.partition_point(|x| x < k); if g == 0 || g == a.len() || a[g] == *k { return Ok(None); } let g = g - 1; let mut i = self.j0 + g / 2;
        let path = ls.iter().map(|(s, r)| { let (q, b) = (i % 3, i - i % 3 - s); i /= 3; (q as u8, [r[b + (q == 0) as usize], r[b + 2 - (q == 2) as usize]]) }).collect();
        Ok(Some(Absent { keys: a[g - g % 2..g - g % 2 + 3].try_into().unwrap(), gap: (g % 2) as u8, path })) } }
