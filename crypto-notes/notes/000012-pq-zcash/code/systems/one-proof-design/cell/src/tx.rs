//! Transactions, their digests, the facts and items that a validator computes, and the rules that it checks directly.
//! The transparent pool is a placeholder: inputs carry their amounts and no signature. An envelope starts with the two masked values, and is otherwise opaque.
use crate::{relation::Fact, tree::*, values::*};
use base::*;
use std::collections::HashSet;
pub const MAX_CELLS: usize = 19; pub const FEE_UNIT: u64 = 1000; pub const BRANCH: u64 = 0x7170_0001;
pub const PIN: [u64; 3] = [32, 1216, 8192]; pub const FIRST: u64 = 8192;
#[derive(Clone, Debug, Default, PartialEq)] pub struct Cell { pub nf: [Dg; 2], pub cm: [Dg; 2], pub lk: Dg, pub rk: Dg, pub env: Vec<u8> }
impl Cell { /** the masked value of output j */ pub fn hdr(&self, j: usize) -> Option<u64> { Some(u64::from_le_bytes(self.env.get(8 * j..8 * j + 8)?.try_into().unwrap())) } }
/// j, the seed of gate j and the other gate
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Token { pub j: usize, pub seed: Dg, pub sib: Dg }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Tx { pub branch: u64, pub expiry: u64, pub e: u8, pub xin: Vec<(Dg, u64)>, pub xout: Vec<(Dg, u64)>, pub cells: Vec<Cell>, pub token: Option<Token> }
fn list(tag: &str, d: &[Dg]) -> Dg { b2(tag, &[&(d.len() as u32).to_le_bytes()[..], &bytes(&d.concat())].concat()) }
pub fn pinned(class: u8, m: &Dg, block: &Dg) -> Dg { list("OPPin", &[[class as u64, 0, 0, 0], *m, *block]) }
impl Tx {
    fn tree(&self, tag: &str, prev: Dg) -> Dg { let core: Vec<Dg> = self.cells.iter().map(|c| list("OPCellCore", &[list("OPCellActs", &[c.nf[0], c.nf[1], c.cm[0], c.cm[1]]), c.rk, c.lk])).collect();
        let env: Vec<Dg> = self.cells.iter().map(|c| b2("OPCellEnv", &c.env)).collect();
        let x = list("OPX", &[list("OPXIn", &self.xin.iter().map(|x| x.0).collect::<Vec<_>>()), list("OPXOut", &self.xout.iter().flat_map(|x| [x.0, [x.1, 0, 0, 0]]).collect::<Vec<_>>())]);
        list(tag, &[[self.branch, self.expiry, self.e as u64, 0], list("OPCore", &core), list("OPEnv", &env), x, prev]) }
    pub fn txid(&self) -> Dg { self.tree("OPTxId", Z) }
    pub fn sighash(&self) -> Dg { self.tree("OPSigHash", list("OPPrev", &self.xin.iter().map(|x| [x.1, 0, 0, 0]).collect::<Vec<_>>())) }
    pub fn nx(&self) -> usize { self.xin.len().max(self.xout.len()) }
    pub fn weight(&self) -> usize { 4 * self.cells.len() + 1 + self.nx() }
    pub fn unit(&self) -> u64 { FEE_UNIT << self.e }
    pub fn fee(&self) -> u64 { self.weight() as u64 * self.unit() }
    pub fn public(&self) -> i128 { self.xout.iter().map(|x| x.1 as i128).sum::<i128>() - self.xin.iter().map(|x| x.1 as i128).sum::<i128>() }
    /// what the cells give up
    pub fn out(&self) -> i128 { self.public() + self.fee() as i128 }
    pub fn height(&self) -> u64 { self.expiry.wrapping_sub(64) }
    /// The layout of A.11 of the sealed-cell design, without mints: 213 bytes and an envelope for one cell.
    pub fn encode(&self) -> Vec<u8> { let mut o = vec![]; for x in [1, self.branch as u32, 0, self.expiry as u32] { o.extend(x.to_le_bytes()); }
        for l in [&self.xin, &self.xout] { o.push(l.len() as u8); for x in l { o.extend(bytes(&x.0)); o.extend(x.1.to_le_bytes()); } } o.extend([self.cells.len() as u8, self.e]);
        for c in &self.cells { o.extend(bytes(&[c.nf[0], c.nf[1], c.cm[0], c.cm[1], c.rk, c.lk].concat())); } for c in &self.cells { o.extend(&c.env); }
        match self.token { None => o.push(0), Some(t) => { o.push(t.j as u8); o.extend(bytes(&[t.seed, t.sib].concat())); } } o }
    /// Reads one transaction from the front of b, with envelopes of env bytes.
    pub fn decode(b: &mut &[u8], env: usize) -> Option<Tx> { let mut take = |n: usize| { let (x, y) = b.split_at_checked(n)?; *b = y; Some(x) }; let dg = |x: &[u8], i: usize| -> Dg { std::array::from_fn(|j| u64::from_le_bytes(x[32 * i + 8 * j..][..8].try_into().unwrap())) };
        let h = take(16)?; let w = |i: usize| u32::from_le_bytes(h[4 * i..][..4].try_into().unwrap()) as u64; if w(0) != 1 || w(2) != 0 { return None; } let mut t = Tx { branch: w(1), expiry: w(3), ..Default::default() };
        for l in [&mut t.xin, &mut t.xout] { for _ in 0..take(1)?[0] { let x = take(40)?; l.push((dg(x, 0), u64::from_le_bytes(x[32..].try_into().unwrap()))); } }
        let c = take(2)?; t.e = c[1]; for _ in 0..c[0] { let x = take(192)?; t.cells.push(Cell { nf: [dg(x, 0), dg(x, 1)], cm: [dg(x, 2), dg(x, 3)], rk: dg(x, 4), lk: dg(x, 5), env: vec![] }); } for c in &mut t.cells { c.env = take(env)?.to_vec(); }
        let j = take(1)?[0] as usize; if j > 0 { let x = take(64)?; t.token = Some(Token { j, seed: dg(x, 0), sib: dg(x, 1) }); } Some(t) }
    pub fn rung(&self) -> u64 { self.token.map_or(0, |t| ((1 << t.j.min(2)) - 1) * self.fee()) }
}
type R<T> = Result<T, &'static str>;
fn no(n: &'static str, ok: bool) -> R<()> { if need(n, ok) { Ok(()) } else { Err(n) } }
/// The chain starts with empty blocks, so that every pinned block exists.
pub struct Chain { /** mints in a block: 16, or more for a test chain's first notes */ pub max_mints: usize, pub hash: Vec<Dg>, pub blocks: Vec<Tree>, top: Tree, pub roots: Vec<Dg>, pub spent: HashSet<Dg>, pub pool: u128 }
impl Chain {
    pub fn new() -> Chain { let (e, n) = (Tree::new(0, IN_BLOCK, vec![]), FIRST as usize); let top = Tree::new(IN_BLOCK, DEPTH - IN_BLOCK, vec![e.root(); n]);
        let mut hash = vec![Z]; for i in 1..n { hash.push(list("OPHeader", &[hash[i - 1]])); } Chain { max_mints: 16, hash, roots: vec![top.root(); n], blocks: vec![e; n], top, spent: HashSet::new(), pool: 0 } }
    pub fn next(&self) -> u64 { self.hash.len() as u64 }
    /// the path of entry i of block y to the root after block h
    pub fn path(&self, h: u64, y: u64, i: usize) -> Path { let up = if self.roots[h as usize] == self.top.root() { self.top.path(y as usize) } else { Tree::new(IN_BLOCK, DEPTH - IN_BLOCK, self.blocks[..=h as usize].iter().map(|b| b.root()).collect()).path(y as usize) };
        [self.blocks[y as usize].path(i), up].concat() }
    pub fn pin(&self, h: u64, class: u8) -> Dg { self.hash[(h - PIN[class as usize]) as usize] }
    /// The facts of a transaction depend on its body and on the blocks up to its height.
    pub fn facts(&self, t: &Tx) -> R<Vec<Fact>> { let (c, h) = (t.cells.len(), t.height());
        no("tx.form", t.branch == BRANCH && (1..=MAX_CELLS).contains(&c) && t.e <= 5 && t.weight() <= 80)?; no("tx.amounts", t.public().abs() < VMAX as i128 && 4 * t.fee() < VMAX)?;
        no("tx.height", h % 8 == 0 && h >= FIRST && h < self.next())?; let m = t.sighash(); let m = [0, 1, 2].map(|k| pinned(k, &m, &self.pin(h, k)));
        Ok((0..c).map(|i| Fact { head: Fact::head(i == 0, i + 1 == c, i), out: if i == 0 { t.out() as u64 } else { 0 }, rt: self.roots[h as usize], cm: t.cells[i].cm, nf: t.cells[i].nf, lk: [t.cells[i].lk, t.cells.get(i + 1).map_or(Z, |x| x.lk)], m }).collect()) }
    pub fn items(&self, fd: &Dg, t: &Tx) -> R<Vec<Dg>> { Ok(self.facts(t)?.iter().map(|f| item(fd, &f.digest())).collect()) }
    /// Appends a block. evidence says whether the items, in block order, are proved. Mints are pairs of a value and a commitment.
    pub fn apply(&mut self, fd: &Dg, txs: &[Tx], mints: &[(u64, Dg)], evidence: impl FnOnce(&[Dg]) -> bool) -> R<()> {
        let most = self.max_mints; let (y, mut items, mut leaves, mut filed, mut pool) = (self.next(), vec![], vec![], HashSet::new(), self.pool as i128);
        for t in txs { items.extend(self.items(fd, t)?); no("block.window", t.height() + 11 <= y && y <= t.expiry)?;
            if let Some(k) = t.token { let g = link(t.rung(), 0, &ex("gate", &k.seed).s); no("block.token", (1..=2).contains(&k.j) && t.cells[0].lk == if k.j == 1 { gates(&g, &k.sib) } else { gates(&k.sib, &g) })?; }
            for (a, (nf, cm)) in t.cells.iter().flat_map(|c| c.nf.iter().zip(&c.cm)).enumerate() { no("block.new", *nf != Z && !self.spent.contains(nf) && filed.insert(*nf))?; leaves.push(entry(cm, &[0, if a == 0 { t.rung() } else { 0 }, 0, 0])); }
            pool -= t.out() + t.rung() as i128; no("block.pool", pool >= 0)?; }
        for (i, (v, cm)) in mints.iter().enumerate() { no("block.mint", 0 < *v && *v < VMAX)?; leaves.push(entry(cm, &[1, *v, y, i as u64])); pool += *v as i128; }
        no("block.cap", mints.len() <= most && leaves.len() <= 1 << IN_BLOCK)?; no("block.evidence", items.is_empty() || evidence(&items))?;
        self.spent.extend(filed); self.append(Tree::new(0, IN_BLOCK, leaves), txs, pool as u128); Ok(()) }
    /// Appends a block that has passed, given the tree of its entries and the pool after it.
    pub fn append(&mut self, b: Tree, txs: &[Tx], pool: u128) { let y = self.hash.len(); self.top.set(y, b.root()); self.blocks.push(b); self.roots.push(self.top.root()); self.pool = pool;
        self.hash.push(list("OPHeader", &[self.hash[y - 1], list("OPTxs", &txs.iter().map(|t| t.txid()).collect::<Vec<_>>()), self.top.root(), [pool as u64, 0, 0, 0]])); }
    pub fn idle(&mut self, n: u64) { for _ in 0..n { self.apply(&Z, &[], &[], |_| true).unwrap(); } }
}
