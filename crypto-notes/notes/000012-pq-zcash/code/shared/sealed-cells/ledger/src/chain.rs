//! The validator: rules C0 to C5 of A.4, undoing blocks, range seals and block templates.
use crate::{block::*, proofs::*, req, rules::*, tree::*, tx::*, wire::*, xsig};
use base::{Dg, Path, Z};
use values::*;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

/// What a transaction's proofs must say on this chain.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Facts { pub txid: Dg, pub values: Vec<Dg>, pub authority: Dg }

/// The values that rules derive from a transaction and the chain.
#[derive(Clone)]
pub struct Derived {
    pub txid: Dg, pub prev: Vec<XOut>, pub m: Dg, pub mk: [Dg; 3],
    pub weight: u64, pub fee: i128, pub out: i128, pub rung: i128,
}

pub struct Stored { pub block: Block, pub txs: Vec<Tx>, pub ids: Vec<Dg>, pub leaves: Vec<Dg>, bare: Vec<Facts>, spent: Vec<(Dg, XOut)> }

pub struct Chain {
    pub rules: Arc<Rules>,
    hashes: Vec<Dg>,
    /// root(h) from height GENESIS on
    roots: Vec<Dg>,
    /// Blocks from height GENESIS on.
    blocks: Vec<Arc<Stored>>,
    pub tree: NoteTree,
    pub filed: trie::Holder,
    utxo: HashMap<Dg, XOut>,
    mined: HashMap<Dg, u64>,
    /// The height at which each key (nullifier or outpoint) was spent, and by which transaction.
    spent: HashMap<Dg, (u64, Dg)>,
    pub pool: u64,
    greatest: u64,
    /// Passes of Check, under the kind, the root and the object's bytes.
    passes: Option<Mutex<HashSet<Dg>>>,
}

fn stubs() -> &'static (Vec<Dg>, NoteTree) {
    static S: OnceLock<(Vec<Dg>, NoteTree)> = OnceLock::new();
    S.get_or_init(|| {
        let (mut h, mut t) = (vec![], NoteTree::new());
        for _ in 0..GENESIS {
            h.push(Header { prev: h.last().copied().unwrap_or(Z), ..Default::default() }.hash());
            t.push(Top::of(&[], &t.pad));
        }
        (h, t)
    })
}

/// Transactions are sorted bytewise by txid.
pub fn by_txid(f: &mut [Facts]) { f.sort_by_key(|x| by(&x.txid)); }
/// The two lanes of a seal, in the order of the list.
pub fn lanes(f: &[Facts]) -> (Vec<Dg>, Vec<Dg>) {
    (f.iter().flat_map(|x| x.values.clone()).collect(), f.iter().map(|x| x.authority).collect())
}
/// The root of a tower's seal.
pub fn seal_root(f: &[Facts]) -> Dg {
    let (v, a) = lanes(f);
    sn(&packed(&v), &packed(&a.iter().map(au).collect::<Vec<_>>()))
}

impl Clone for Chain {
    fn clone(&self) -> Chain {
        Chain { rules: self.rules.clone(), hashes: self.hashes.clone(), roots: self.roots.clone(), blocks: self.blocks.clone(), tree: self.tree.clone(),
            filed: self.filed.clone(), utxo: self.utxo.clone(), mined: self.mined.clone(), spent: self.spent.clone(),
            pool: self.pool, greatest: self.greatest, passes: self.passes.as_ref().map(|_| Default::default()) }
    }
}

impl Chain {
    pub fn new(rules: Arc<Rules>) -> Chain {
        rules.check();
        let (hashes, mut tree) = stubs().clone();
        for b in &rules.branches { tree.with_depth(b.d); }
        Chain { rules, hashes, roots: vec![], blocks: vec![], tree, filed: trie::Holder::default(), utxo: HashMap::new(), mined: HashMap::new(),
            spent: HashMap::new(), pool: 0, greatest: GENESIS - 1, passes: None }
    }
    pub fn cache_passes(&mut self) { self.passes = Some(Default::default()); }
    pub fn tip(&self) -> u64 { self.hashes.len() as u64 - 1 }
    pub fn hash(&self, h: u64) -> Option<Dg> { self.hashes.get(h as usize).copied() }
    pub fn stored(&self, h: u64) -> Option<&Arc<Stored>> { self.blocks.get(h.checked_sub(GENESIS)? as usize) }
    pub fn next(&self) -> &Branch { self.rules.at(self.tip() + 1) }
    pub fn root(&self, h: u64) -> Dg {
        let kept = h.checked_sub(GENESIS).and_then(|i| self.roots.get(i as usize));
        kept.copied().unwrap_or_else(|| self.tree.root(h as usize, self.rules.at(h).d))
    }
    pub fn coin(&self, o: &Dg) -> Option<&XOut> { self.utxo.get(o) }
    pub fn coins(&self) -> impl Iterator<Item = (&Dg, &XOut)> { self.utxo.iter() }
    pub fn mined(&self, txid: &Dg) -> Option<u64> { self.mined.get(txid).copied() }
    pub fn spent(&self, key: &Dg) -> Option<(u64, Dg)> { self.spent.get(key).copied() }
    /// The path of leaf pos of block b under root(h).
    pub fn path(&self, b: u64, pos: usize, h: u64) -> Path {
        let d = self.rules.at(h).d;
        let mut p = block_path(self.stored(b).map_or(&[][..], |s| &s.leaves), pos, d, &self.tree.pad);
        p.extend(self.tree.upper_path(b as usize, h as usize, d));
        p
    }
    pub fn check(&self, br: &Branch, kind: Kind, root: &Dg, object: &[u8]) -> bool {
        let Some(c) = &self.passes else { return br.verifier.check(kind, root, object) };
        let key = b2("SCPass", &[&br.id.to_le_bytes()[..], &[kind as u8], &by(root), object].concat());
        if c.lock().unwrap().contains(&key) { return true; }
        let ok = br.verifier.check(kind, root, object);
        if ok { c.lock().unwrap().insert(key); }
        ok
    }

    /// Derived values, given the outputs being spent.
    pub fn derive(&self, br: &Branch, t: &Tx, prev: Vec<XOut>) -> Derived { self.derive_from(br, t, &t.outline(), prev) }
    fn derive_from(&self, br: &Branch, t: &Tx, o: &Outline, prev: Vec<XOut>) -> Derived {
        let m = o.sighash(&prev);
        let block = |k: usize| u64::try_from(t.height() - PIN[k] as i64).ok().and_then(|p| self.hash(p)).unwrap_or(Z);
        let mk = std::array::from_fn(|k| if t.c() > 0 { pinned(k as u64, &m, &block(k)) } else { Z });
        let public = t.x.total_out() - prev.iter().map(|p| p.amount as i128).sum::<i128>();
        let (weight, fee) = (t.weight(br), t.fee(br));
        if t.c() == 0 { return Derived { txid: o.txid(), prev, m, mk, weight, fee: -public, out: 0, rung: 0 }; }
        Derived { txid: o.txid(), prev, m, mk, weight, fee, out: public + fee, rung: rung(t.token.j, fee) }
    }
    pub fn prevouts(&self, t: &Tx) -> Option<Vec<XOut>> { t.x.ins.iter().map(|i| self.utxo.get(&i.outpoint).copied()).collect() }
    pub fn facts(&self, t: &Tx, d: &Derived) -> Facts {
        let rt = u64::try_from(t.height()).ok().filter(|h| *h <= self.tip()).map_or(Z, |h| self.root(h));
        let values = t.facts(&rt, d.out).iter().map(|f| f.digest()).collect();
        Facts { txid: d.txid, values, authority: authority_root(full_mask(t.c()), &d.mk, &t.rks()) }
    }

    /// The rules on one transaction other than the coinbase, at height at: C1's form and transparent rules, C2, and the token of C4.
    /// It must be what its bytes decode to, as in a block: a signature for each transparent input, and fields of the right lengths.
    pub fn check_tx(&self, at: u64, t: &Tx) -> Result<Derived, E> {
        if Tx::decode(&t.encode(), self.rules.at(at).ct).as_ref() != Some(t) { return Err("C1.decode"); }
        self.check_outlined(at, t, &t.outline())
    }
    /// The same, on a decoded transaction.
    fn check_outlined(&self, at: u64, t: &Tx, o: &Outline) -> Result<Derived, E> {
        let br = self.rules.at(at);
        req!("C1.version", t.version == VERSION);
        req!("C1.branch", t.branch == br.id);
        req!("C1.mints.coinbase", t.mints.is_empty());
        req!("C1.nonempty", t.c() > 0 || !t.x.ins.is_empty() && !t.x.outs.is_empty());
        let mut prev = vec![];
        for (n, i) in t.x.ins.iter().enumerate() {
            let p = self.utxo.get(&i.outpoint);
            req!("X.prevout", p.is_some());
            req!("X.twice", t.x.ins[..n].iter().all(|j| j.outpoint != i.outpoint));
            let p = p.copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() });
            req!("X.kind", p.kind == i.kind);
            prev.push(p);
        }
        req!("X.amount", t.x.outs.iter().all(|o| o.amount < MAX_VALUE));
        req!("X.total", t.x.total_out() < MAX_VALUE as i128 && prev.iter().map(|p| p.amount as i128).sum::<i128>() < MAX_VALUE as i128);
        let d = self.derive_from(br, t, o, prev);
        let first = if t.c() > 0 { d.mk[0] } else { d.m };
        for (i, (ty, s)) in t.xauth.iter().enumerate() {
            req!("X.all", t.c() == 0 || *ty == ALL);
            req!("X.signature", xsig::verify(&d.prev[i].script, &x_message(o, &first, i, *ty), s));
        }
        if t.c() == 0 {
            req!("X.covered", d.fee >= 0);
            req!("X.lock", t.x.lock as u64 <= at);
            req!("X.expiry", t.x.expiry == 0 || at <= t.x.expiry as u64);
            return Ok(d);
        }
        req!("C1.cells", t.c() <= MAX_CELLS);
        req!("C1.exponent", t.e <= MAX_E);
        req!("C1.lock", t.x.lock == 0);
        req!("C1.weight", d.weight <= MAX_WEIGHT);
        req!("C1.public", (d.out - d.fee).abs() < MAX_VALUE as i128);
        req!("C1.fee", 4 * d.fee < MAX_VALUE as i128);
        let h = t.height();
        req!("C1.grid", h % 8 == 0);
        req!("C2.early", h + RIPE <= at as i64);
        req!("C2.late", at as i64 <= h + WINDOW);
        req!("C2.branch", h >= br.start as i64);
        req!("C2.pins", h >= GENESIS as i64);
        req!("C4.token.j", t.token.j <= 2);
        req!("C4.token.opens", t.token.j == 0 || opens(self.rules.design, &t.token, d.rung, &t.cells[0].lk));
        Ok(d)
    }

    fn check_coinbase(&self, at: u64, t: &Tx, fees: i128) -> Result<(), E> {
        req!("C1.cb.version", t.version == VERSION);
        req!("C1.cb.branch", t.branch == self.rules.at(at).id);
        req!("C1.cb.form", t.c() == 0 && t.x.ins.is_empty());
        req!("C1.cb.height", t.x.expiry as u64 == at);
        req!("C1.cb.mints", t.mints.len() <= MAX_MINTS);
        req!("C1.cb.mint.zero", t.mints.iter().all(|m| m.vm > 0));
        req!("C1.cb.mint.max", t.mints.iter().all(|m| m.vm < MAX_VALUE));
        req!("C1.cb.amount", t.x.total_out() < MAX_VALUE as i128);
        let total = t.x.total_out() + t.mints.iter().map(|m| m.vm as i128).sum::<i128>();
        req!("C1.cb.total", total == self.rules.issuance as i128 + fees);
        Ok(())
    }

    /// C3: every transaction with cells is covered by its stamp.
    fn check_stamps(&self, br: &Branch, b: &Block, cells: &[(Facts, u64)]) -> Result<Vec<Facts>, E> {
        req!("C3.stamp.count", b.stamps.len() == cells.len());
        req!("C3.form", br.form != Form::Bare || b.seals.is_empty());
        req!("C1.seals", b.seals.len() <= br.seals);
        let (mut lists, mut bare, mut weight) = (vec![vec![]; b.seals.len()], vec![], 0);
        let (mut objects, mut used) = (b.bare.iter(), 0);
        for ((f, w), s) in cells.iter().zip(&b.stamps) {
            if *s == 0 {
                weight += w;
                for (kind, root) in f.values.iter().map(|d| (Kind::Value, d)).chain([(Kind::Authority, &f.authority)]) {
                    let ok = objects.next().is_some_and(|o| self.check(br, kind, root, o));
                    if kind == Kind::Value { req!("C3.bare.value", ok) } else { req!("C3.bare.authority", ok) }
                }
                bare.push(f.clone());
            } else {
                req!("C3.seal.index", *s as usize <= lists.len());
                req!("C3.seal.order", *s - 1 <= used);
                used = used.max(*s);
                if let Some(l) = lists.get_mut(*s as usize - 1) { l.push(f.clone()) }
            }
        }
        req!("C3.bare.extra", objects.next().is_none());
        req!("C1.bare.allowance", weight <= BARE_ALLOWANCE);
        for (l, s) in lists.iter_mut().zip(&b.seals) {
            req!("C3.seal.empty", !l.is_empty());
            by_txid(l);
            req!("C3.seal", l.is_empty() || self.check_seal(br, l, s));
        }
        Ok(bare)
    }
    fn check_seal(&self, br: &Branch, l: &[Facts], s: &[u8]) -> bool {
        match br.form {
            Form::OneLayer => { let (v, a) = lanes(l); br.verifier.check_lists(&v, &a, s) }
            _ => self.check(br, Kind::Seal, &seal_root(l), s),
        }
    }

    fn leaves(at: u64, txs: &[Tx], rungs: &[i128]) -> Vec<Dg> {
        let mut l = vec![];
        for (t, r) in txs.iter().zip(rungs) {
            for (i, c) in t.cells.iter().enumerate() {
                l.push(leaf(&c.cm[0], &Meta::output(if i == 0 { *r as u64 } else { 0 })));
                l.push(leaf(&c.cm[1], &Meta::output(0)));
            }
        }
        for t in txs { for (k, m) in t.mints.iter().enumerate() { l.push(leaf(&m.cm, &Meta::mint(m.vm, at, k as u64))); } }
        l
    }

    /// Validate and apply a block. A refused block changes no state.
    pub fn apply(&mut self, b: &Block) -> Result<(), E> { self.apply_with(b, None) }
    /// The witness that a pruned node needs for a block on this holder's tip.
    pub fn witness(&self, b: &Block) -> trie::Witness {
        let txs = b.txs.iter().filter_map(|x| Tx::decode(x, self.next().ct));
        self.filed.witness(&txs.flat_map(|t| t.cells).flat_map(|c| c.nf).collect::<Vec<_>>())
    }
    /// A pruned node, which files no nullifier, passes the witness of every block.
    pub fn apply_with(&mut self, b: &Block, witness: Option<&trie::Witness>) -> Result<(), E> {
        let at = self.tip() + 1;
        let rules = self.rules.clone();
        let (br, h) = (rules.at(at), &b.header);
        req!("C0.previous", Some(h.prev) == self.hash(at - 1));
        req!("C0.branch", h.branch == br.id);
        let txs: Vec<Tx> = b.txs.iter().map(|x| Tx::decode(x, br.ct)).collect::<Option<_>>().ok_or("C1.decode")?;
        if txs.is_empty() { return Err("C1.coinbase"); }
        let outlines: Vec<Outline> = txs.iter().map(|t| t.outline()).collect();
        let ids: Vec<Dg> = outlines.iter().map(|o| o.txid()).collect();
        req!("C0.count", h.count == txs.len() as u64);
        req!("C0.txids", h.txids == txids_digest(&ids));
        req!("C0.txids.distinct", ids.iter().collect::<HashSet<_>>().len() == ids.len());
        req!("C0.wtxids", h.wtxids == wtxids_digest(&ids, &txs));
        req!("C0.evidence", h.evidence == b.evidence_digest());
        req!("C0.bare", h.bare == b.bare_digest());
        req!("C0.root", h.root == self.root(at - 1));
        req!("C0.stream", h.cs == stream_digest(&txs));

        let (mut fees, mut weight, mut pool, mut xbytes) = (0, 0, self.pool as i128, 0);
        let (mut cells, mut rungs, mut spent, mut seen) = (vec![], vec![0], vec![], HashSet::new());
        for (t, o) in txs.iter().zip(&outlines).skip(1) {
            let d = self.check_outlined(at, t, o)?;
            for (i, p) in t.x.ins.iter().zip(&d.prev) {
                req!("X.block.twice", seen.insert(i.outpoint));
                spent.push((i.outpoint, *p));
            }
            fees += d.fee + d.rung;
            weight += d.weight;
            rungs.push(d.rung);
            if t.c() > 0 {
                pool -= d.out + d.rung;
                req!("C5.pool", pool >= 0);
                cells.push((self.facts(t, &d), d.weight));
            }
        }
        self.check_coinbase(at, &txs[0], fees)?;
        for t in &txs { xbytes += t.x_bytes(); }
        req!("C1.block.transparent", xbytes <= X_BYTES);
        for n in 1..=b.seals.len() {
            let list = || cells.iter().zip(&b.stamps).filter(|x| *x.1 as usize == n);
            weight += br.verifier.seal_weight(list().map(|x| x.0.0.values.len()).sum(), list().count());
        }
        req!("C1.block.weight", weight <= br.bw);
        let n = txs.iter().map(|t| t.c()).sum::<usize>();
        req!("C1.block.cells", n <= ((1 << br.d) - 16) / 2);
        pool += txs.iter().flat_map(|t| &t.mints).map(|m| m.vm as i128).sum::<i128>();
        req!("C0.pool", h.pool as i128 == pool);
        let nfs: Vec<Dg> = txs.iter().flat_map(|t| &t.cells).flat_map(|c| c.nf).collect();
        let mut fresh = HashSet::new();
        for nf in &nfs {
            req!("C4.nonzero", *nf != Z);
            req!("C4.new.block", fresh.insert(*nf));
            req!("C4.new.chain", !self.filed.contains(nf));
        }
        let bare = self.check_stamps(br, b, &cells)?;
        let leaves = Chain::leaves(at, &txs, &rungs);
        if leaves.len() > 1 << br.d { return Err("tree.full"); }
        if let Some(w) = witness {
            let verdict = trie::check(&self.stored(at - 1).map_or(Z, |p| p.block.header.nr), &h.nr, &nfs, w);
            req!("pruned.junk", verdict != trie::Verdict::Junk);
            req!("pruned.invalid", verdict != trie::Verdict::Invalid);
        } else {
            let added = self.file(&nfs);
            if !base::need("C0.nullifiers", h.nr == self.filed.root()) { self.unfile(&added); return Err("C0.nullifiers"); }
        }

        for (t, id) in txs.iter().zip(&ids) {
            for i in &t.x.ins { self.utxo.remove(&i.outpoint); }
            for k in t.keys() { self.spent.entry(k).or_insert((at, *id)); }
            for (i, o) in t.x.outs.iter().enumerate() { self.utxo.insert(outpoint(id, i), *o); }
            self.mined.insert(*id, at);
        }
        self.tree.push(Top::of(&leaves, &self.tree.pad));
        self.roots.push(self.root(at));
        self.pool = h.pool;
        self.hashes.push(h.hash());
        self.greatest = self.greatest.max(at);
        self.blocks.push(Arc::new(Stored { block: b.clone(), txs, ids, leaves, bare, spent }));
        Ok(())
    }
    fn file(&mut self, nfs: &[Dg]) -> Vec<Dg> {
        let mut seen = HashSet::new();
        let new: Vec<Dg> = nfs.iter().copied().filter(|n| !self.filed.contains(n) && seen.insert(*n)).collect();
        assert!(self.filed.apply(&new));
        new
    }
    fn unfile(&mut self, nfs: &[Dg]) { self.filed.undo(&nfs.iter().copied().filter(|n| self.filed.contains(n)).collect::<Vec<_>>()); }

    /// Undo the tip. A block that is FINAL deep under the greatest tip adopted stays.
    pub fn undo(&mut self) -> Result<Arc<Stored>, E> {
        let at = self.tip();
        if at < GENESIS { return Err("undo.genesis"); }
        req!("final", at + FINAL > self.greatest);
        let s = self.blocks.pop().unwrap();
        let mut nfs = vec![];
        for (t, id) in s.txs.iter().zip(&s.ids) {
            for i in 0..t.x.outs.len() { self.utxo.remove(&outpoint(id, i)); }
            for k in t.keys() { if self.spent.get(&k).is_some_and(|x| x.0 == at) { self.spent.remove(&k); } }
            nfs.extend(t.cells.iter().flat_map(|c| c.nf).filter(|n| !self.spent.contains_key(n)));
            self.mined.remove(id);
        }
        nfs.sort(); nfs.dedup();
        self.unfile(&nfs);
        self.utxo.extend(s.spent.iter().copied());
        self.tree.pop();
        self.roots.pop();
        self.hashes.pop();
        self.pool = self.stored(at - 1).map_or(0, |p| p.block.header.pool);
        Ok(s)
    }

    /// The facts of the bare transactions in the 64 blocks that end at last, by height and then txid.
    pub fn range_facts(&self, last: u64) -> Vec<Facts> {
        (last.saturating_sub(63)..=last).filter_map(|h| self.stored(h)).flat_map(|s| {
            let mut f = s.bare.clone();
            by_txid(&mut f);
            f
        }).collect()
    }
    /// A range seal, named by the hash of the range's last block.
    pub fn check_range_seal(&self, last: u64, name: &Dg, seal: &[u8]) -> Result<(), E> {
        req!("range.name", self.hash(last) == Some(*name));
        req!("range.aligned", (last + 1) % 64 == 0);
        req!("range.deep", last + FINAL <= self.tip());
        let br = self.rules.at(last);
        req!("range.form", br.form != Form::Bare);
        let f = self.range_facts(last);
        req!("range.empty", !f.is_empty());
        req!("range.seal", f.is_empty() || self.check_seal(br, &f, seal));
        Ok(())
    }

    /// The fees that these transactions pay in the next block.
    pub fn fees(&self, txs: &[Tx]) -> i128 {
        txs.iter().map(|t| {
            let prev = t.x.ins.iter().map(|i| self.utxo.get(&i.outpoint).copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() }));
            let d = self.derive(self.next(), t, prev.collect());
            d.fee + d.rung
        }).sum()
    }
    /// Fill in the header from the block's sections, whether or not they are valid.
    pub fn seal_header(&mut self, b: &mut Block) {
        let (at, rules) = (self.tip() + 1, self.rules.clone());
        let br = rules.at(at);
        let txs: Vec<Tx> = b.txs.iter().filter_map(|x| Tx::decode(x, br.ct)).collect();
        let ids: Vec<Dg> = txs.iter().map(|t| t.txid()).collect();
        let mut pool = self.pool as i128;
        for t in &txs {
            let prev = t.x.ins.iter().map(|i| self.utxo.get(&i.outpoint).copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() }));
            let d = self.derive(br, t, prev.collect());
            pool += t.mints.iter().map(|m| m.vm as i128).sum::<i128>() - d.out - d.rung;
        }
        let added = self.file(&txs.iter().flat_map(|t| &t.cells).flat_map(|c| c.nf).collect::<Vec<_>>());
        let nr = self.filed.root();
        self.unfile(&added);
        b.header = Header { prev: self.hashes[at as usize - 1], count: txs.len() as u64, nonce: b.header.nonce, pool: pool as u64,
            branch: br.id, nr, txids: txids_digest(&ids), wtxids: wtxids_digest(&ids, &txs), evidence: b.evidence_digest(),
            bare: b.bare_digest(), root: self.root(at - 1), cs: stream_digest(&txs) };
    }
}

/// A token opens gate j to the amount rung.
pub fn opens(design: Design, t: &Token, rung: i128, lk0: &Dg) -> bool {
    let g = gate(design.suite(), rung as u64, &t.seed);
    *lk0 == if t.j == 1 { gates(&g, &t.sib) } else { gates(&t.sib, &g) }
}
