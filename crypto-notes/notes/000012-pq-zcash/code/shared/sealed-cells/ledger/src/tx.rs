//! Transactions: bytes, identifiers, derived values and facts (A.2, A.3, A.11).
use crate::rules::*;
use crate::wire::*;
use base::{need, Dg, Z};
use values::{b2, list, CellFact};

pub const MEMO: usize = 512;
pub const MEM: usize = MEMO + 16;
pub const OUT: usize = 48;
pub const VERSION: u32 = 1;
pub const ALL: u8 = 1;
pub const MAX_VALUE: u64 = 1 << 51;
/// The length that the weight counts for a single-key output in the transparent stub.
pub const L_X: usize = 34;
pub const SINGLE_KEY: u8 = 0;

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Cell {
    pub nf: [Dg; 2], pub cm: [Dg; 2], pub rk: Dg, pub lk: Dg,
    pub hdr: [u64; 2], pub ct: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8>,
}
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Mint { pub vm: u64, pub cm: Dg, pub nonce: Dg, pub ct: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8> }
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Token { pub j: u8, pub seed: Dg, pub sib: Dg }
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct XIn { pub kind: u8, pub outpoint: Dg }
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct XOut { pub kind: u8, pub script: Dg, pub amount: u64 }
/// Transparent items (a stub): the lock time, the expiry, inputs and outputs.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct X { pub lock: u32, pub expiry: u32, pub ins: Vec<XIn>, pub outs: Vec<XOut> }
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Tx {
    pub version: u32, pub branch: u32, pub x: X, pub e: u8,
    pub cells: Vec<Cell>, pub mints: Vec<Mint>, pub token: Token, pub xauth: Vec<(u8, Dg)>,
}

impl XOut {
    pub fn encode(&self) -> Vec<u8> { [&[self.kind][..], &by(&self.script), &self.amount.to_le_bytes()].concat() }
    /// The length that the weight counts.
    pub fn length(&self) -> usize { if self.kind == SINGLE_KEY { L_X } else { 9 + (self.script[0] & 255) as usize } }
}
impl X {
    pub fn encode(&self) -> Vec<u8> {
        let mut o = [self.lock.to_le_bytes(), self.expiry.to_le_bytes()].concat();
        put_size(&mut o, self.ins.len());
        for i in &self.ins { o.push(i.kind); o.extend(by(&i.outpoint)); }
        put_size(&mut o, self.outs.len());
        for x in &self.outs { o.extend(x.encode()); }
        o
    }
    fn decode(r: &mut Reader) -> Option<X> {
        let (lock, expiry) = (r.u32()?, r.u32()?);
        let n = r.size().filter(|n| 33 * n <= r.rest())?;
        let ins = (0..n).map(|_| Some(XIn { kind: r.u8()?, outpoint: r.dg()? })).collect::<Option<_>>()?;
        let n = r.size().filter(|n| 41 * n <= r.rest())?;
        let outs = (0..n).map(|_| Some(XOut { kind: r.u8()?, script: r.dg()?, amount: r.u64()? })).collect::<Option<_>>()?;
        Some(X { lock, expiry, ins, outs })
    }
    /// n_X
    pub fn weight(&self) -> u64 {
        let i: u64 = self.ins.iter().map(|i| if i.kind == SINGLE_KEY { 1 } else { 11 }).sum();
        i.max(self.outs.iter().map(|o| o.length()).sum::<usize>().div_ceil(L_X) as u64)
    }
    pub fn total_out(&self) -> i128 { self.outs.iter().map(|o| o.amount as i128).sum() }
}

/// dx and dc: the last 16 bytes of a ciphertext, and the digest of the rest.
pub fn split_ct(ct: &[u8]) -> (Vec<u8>, Dg) {
    let n = ct.len().saturating_sub(16);
    (ct[n..].to_vec(), b2("SCdc", &ct[..n]))
}
impl Cell {
    pub fn hdrs(&self) -> Vec<u8> { [self.hdr[0].to_le_bytes(), self.hdr[1].to_le_bytes()].concat() }
    /// The cell's three digests: core, compact and rest.
    pub fn digests(&self) -> [Dg; 3] {
        let acts = b2("SCCellActs", &cat(&[self.nf[0], self.nf[1], self.cm[0], self.cm[1]]));
        let (dx, dc) = split_ct(&self.ct);
        [b2("SCCellCore", &cat(&[acts, self.rk, self.lk])),
         b2("SCCellCompact", &[self.hdrs(), dx, by(&dc)].concat()),
         b2("SCCellRest", &[&self.out[..], &by(&b2("SCdm", &self.mem))].concat())]
    }
}
impl Mint {
    pub fn digest(&self) -> Dg {
        let (dx, dc) = split_ct(&self.ct);
        b2("SCMint", &[&self.vm.to_le_bytes()[..], &cat(&[self.cm, self.nonce]), &dx, &by(&dc), &self.out, &by(&b2("SCdm", &self.mem))].concat())
    }
}
impl Token {
    pub fn encode(&self) -> Vec<u8> { if self.j == 0 { vec![0] } else { [&[self.j][..], &cat(&[self.seed, self.sib])].concat() } }
}
pub fn cat(d: &[Dg]) -> Vec<u8> { base::bytes(&d.concat()) }

/// What the identifiers read of a transaction. A device sees the cells of others only in this form.
#[derive(Clone)]
pub struct Outline { pub version: u32, pub branch: u32, pub e: u8, pub x: X, pub cells: Vec<[Dg; 3]>, pub mints: Vec<Dg> }
impl Outline {
    pub fn sections(&self) -> [Dg; 3] {
        std::array::from_fn(|s| list(["SCCore", "SCCompact", "SCRest"][s], &self.cells.iter().map(|c| c[s]).collect::<Vec<_>>()))
    }
    fn id(&self, tag: &str, last: Dg) -> Dg {
        let s = self.sections();
        list(tag, &[slot(&[self.version as u64, self.e as u64]), slot(&[self.branch as u64]), s[0], s[1], s[2],
            b2("SCX", &self.x.encode()), list("SCMints", &self.mints), last])
    }
    pub fn txid(&self) -> Dg { self.id("SCTxId", Z) }
    /// The sighash m, which also covers the outputs being spent.
    pub fn sighash(&self, prev: &[XOut]) -> Dg {
        let mut b = vec![];
        put_size(&mut b, prev.len());
        for p in prev { b.extend(p.encode()); }
        self.id("SCSigHash", b2("SCPrev", &b))
    }
}
pub fn outpoint(txid: &Dg, i: usize) -> Dg { list("SCXOut", &[*txid, slot(&[i as u64])]) }

impl Tx {
    pub fn c(&self) -> usize { self.cells.len() }
    pub fn encode(&self) -> Vec<u8> {
        let mut o = [self.version.to_le_bytes(), self.branch.to_le_bytes()].concat();
        o.extend(self.x.encode());
        put_size(&mut o, self.c());
        if self.c() > 0 { o.push(self.e); }
        for c in &self.cells { o.extend(cat(&[c.nf[0], c.nf[1], c.cm[0], c.cm[1], c.rk, c.lk])); }
        for c in &self.cells { o.extend(c.hdrs()); o.extend(&c.ct); }
        for c in &self.cells { o.extend(&c.out); o.extend(&c.mem); }
        if self.c() == 0 {
            put_size(&mut o, self.mints.len());
            for m in &self.mints {
                o.extend(m.vm.to_le_bytes()); o.extend(cat(&[m.cm, m.nonce]));
                o.extend(&m.ct); o.extend(&m.out); o.extend(&m.mem);
            }
        } else { o.extend(self.token.encode()); }
        for (t, s) in &self.xauth { o.push(*t); o.extend(by(s)); }
        o
    }
    /// ct is the ciphertext length of the branch. Encoding the result must give the same bytes.
    pub fn decode(b: &[u8], ct: usize) -> Option<Tx> {
        let r = &mut Reader::new(b);
        let mut t = Tx { version: r.u32()?, branch: r.u32()?, x: X::decode(r)?, ..Default::default() };
        let c = r.size().filter(|c| 192 * c <= r.rest())?;
        if c > 0 { t.e = r.u8()?; }
        for _ in 0..c {
            t.cells.push(Cell { nf: [r.dg()?, r.dg()?], cm: [r.dg()?, r.dg()?], rk: r.dg()?, lk: r.dg()?, ..Default::default() });
        }
        for x in &mut t.cells { x.hdr = [r.u64()?, r.u64()?]; x.ct = r.vec(ct)?; }
        for x in &mut t.cells { x.out = r.vec(OUT)?; x.mem = r.vec(MEM)?; }
        if c == 0 {
            for _ in 0..r.size().filter(|n| *n <= r.rest())? {
                t.mints.push(Mint { vm: r.u64()?, cm: r.dg()?, nonce: r.dg()?, ct: r.vec(ct)?, out: r.vec(OUT)?, mem: r.vec(MEM)? });
            }
        } else {
            t.token.j = r.u8()?;
            if t.token.j > 0 { t.token.seed = r.dg()?; t.token.sib = r.dg()?; }
        }
        for _ in 0..t.x.ins.len() { t.xauth.push((r.u8()?, r.dg()?)); }
        need("C1.canonical", t.encode() == b).then_some(t)
    }
    pub fn outline(&self) -> Outline {
        Outline { version: self.version, branch: self.branch, e: self.e, x: self.x.clone(),
            cells: self.cells.iter().map(|c| c.digests()).collect(), mints: self.mints.iter().map(|m| m.digest()).collect() }
    }
    pub fn txid(&self) -> Dg { self.outline().txid() }
    /// The authorization digest: the token and the authorization of X.
    pub fn auth(&self) -> Dg {
        let mut b = if self.c() > 0 { self.token.encode() } else { vec![] };
        for (t, s) in &self.xauth { b.push(*t); b.extend(by(s)); }
        b2("SCAuth", &b)
    }
    /// The signed height h = x - 64.
    pub fn height(&self) -> i64 { self.x.expiry as i64 - WINDOW }
    pub fn weight(&self, br: &Branch) -> u64 { if self.c() == 0 { 0 } else { br.weight(self.c(), self.x.weight()) } }
    pub fn fee(&self, br: &Branch) -> i128 { fee(self.weight(br), br.be, self.e) }
    /// The bytes that stay on chain for a body, counted without the stub's own fields.
    pub fn body_len(&self) -> usize { self.encode().len() - 14 }
    /// What the transparent block limit counts.
    pub fn x_bytes(&self) -> usize { self.x.encode().len() + 33 * self.xauth.len() }
    /// The keys of the relay rules: nullifiers and transparent inputs.
    pub fn keys(&self) -> Vec<Dg> {
        self.cells.iter().flat_map(|c| c.nf).chain(self.x.ins.iter().map(|i| i.outpoint)).collect()
    }
    pub fn rks(&self) -> Vec<Dg> { self.cells.iter().map(|c| c.rk).collect() }
    /// The digest that transparent input i signs. first is m_0, or m if there are no cells.
    pub fn x_message(&self, first: &Dg, i: usize, ty: u8) -> Dg { x_message(&self.outline(), first, i, ty) }
    /// The facts d_i under the root rt, for the amount out that the cells give up.
    pub fn facts(&self, rt: &Dg, out: i128) -> Vec<CellFact> {
        (0..self.c()).map(|i| {
            let (c, last) = (&self.cells[i], i + 1 == self.c());
            let next = if last { Z } else { self.cells[i + 1].lk };
            let out = if i == 0 { out as u64 } else { 0 };
            CellFact { first: (i == 0) as u64, last: last as u64, out, root: *rt, nf: c.nf, cm: c.cm, rk: c.rk, lk: c.lk, lk_next: next }
        }).collect()
    }
}
pub fn x_message(o: &Outline, first: &Dg, i: usize, ty: u8) -> Dg {
    if ty != ALL && o.cells.is_empty() {
        return list("SCXOther", &[slot(&[o.branch as u64, o.version as u64]), list("SCXSect", &o.sections())]);
    }
    list("SCXMsg", &[*first, o.x.ins[i].outpoint, slot(&[i as u64, ty as u64])])
}
pub fn fee(w: u64, be: u64, e: u8) -> i128 { (w as i128 * be as i128) << e.min(63) }
pub fn rung(j: u8, fee: i128) -> i128 { ((1i128 << j.min(63)) - 1) * fee }
pub fn full_mask(c: usize) -> u64 { (1u64 << c.min(63)) - 1 }
