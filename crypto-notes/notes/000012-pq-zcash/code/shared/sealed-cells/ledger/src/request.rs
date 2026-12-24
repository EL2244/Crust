//! What a host sends to a device for APPROVE, as a stream of bytes.
use crate::{account::*, notes::Address, rules::*, tx::*, wire::*};
use base::Dg;
use values::{Mask, Meta};

/// A ref names an account to the device.
#[derive(Clone, PartialEq, Debug)]
pub enum Ref { Single(KeyPath), Shared(Za) }
impl Ref {
    pub fn of(za: &Za) -> Ref { if za.path.shared() { Ref::Shared(za.clone()) } else { Ref::Single(za.path) } }
    pub fn encode(&self) -> Vec<u8> {
        match self {
            Ref::Single(p) => p.encode(),
            Ref::Shared(z) => {
                let mut o = z.path.encode();
                o.extend([z.t as u8, z.members.len() as u8]);
                for m in &z.members { o.extend(cat(&[m.kd, m.uw, m.vb])); }
                o
            }
        }
    }
}

/// The opening of a spent note, under ref number r.
#[derive(Clone, Default, Debug)]
pub struct Spend { pub r: u8, pub v: u64, pub rho: Dg, pub rcm: Dg, pub bl: Dg, pub meta: Meta }
#[derive(Clone, Debug)]
pub enum Create { Own { v: u64 }, Pay { to: Address, v: u64, fs: Dg, text: Vec<u8> } }
impl Create {
    pub fn value(&self) -> u64 { match self { Create::Own { v } | Create::Pay { v, .. } => *v } }
}
#[derive(Clone, Debug)]
pub enum Part { Whole { cell: Cell, spend: [Spend; 2], create: [Create; 2] }, Digests([Dg; 3]) }

#[derive(Clone, Debug)]
pub struct Approve {
    pub refs: Vec<Ref>, pub home: u8, pub mask: u64, pub branch: u32,
    /// the number of named lines
    pub named: u32,
    pub version: u32, pub e: u8, pub class: u8, pub block: Dg,
    pub x: X, pub prev: Vec<XOut>,
    /// change flag and index of each transparent input's key
    pub xpaths: Vec<(u8, u32)>,
    /// amount and mask of each gate; the seeds stay with the builder
    pub gates: [(u64, Mask); 2],
    pub cells: Vec<Part>,
}
impl Approve {
    /// Under a flat authority proof the device computes the mask, and the stream does not hold it.
    pub fn encode(&self, design: Design) -> Vec<u8> {
        let mut o = vec![self.refs.len() as u8];
        for r in &self.refs { o.extend(r.encode()); }
        o.extend([self.home, self.cells.len() as u8]);
        if !design.flat() { o.extend(self.mask.to_le_bytes()); }
        for w in [self.branch, self.named, self.version] { o.extend(w.to_le_bytes()); }
        o.extend([self.e, self.class]);
        o.extend(by(&self.block));
        o.extend(self.x.encode());
        for (i, p) in self.prev.iter().enumerate() {
            let (change, index) = self.xpaths.get(i).copied().unwrap_or_default();
            o.extend(p.encode()); o.push(change); o.extend(index.to_le_bytes());
        }
        for (a, s) in &self.gates { o.extend(a.to_le_bytes()); o.extend(base::bytes(s)); }
        for p in &self.cells {
            match p {
                Part::Digests(d) => { o.push(0); o.extend(cat(d)); }
                Part::Whole { cell: c, spend, create } => {
                    o.push(1);
                    o.extend(cat(&[c.nf[0], c.nf[1], c.cm[0], c.cm[1], c.rk, c.lk]));
                    o.extend(c.hdrs()); o.extend(&c.ct); o.extend(&c.out); o.extend(&c.mem);
                    for s in spend {
                        o.push(s.r); o.extend(s.v.to_le_bytes());
                        o.extend(cat(&[s.rho, s.rcm, s.bl, s.meta.words()]));
                    }
                    for x in create {
                        o.push(matches!(x, Create::Pay { .. }) as u8);
                        o.extend(x.value().to_le_bytes());
                        if let Create::Pay { to, fs, text, .. } = x {
                            o.extend(to.encode()); o.extend(by(fs));
                            o.extend((text.len() as u16).to_le_bytes()); o.extend(text);
                        }
                    }
                }
            }
        }
        o
    }
}

/// The subject of an attestation.
#[derive(Clone, PartialEq, Debug)]
pub enum Subject {
    /// Output a of a mined transaction, with the mined cell's digests.
    Payer { txid: Dg, a: u64, nf: Dg, cm: Dg, cell: [Dg; 3] },
    /// A fingerprint.
    Addr(Dg),
}
impl Subject {
    pub fn kind(&self) -> u8 { matches!(self, Subject::Addr(_)) as u8 }
    fn encode(&self) -> Vec<u8> {
        match self {
            Subject::Payer { txid, a, nf, cm, cell } => cat(&[*txid, slot(&[*a]), *nf, *cm, values::list("SCSubjCell", cell)]),
            Subject::Addr(fp) => by(fp),
        }
    }
    /// m'
    pub fn digest(&self, branch: u32, nu: &Dg, rk: &Dg, text: &[u8]) -> Dg {
        let s = values::b2("SCSubject", &self.encode());
        values::b2("SCAttest", &[&branch.to_le_bytes()[..], &[self.kind()], &cat(&[s, *nu, *rk]), text].concat())
    }
}
