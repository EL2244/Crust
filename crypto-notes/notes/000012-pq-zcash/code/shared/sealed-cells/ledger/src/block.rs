//! Blocks: the header stub, its commitments, the stream columns and the evidence (A.4, A.11).
use crate::tx::*;
use crate::wire::*;
use values::{b2, list};
use base::Dg;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Header {
    pub prev: Dg, pub count: u64, pub nonce: u64, pub pool: u64, pub branch: u32,
    pub nr: Dg, pub txids: Dg, pub wtxids: Dg, pub evidence: Dg, pub bare: Dg, pub root: Dg, pub cs: Dg,
}
impl Header {
    pub fn hash(&self) -> Dg {
        list("SCHeader", &[self.prev, [self.count, self.nonce, self.pool, self.branch as u64], self.nr,
            self.txids, self.wtxids, self.evidence, self.bare, self.root, self.cs])
    }
}

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Block {
    pub header: Header,
    /// The coinbase comes first.
    pub txs: Vec<Vec<u8>>,
    /// One byte for each transaction with cells: 0 for bare, n for seal n.
    pub stamps: Vec<u8>,
    pub seals: Vec<Vec<u8>>,
    pub bare: Vec<Vec<u8>>,
}
impl Block {
    pub fn evidence_digest(&self) -> Dg { list("SCEvid", &[b2("SCOf", &self.stamps), blobs("SCSeals", &self.seals)]) }
    pub fn bare_digest(&self) -> Dg { blobs("SCBare", &self.bare) }
    /// Bytes of evidence: the stamp bytes, and each object with a 4-byte length.
    pub fn evidence_len(&self) -> usize {
        self.stamps.len() + self.seals.iter().chain(&self.bare).map(|o| 4 + o.len()).sum::<usize>()
    }
}

fn blobs(tag: &str, b: &[Vec<u8>]) -> Dg { values::blobs(tag, &b.iter().map(|x| &x[..]).collect::<Vec<_>>()) }
pub fn txids_digest(ids: &[Dg]) -> Dg { list("SCTxIds", ids) }
pub fn wtxids_digest(ids: &[Dg], txs: &[Tx]) -> Dg {
    list("SCWtxIds", &ids.iter().zip(txs).flat_map(|(i, t)| [*i, t.auth()]).collect::<Vec<_>>())
}

/// Columns T and O.
pub fn columns(txs: &[Tx]) -> [Vec<u8>; 2] {
    let (mut t, mut o) = (vec![], vec![]);
    for x in txs {
        let n = if x.c() == 0 { x.mints.len() as u64 } else { x.x.weight() };
        t.extend([x.c() as u8, n as u8, x.e, x.token.j]);
        t.extend(x.x.expiry.to_le_bytes());
        for c in &x.cells {
            let (dx, dc) = split_ct(&c.ct);
            t.extend(cat(&[c.nf[0], c.nf[1], c.cm[0], c.cm[1], c.rk]));
            t.extend(c.hdrs()); t.extend(dx); t.extend(by(&dc));
            o.extend(&c.out);
        }
        for m in &x.mints {
            let (dx, dc) = split_ct(&m.ct);
            t.extend(m.vm.to_le_bytes()); t.extend(cat(&[m.cm, m.nonce])); t.extend(dx); t.extend(by(&dc));
            o.extend(&m.out);
        }
    }
    [t, o]
}
pub fn stream_digest(txs: &[Tx]) -> Dg { blobs("SCCs", &columns(txs)) }
