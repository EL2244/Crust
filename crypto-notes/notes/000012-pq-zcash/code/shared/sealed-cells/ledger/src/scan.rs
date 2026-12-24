//! A host's view of the chain: the four trials on every cell, and a cache that is rewound with the chain (A.6).
use crate::{account::*, chain::Chain, notes::*, rules::*, tx::*};
use base::Dg;
use kem::Kem;
use values::*;

/// An account as a host holds it.
pub struct Held<K: Kem> { pub account: Account, pub hk: Dg, pub ivk: Ivk<K> }

#[derive(Clone, Debug)]
pub struct Owned {
    pub account: usize, pub height: u64, pub pos: usize, pub note: Note, pub bl: Dg, pub k: Dg, pub meta: Meta, pub nf: Dg,
    pub memo: Option<Vec<u8>>, pub own: bool,
    /// the height and txid of the spend
    pub spent: Option<(u64, Dg)>,
}
impl Owned {
    pub fn value(&self) -> u64 { self.meta.value(self.note.v) }
    pub fn position(&self) -> (u64, usize) { (self.height, self.pos) }
}
/// A record of a payment. confirmed: the cell has the nullifier of a held note or of the account's dummy.
#[derive(Clone, Debug)]
pub struct Sent { pub account: usize, pub height: u64, pub txid: Dg, pub adr: Vec<u8>, pub value: u64, pub confirmed: bool }

#[derive(Clone, Default)]
pub struct View { pub from: u64, hashes: Vec<Dg>, pub notes: Vec<Owned>, pub sent: Vec<Sent> }
impl View {
    /// from is the birthday.
    pub fn new(from: u64) -> View { View { from: from.max(GENESIS), ..Default::default() } }
    /// The last height read.
    pub fn tip(&self) -> u64 { self.from + self.hashes.len() as u64 - 1 }
    pub fn balance(&self, account: usize) -> u64 {
        self.notes.iter().filter(|n| n.account == account && n.spent.is_none()).map(|n| n.value()).sum()
    }
    pub fn sync<K: Kem>(&mut self, c: &Chain, accounts: &[Held<K>]) {
        while let Some(h) = self.hashes.last() {
            if c.hash(self.tip()) == Some(*h) { break; }
            let t = self.tip();
            self.notes.retain(|n| n.height < t);
            self.sent.retain(|s| s.height < t);
            for n in &mut self.notes { n.spent = n.spent.filter(|s| s.0 < t); }
            self.hashes.pop();
        }
        while self.tip() < c.tip() {
            self.block(c, self.tip() + 1, accounts);
            self.hashes.push(c.hash(self.tip() + 1).unwrap());
        }
    }
    fn block<K: Kem>(&mut self, c: &Chain, at: u64, accounts: &[Held<K>]) {
        let (s, br, su) = (c.stored(at).unwrap(), c.rules.at(at), c.rules.design.suite());
        let mut pos = 0;
        let credit = |v: &mut View, a: usize, f: Found, p: &Place, pos: usize, mem: Option<&[u8]>| {
            let nf = nullifier(su, &accounts[a].account.fvk.nk, &f.note.rcm, &f.bl, &s.leaves[pos]);
            let memo = mem.and_then(|m| read_memo(su, &f.k, &p.ad, &p.cm, m));
            v.notes.push(Owned { account: a, height: at, pos, note: f.note, bl: f.bl, k: f.k, meta: p.meta, nf, memo, own: f.d.is_none(), spent: None });
        };
        let receives = |h: &Held<K>| br.dk == *K::id() && base::need("in.payable", br.payable.contains(&h.ivk.ver));
        for (t, id) in s.txs.iter().zip(&s.ids) {
            let bump = rung(t.token.j, t.fee(br)) as u64;
            for (i, cell) in t.cells.iter().enumerate() {
                let place = |j: usize| Place { ad: action_label(&cell.nf[j], &cell.rk, j), rho: cell.nf[j], cm: cell.cm[j], hdr: Some(cell.hdr[j]),
                    meta: Meta::output(if i == 0 && j == 0 { bump } else { 0 }) };
                let p = [place(0), place(1)];
                for (a, h) in accounts.iter().enumerate() {
                    let f = &h.account.fvk;
                    let mut ours = false;
                    for n in self.notes.iter_mut().filter(|n| n.account == a && cell.nf.contains(&n.nf)) {
                        n.spent = n.spent.or(Some((at, *id)));
                        ours = true;
                    }
                    for j in 0..2 { if let Some(x) = trial_own(su, f, &p[j]) { credit(self, a, x, &p[j], pos + j, None); } }
                    if receives(h) { if let Some(x) = trial_in(&h.ivk, &cell.ct, &p[1]) { credit(self, a, x, &p[1], pos + 1, Some(&cell.mem)); } }
                    if let Some(r) = trial_out::<K>(su, &f.ovk, &cell.ct, &cell.out, &p[1]) {
                        let dummy_nf = |j: usize| {
                            let (n, bl) = dummy(su, f, &cell.rk, j);
                            nullifier(su, &f.nk, &n.rcm, &bl, &leaf(&n.cm(su), &Meta::output(0)))
                        };
                        let confirmed = ours || (0..2).any(|j| dummy_nf(j) == cell.nf[j]);
                        self.sent.push(Sent { account: a, height: at, txid: *id, adr: r.adr, value: r.note.v, confirmed });
                    }
                }
                pos += 2;
            }
        }
        for (t, id) in s.txs.iter().zip(&s.ids) { for (k, m) in t.mints.iter().enumerate() {
            let ad = mint_label(at, &s.block.header.prev, k as u64, m.vm, &m.nonce);
            let p = Place { ad, rho: ad, cm: m.cm, hdr: None, meta: Meta::mint(m.vm, at, k as u64) };
            for (a, h) in accounts.iter().enumerate() {
                if receives(h) { if let Some(x) = trial_in(&h.ivk, &m.ct, &p) { credit(self, a, x, &p, pos, Some(&m.mem)); } }
                if let Some(r) = trial_out::<K>(su, &h.account.fvk.ovk, &m.ct, &m.out, &p) {
                    self.sent.push(Sent { account: a, height: at, txid: *id, adr: r.adr, value: m.vm, confirmed: false });
                }
            }
            pos += 1;
        } }
    }
}
