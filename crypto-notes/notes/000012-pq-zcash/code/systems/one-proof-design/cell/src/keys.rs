//! Keys, accounts and the signing device (Appendix D).
use crate::{tx::*, values::*};
use base::*;
use sigrows::one_call::{akey, prove, Ch};
fn cshake(letter: &str, tag: &str, x: &[&[u8]]) -> Dg { use tiny_keccak::Hasher; let mut h = tiny_keccak::CShake::v256(b"", format!("pq shielded test/{letter}/{tag}").as_bytes()); for p in x { h.update(p); } let mut o = [0; 32]; h.finalize(&mut o); words(&o).try_into().unwrap() }
/// F is a PRF with its key first; H2 is a hash.
pub fn prf(k: &Dg, tag: &str, x: &[u8]) -> Dg { cshake("F", tag, &[&bytes(k), x]) }
pub fn hash(tag: &str, x: &[u8]) -> Dg { cshake("H", tag, &[x]) }
pub const NET: u8 = 1; pub const VER: u8 = 1; pub const SET: u8 = 4;
/// kind is 0 for a single account, and 1 + its highest class for a shared one
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct KeyPath { pub kind: u8, pub idx: Dg }
impl KeyPath { fn bytes(&self) -> Vec<u8> { [&[NET, VER, self.kind][..], &bytes(&self.idx), &bytes(&hash("ver", b"key version 1"))].concat() } }
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Member { pub kd: Dg, pub salt: Dg, pub view: Dg }
/// An account's text, and the keys that it yields.
#[derive(Clone, Debug, PartialEq)]
pub struct Account { pub path: KeyPath, pub t: u64, pub class: u8, pub members: Vec<Member>, pub tree: KeyTree, pub mask: Mask, pub pol: Dg, pub nk: Ex, pub ow: Dg, dk: Dg, chg: Dg }
impl Account {
    pub fn new(path: KeyPath, t: u64, class: u8, mut members: Vec<Member>) -> Option<Account> { let n = members.len() as u64; members.sort_by_key(|m| bytes(&m.kd));
        if !(need("acct.n", n <= 15 && 1 <= t && t <= n) && need("acct.t", t <= 4) && need("acct.kind", if path.kind == 0 { n == 1 && class == 2 } else { class <= 2 && path.kind == class + 1 }) && need("acct.index", path.kind != 0 || path.idx[0] < 64 && path.idx[1..] == [0; 3]) && need("acct.majority", n == 1 || class == 0 || 2 * t > n) && need("acct.distinct", members.windows(2).all(|w| w[0].kd != w[1].kd))) { return None; }
        let text = [path.bytes(), vec![ALG as u8, t as u8, n as u8, class], members.iter().flat_map(|m| bytes(&[m.kd, m.salt, m.view].concat())).collect()].concat(); let vs = hash("view", &text);
        let tree = KeyTree::new((0..16).map(|i| match members.get(i) { Some(m) => key_leaf(&m.kd, &m.salt), None if i == 15 => filler_leaf(&hash("bind", &bytes(&vs))), None => filler_leaf(&prf(&vs, "fill", &[i as u8])) }).collect());
        let mask = ex("pol", &prf(&vs, "pol", &[])).s; let pol = policy(ALG, t, &tree.root(), &mask); let nk = ex("ow", &hash("nk", &bytes(&[prf(&vs, "nk", &[]), pol].concat()))); let ow = owner(&nk, &pol);
        let vr = prf(&vs, "vr", &[]); Some(Account { path, t, class, members, tree, mask, pol, nk, ow, dk: prf(&vr, "dk", &bytes(&ow)), chg: prf(&vr, "chg", &[]) }) }
    pub fn blind(&self, d: u64) -> Ex { ex("pk", &prf(&self.dk, "bl", &d.to_le_bytes())) }
    pub fn address(&self, d: u64) -> Dg { address(&self.ow, &self.blind(d)) }
    fn note_key(&self, c: &Cell, j: usize) -> Dg { prf(&self.chg, "note", &bytes(&b2("OPLabel", &bytes(&[c.nf[j], c.rk, [j as u64, 0, 0, 0]].concat())))) }
    fn pad(k: &Dg, cm: &Dg) -> u64 { prf(k, "pad", &bytes(cm))[0] }
    /// Output j of cell c as this account's own, of value v: the note, its blind and the masked value.
    pub fn own(&self, c: &Cell, j: usize, v: u64) -> (Note, Ex, u64) { let k = self.note_key(c, j); let bl = ex("pk", &prf(&k, "bl", &bytes(&self.ow))); let pk = address(&self.ow, &bl);
        let n = Note { v, rho: c.nf[j], rcm: ex("cm", &prf(&k, "rcm", &bytes(&[pk, [v, 0, 0, 0], c.nf[j]].concat()))), pk }; (n, bl, v ^ Account::pad(&k, &n.cm())) }
    /// The trial that finds an own output from the cell alone.
    pub fn find(&self, c: &Cell, j: usize) -> Option<(Note, Ex)> { let v = c.hdr(j)? ^ Account::pad(&self.note_key(c, j), &c.cm[j]); let (n, bl, _) = self.own(c, j, v); (v < VMAX && n.cm() == c.cm[j]).then_some((n, bl)) }
    pub fn seat(&self, kd: &Dg) -> Option<usize> { self.members.iter().position(|m| m.kd == *kd) }
}
/// An input: the account that owns it, the blind of its address, the note and its entry's words.
#[derive(Clone, Copy, Debug, Default)] pub struct Input { pub acct: usize, pub bl: Ex, pub note: Note, pub meta: Meta }
impl Input { pub fn nf(&self, a: &Account) -> Dg { nullifier(&entry(&self.note.cm(), &self.meta), &a.nk.v, &self.note.rcm.v, &self.bl.v) } }
/// An output; mine names the account if it is the payer's own.
#[derive(Clone, Copy, Debug, Default)] pub struct Output { pub note: Note, pub mine: Option<usize> }
#[derive(Clone, Debug)]
pub struct Request { pub tx: Tx, pub span: u64, pub class: u8, pub pinned: Dg, pub accts: Vec<Account>, /** the actions of the span's cells, in order */ pub acts: Vec<(Input, Output)>, /** amount and seed of each fee gate */ pub gates: [(u64, Dg); 2] }
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Screen { pub inp: i128, pub kept: i128, pub named: i128, pub cap: i128, pub rest: i128 }
/// The device stores a seed and nothing else.
pub struct Device { seed: Dg, pub firmware: Dg }
impl Device {
    pub fn new(seed: Dg) -> Device { Device { seed, firmware: sigrows::build() } }
    fn ask(&self, p: &KeyPath) -> Dg { prf(&self.seed, "ask", &p.bytes()) }
    pub fn member(&self, p: &KeyPath) -> Member { Member { kd: akey(&self.ask(p)), salt: prf(&self.seed, "uw", &p.bytes()), view: prf(&self.seed, "view", &p.bytes()) } }
    pub fn single(&self, idx: u64) -> Account { let p = KeyPath { kind: 0, idx: [idx, 0, 0, 0] }; Account::new(p, 1, 2, vec![self.member(&p)]).unwrap() }
    /// The randomness hashes the key, the set, the firmware, the message, the request and the draw. Two runs must agree.
    pub fn sign(&self, p: &KeyPath, msg: &Dg, request: &Dg, draw: &Dg) -> Option<Vec<u64>> {
        let run = || { let seed = std::hint::black_box(self.seed); let ask = prf(&seed, "ask", &p.bytes()); let kd = akey(&ask);
            let coin = prf(&prf(&seed, "ck", &p.bytes()), "coin", &[bytes(&kd), vec![SET], bytes(&[self.firmware, *msg, *request, *draw].concat())].concat());
            prove(24, &ask, &kd, msg, &coin, Ch { strict: true, ..Default::default() }).0 };
        let (x, y) = (run(), run()); (x == y && !x.is_empty()).then_some(x) }
    /// Steps 1 to 4 of an approval: what the screen shows, and the message.
    pub fn review(&self, q: &Request) -> Result<(Screen, Dg), &'static str> { let no = |n: &'static str, ok: bool| if need(n, ok) { Ok(()) } else { Err(n) };
        let (tx, c) = (&q.tx, q.tx.cells.len()); let cells: Vec<usize> = (0..c).filter(|i| q.span >> i & 1 == 1).collect();
        no("dev.span", q.span >> c == 0 && !cells.is_empty() && q.acts.len() == 2 * cells.len())?;
        no("dev.accounts", q.accts.len() == 1 || q.accts.len() <= 4 && q.accts.iter().all(|a| a.path.kind == 0))?;
        no("dev.index", q.accts.len() == 1 || q.accts.iter().all(|a| a.path.kind != 0 || a.path.idx[0] < 8))?;
        no("dev.text", q.accts.iter().all(|a| Account::new(a.path, a.t, a.class, a.members.clone()).as_ref() == Some(a)))?; // the keys come from the text
        no("dev.member", q.accts.iter().all(|a| a.members.contains(&self.member(&a.path))))?; no("dev.class", q.accts.iter().all(|a| q.class <= a.class))?;
        let (phi, mut s) = (tx.fee() as i128, Screen::default());
        for (k, (i, o)) in q.acts.iter().enumerate() { let (cell, a) = (&tx.cells[cells[k / 2]], q.accts.get(i.acct).ok_or("dev.input")?);
            no("dev.input", i.note.pk == address(&a.ow, &i.bl) && i.nf(a) == cell.nf[k % 2])?; no("dev.output", o.note.rho == cell.nf[k % 2] && o.note.cm() == cell.cm[k % 2])?;
            s.inp += worth(i.note.v, &i.meta) as i128;
            match o.mine { Some(a) => { let (n, _, hdr) = q.accts.get(a).ok_or("dev.mine")?.own(cell, k % 2, o.note.v);
                no("dev.mine", n == o.note)?; no("dev.found", n.v < VMAX && cell.hdr(k % 2) == Some(hdr))?; s.kept += o.note.v as i128 } None => s.named += o.note.v as i128 } }
        let head = q.span & 1 == 1;
        if head { let g = q.gates.map(|(a, seed)| link(a, 0, &ex("gate", &seed).s)); no("dev.gates", gates(&g[0], &g[1]) == tx.cells[0].lk)?;
            no("dev.rungs", (0..2).all(|j| q.gates[j].0 == 0 || q.gates[j].0 as i128 == ((2 << j) - 1) * phi))?; s.cap = q.gates[0].0.max(q.gates[1].0) as i128;
            no("dev.change", q.acts[0].1.mine.is_some() && q.acts[0].1.note.v as i128 >= s.cap)?; s.kept -= s.cap;
            s.inp += tx.xin.iter().map(|x| x.1 as i128).sum::<i128>(); s.named += tx.xout.iter().map(|x| x.1 as i128).sum::<i128>(); }
        s.rest = s.inp - s.kept - s.named - s.cap;
        no("dev.share", s.rest <= ((4 * cells.len() + head as usize * (1 + tx.nx())) as u64 * tx.unit()) as i128)?;
        Ok((s, message(&pinned(q.class, &tx.sighash(), &q.pinned), q.span))) }
    /// Step 5: one signature for each account of the request.
    pub fn approve(&self, q: &Request, draw: &Dg) -> Result<(Screen, Vec<Vec<u64>>), &'static str> { let (s, msg) = self.review(q)?;
        let req = b2("OPRequest", &bytes(&[&msg[..], &q.accts.iter().flat_map(|a| a.pol).collect::<Vec<_>>()].concat()));
        Ok((s, q.accts.iter().map(|a| self.sign(&a.path, &msg, &req, draw).ok_or("dev.twice")).collect::<Result<_, _>>()?)) }
}
