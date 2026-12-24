//! Transactions with several provers, balanced by links or by the optional masked sum (bus). Each prover releases its part under a lock that opens only if all saw the same transaction.
use crate::{device::Shown, host::*, net::*, R}; use base::*; use prover::field::F; use payment::tx::*;
/// seeds[j] is shared with party j; the masks multiply to one.
pub fn mask(i: usize, seeds: &[Dg]) -> [u64; 3] { seeds.iter().enumerate().filter(|s| s.0 != i).fold(F::ONE, |a, (j, s)| { let r = prf(s, 1, 0); let r = F([r[0] | 1, r[1], r[2]]); a * if j > i { r } else { r.inv() } }).0 }
fn share(seed: &Dg, to: usize, sig: &Dg) -> Dg { keyed(seed, &[&[to as u64][..], sig].concat()) }
fn pad(k: &Dg, nonce: &Dg, x: &[u8]) -> Vec<u8> { shake("lock", &bytes(&[*k, *nonce].concat()), x.len()).iter().zip(x).map(|(a, b)| a ^ b).collect() }
fn xor(v: impl Iterator<Item = Dg>) -> Dg { v.fold(Z, |a, b| std::array::from_fn(|i| a[i] ^ b[i])) }
pub struct Session { pub i: usize, pub seeds: Vec<Dg>, pub d: Draft, pub answered: Option<Dg> }
#[derive(Clone)] pub struct Locked { pub nonce: Dg, pub ct: Vec<u8>, pub shares: Vec<Dg> }
/// Round 1: effecting fields only.
pub fn offer(d: &Draft) -> Vec<Part> { d.open.iter().map(|o| { let q = &d.tx.parts[o.i]; Part { level: 0, w: q.w0(), anchor: 0, port: None, z: [0; 3], entries: vec![Default::default(); q.entries.len()], ..q.clone() } }).collect() }
impl Session { /// Round 2: approve the whole body, prove, and release under the lock.
    pub fn answer<B: Backend>(&mut self, w: &mut Wallet, n: &Net<B>, body: &Tx, srv: &mut Srv, user: &mut dyn FnMut(&Shown) -> bool) -> R<Locked> { let p = &n.ch.p; let sig = body.sighash(p); must!("joint.once", self.answered.map_or(true, |s| s == sig));
        let mut d = self.d.clone(); (d.tx, d.solo) = (body.clone(), false); w.sign(p, &mut d, user)?; self.answered = Some(sig); let st = w.prove(n, &mut d, srv)?;
        let one = Tx { expiry: body.expiry, parts: vec![d.tx.parts[d.open[0].i].clone()], ..Default::default() }.encode(p); let m = [&(one.len() as u32).to_le_bytes()[..], &one, &n.b.encode(&st[0])].concat(); w.drafts.push(d);
        let k = xor(self.seeds.iter().enumerate().filter(|s| s.0 != self.i && on("joint.lock")).map(|s| share(s.1, self.i, &sig))); let nonce = if on("joint.nonce") { keyed(&k, &b2("pq-lock", &m)) } else { Z }; Ok(Locked { nonce, ct: pad(&k, &nonce, &m), shares: self.seeds.iter().enumerate().map(|(j, s)| if j == self.i { Z } else { share(s, j, &sig) }).collect() }) }
    /// what a corrupt party can release for any view
    pub fn forge(&self, to: usize, sig: &Dg) -> Dg { share(&self.seeds[to], to, sig) } }
pub fn unlock<B: Backend>(n: &Net<B>, i: usize, all: &[Locked]) -> Option<(Part, Vec<u8>)> { if i >= all.len() || all.iter().any(|l| l.shares.len() <= i) { return None; } let m = pad(&xor(all.iter().filter(|_| on("joint.lock")).map(|l| l.shares[i])), &all[i].nonce, &all[i].ct); let l = 4 + u32::from_le_bytes(m.get(..4)?.try_into().ok()?) as usize; Some((Tx::decode(&n.ch.p, m.get(4..l)?)?.parts.pop()?, m[l..].to_vec())) }
pub fn finish<B: Backend>(n: &mut Net<B>, body: &Tx, all: &[Locked]) -> R<()> { let mut tx = body.clone(); let mut pr = vec![]; for i in 0..all.len() { let (q, s) = unlock(n, i, all).ok_or("locked")?; *tx.parts.get_mut(i).ok_or("locked")? = q; pr.push(s); }
    let ds = n.ch.check_tx(&n.b, &tx, false)?.1; let st = pr.iter().zip(&ds).map(|(b, d)| n.b.decode(b, &[*d]).ok_or("stamp")).collect::<R<_>>()?; n.submit(tx, st) }
