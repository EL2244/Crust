//! The link between members of a shared account (A.6 of the standard-parts design).
use crate::{account::Account, host::Host, wire::*};
use base::{need, Dg};
use kem::{mlkem::{MlKem, Own, CT}, Kem};
use values::Suite::Standard as S;

/// Every message has this length before encryption: room for a plan of 32 cells.
pub const LENGTH: usize = 1 << 18;
pub struct Link { keys: [Dg; 2] }
/// The member who opens the link keeps the throwaway key and sends its nonce and public key.
pub struct Opening { dk: <Own as MlKem>::Dk, pub nonce: Dg, pub ek: Vec<u8> }

fn keys(a: &Account, text: &[u8], nonces: [&Dg; 2], secret: &[u8], seats: [u8; 2]) -> [Dg; 2] {
    let text = by(&S.h2("link.text", &[text]));
    seats.map(|s| S.f(&a.vs, "link", &[&text, &by(nonces[0]), &by(nonces[1]), secret, &[s]]))
}
fn coins<K: Kem>(h: &mut Host<K>, account: usize, nonces: &[Dg], n: usize) -> Vec<u8> {
    let z = h.fresh();
    S.gn("link", &[&by(&z), &by(&h.accounts[account].hk), &by(&S.h2("link.text", &[&h.texts()])), &crate::tx::cat(nonces)], n)
}
pub fn open<K: Kem>(h: &mut Host<K>, account: usize) -> Opening {
    let nonce = h.fresh();
    let (dk, ek) = Own::keygen(&coins(h, account, &[nonce], 64).try_into().unwrap());
    Opening { dk, nonce, ek }
}
/// The other member answers with its nonce and a ciphertext. seats are its own and the opener's.
pub fn answer<K: Kem>(h: &mut Host<K>, account: usize, nonce: &Dg, ek: &[u8], seats: [u8; 2]) -> Option<(Link, Dg, [u8; CT])> {
    if !kem::mlkem::check_key(ek) { return None; }
    let own = h.fresh();
    let (secret, ct) = Own::encaps(ek, &coins(h, account, &[*nonce, own], 32).try_into().unwrap());
    Some((Link { keys: keys(&h.accounts[account].account, &h.texts(), [nonce, &own], &secret, seats) }, own, ct))
}
pub fn finish<K: Kem>(h: &Host<K>, account: usize, o: Opening, nonce: &Dg, ct: &[u8; CT], seats: [u8; 2]) -> Link {
    Link { keys: keys(&h.accounts[account].account, &h.texts(), [&o.nonce, nonce], &Own::decaps(&o.dk, ct), seats) }
}
impl Link {
    pub fn send(&self, x: &[u8]) -> Vec<u8> {
        let mut p = [x, &[0x80]].concat();
        assert!(p.len() <= LENGTH);
        p.resize(LENGTH, 0);
        let k = by(&self.keys[0]);
        let tag = S.fnn(&k, "link.mac", &[&p], 16);
        let body = xor(&p, &S.fnn(&k, "link.pad", &[&tag], LENGTH));
        [tag, body].concat()
    }
    pub fn receive(&self, c: &[u8]) -> Option<Vec<u8>> {
        if c.len() != 16 + LENGTH { return None; }
        let k = by(&self.keys[1]);
        let mut p = xor(&c[16..], &S.fnn(&k, "link.pad", &[&c[..16]], LENGTH));
        if !need("link.tag", S.fnn(&k, "link.mac", &[&p], 16) == c[..16]) { return None; }
        p.truncate(p.iter().rposition(|b| *b != 0).filter(|n| p[*n] == 0x80)?);
        Some(p)
    }
}
