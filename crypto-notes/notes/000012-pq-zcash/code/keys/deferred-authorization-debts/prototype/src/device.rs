//! Members, their devices and their exports (Section 2 of the page), with the two signers of Section 7.
use crate::hidden;
use ledger::bundle::Plan;
use ledger::keys::{Account, Seat};
use ledger::net::{tag, Net};
use ledger::{bytes, num, num2, word, Rng, W};
use shifted_keys::signer::{debt_words, Export, Link, Params, RowWitness, B64};
use shifted_keys::wire::{dummy, verify_debt_row, Request, Signer};
use std::rc::Rc;

/// Tags of the calls debt, owe, cov, the link leaf's list, the spill of a walk, tx and clr.
pub const DEBT: u64 = 1051;
pub const OWE: u64 = 1052;
pub const COV: u64 = 1053;
pub const LINKS: u64 = 1054;
pub const SPILL: u64 = 1055;
pub const TX: u64 = 1057;
pub const CLR: u64 = 203;

pub fn b32(w: &W) -> [u8; 32] {
    bytes(&[*w]).try_into().unwrap()
}
/// The message for all groups of a plan.
pub fn message(net: &Net, plan: &Plan) -> W {
    net.h2(tag::MSG, &plan.head.txid(net), &num2(0, plan.groups.len() as u64))
}

/// A hidden signature, as the variables of the circuit that checks it.
#[derive(Clone)]
pub struct Approval {
    pub seat: usize,
    pub msg: W,
    pub vars: Rc<Vec<u64>>,
}
impl Approval {
    /// The host's side: None if the bytes are no signature under the key.
    pub fn read(net: &Net, seat: usize, pk: &W, msg: W, sig: &[u8]) -> Option<Approval> {
        let s = hidden::Signature::from_bytes(sig).filter(|s| hidden::verify(&net.chid, pk, &msg, s))?;
        Some(Approval { seat, msg, vars: Rc::new(hidden::circuit_vars(&net.chid, pk, &msg, &s)) })
    }
}

/// What a host holds of a member of kind W.
#[derive(Clone)]
pub struct Member {
    pub export: Export,
    pub build: W,
    pub ak: W,
    /// the word hashed beside ak
    pub beside: W,
}
/// A draw: the request, the debt and its openings, and the witness of the link.
#[derive(Clone)]
pub struct Draw {
    pub request: Request,
    pub link: Link,
    pub xi: W,
    pub kd: W,
    pub k: W,
}
impl Member {
    pub fn draw(&self, net: &Net, p: &Params, rng: &mut Rng, m: &W, txid: &W) -> Draw {
        let q = Request::Debt { build: b32(&self.build), theta: theta(rng), a: 0, kd: [0; 32], m: b32(m), iota: b32(txid) };
        let (request, s) = q.draw(p, &self.export);
        let (xi, _, f) = debt_words(p, &s.sr, s.a, &b32(m), &b32(txid));
        let kd = word(&s.kd);
        Draw { request, link: Link::new(p, &self.export, &s), xi: word(&xi), kd, k: net.h2(DEBT, &word(&f), &kd) }
    }
}
fn theta(rng: &mut Rng) -> B64 {
    bytes(&[rng.word(), rng.word()]).try_into().unwrap()
}

/// A row that has passed Ver, with the words that it gives.
#[derive(Clone)]
pub struct Row {
    pub bytes: Vec<u8>,
    pub f: W,
    pub kd: W,
    pub k: W,
    pub witness: RowWitness,
}
impl Row {
    pub fn read(net: &Net, p: &Params, bytes: &[u8], txid: &W) -> Option<Row> {
        let (f, kd, witness) = verify_debt_row(p, bytes, &b32(txid))?;
        let (f, kd) = (word(&f), word(&kd));
        Some(Row { bytes: bytes.to_vec(), f, kd, k: net.h2(DEBT, &f, &kd), witness })
    }
    /// From a device's reply. None if it refused.
    pub fn assemble(net: &Net, p: &Params, d: &Draw, reply: &[u8], txid: &W) -> Option<Row> {
        Row::read(net, p, &[&d.link.key()[..], reply].concat(), txid).filter(|r| r.k == d.k)
    }
    /// The same code under a throwaway key, on a random message.
    pub fn dummy(net: &Net, p: &Params, rng: &mut Rng, txid: &W) -> Row {
        loop {
            let q = Request::Debt { build: [0; 32], theta: theta(rng), a: 0, kd: [0; 32], m: b32(&rng.word()), iota: b32(txid) };
            if let Ok(s) = dummy(p, b32(&rng.word()), q) {
                return Row::read(net, p, &s.row(), txid).expect("a dummy verifies");
            }
        }
    }
}

/// A device: a function of its seed and the request. Calling it stands for the user's approval.
pub struct Device {
    key: hidden::Key,
    clear: Option<Signer>,
    second: W,
}
impl Device {
    pub fn new(net: &Net, seed: W, kind_w: bool) -> Device {
        let sub = |i: u64| net.h(tag::KEY, &[seed, num(i)]);
        let clear = kind_w.then(|| Signer::new(b32(&sub(11)), b32(&num(1))));
        Device { key: hidden::Key::new(&sub(10), &net.chid), clear, second: sub(12) }
    }
    pub fn export(&self, p: &Params) -> Option<Member> {
        let (s, export) = self.clear.as_ref().map(|s| (s, s.export(p)))?;
        Some(Member { ak: word(&export.lk(p)), export, build: word(&s.build), beside: self.second })
    }
    /// The two words of the member's leaf. The second is a call under the tag clr just for kind W.
    pub fn seat(&self, net: &Net, p: &Params) -> Seat {
        (self.key.vk, self.export(p).map_or(net.h(tag::TOKEN, &[self.second]), |m| net.h2(CLR, &m.ak, &m.beside)))
    }
    /// Finds its seat, rebuilds the groups on the account, and rebuilds the message.
    fn rebuild(&self, net: &Net, p: &Params, acct: &Account, plan: &Plan) -> Result<W, &'static str> {
        acct.policy.seats.contains(&self.seat(net, p)).then_some(()).ok_or("not a member")?;
        plan.device_checks(net, acct)?;
        Ok(message(net, plan))
    }
    pub fn sign(&self, net: &Net, p: &Params, acct: &Account, plan: &Plan) -> Result<Vec<u8>, &'static str> {
        Ok(self.key.sign(&self.rebuild(net, p, acct, plan)?).ok_or("search")?.to_bytes())
    }
    /// The reply to a draw. The message and the identifier in the request are replaced by those that the device rebuilt.
    pub fn reply(&self, net: &Net, p: &Params, acct: &Account, plan: &Plan, q: &Request) -> Result<Vec<u8>, &'static str> {
        let (m, iota) = (b32(&self.rebuild(net, p, acct, plan)?), b32(&plan.head.txid(net)));
        let Request::Debt { build, theta, a, kd, .. } = q.clone() else { return Err("malformed") };
        let s = self.clear.as_ref().ok_or("no clear signer")?;
        s.answer(p, &Request::Debt { build, theta, a, kd, m, iota }).map(|r| r.0).map_err(|_| "refused")
    }
    /// For idle checks and for thieves: a hidden signature on any word.
    pub fn sign_word(&self, net: &Net, seat: usize, m: W) -> Approval {
        Approval::read(net, seat, &self.key.vk, m, &self.key.sign(&m).unwrap().to_bytes()).unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{registry::Ring, world::Wallet};
    /// Lean computes the word of this account from its own definition of accounts.
    #[test]
    fn lean_has_this_account() {
        let net = Net::test();
        let ring = Ring::new(&net);
        let w = Wallet::new(&net, &ring, 3, 2, &[true, true, false]);
        let s = |x: &W| format!("⟨{}, {}, {}, {}⟩", x[0], x[1], x[2], x[3]);
        let member = |d: &Device| {
            format!(
                "({}, {}, {})",
                s(&d.key.vk),
                d.export(&ring.p).map_or("none".into(), |m| format!("some {}", s(&m.ak))),
                s(&d.second)
            )
        };
        let lean = include_str!("../../../../../lean/keys/deferred-authorization-debts/AuthorizationDebts/PrototypeAccount.lean");
        let lines = [
            format!("def chid : W4 := {}", s(&net.chid)),
            format!("def hv : W4 := {}", s(&w.account.policy.hv)),
            format!("def word : W4 := {}", s(&w.account.avk)),
        ];
        for l in
            lines.into_iter().chain(w.devices.iter().enumerate().map(|(i, d)| format!("def seat{i} : Mem W4 := {}", member(d))))
        {
            assert!(lean.lines().any(|x| x == l), "{l}");
        }
    }
}
