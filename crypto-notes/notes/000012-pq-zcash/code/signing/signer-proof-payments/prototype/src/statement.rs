//! The words that validators compute (Section 3, *The statement*; RecursiveNode/StampCheckLemmas.lean).
use crate::Setting;
use ledger::{bundle::Body, net::tag, num, num2, witness::Book, W, Z};
use std::collections::HashSet;

pub const LINK: u64 = 1050;
pub const PROVED: u64 = 1051;
pub const V: u64 = 1071;
pub const FIN: u64 = 1072;
pub const BLINDER: u64 = 1073;
pub const OK: u64 = 1074;

/// A blinded key with a key proof on a message.
#[derive(Clone, PartialEq, Debug)]
pub struct KeyProof {
    pub f: W,
    pub u: W,
    pub bytes: Vec<u8>,
}

/// A body with its blinded key.
#[derive(Clone, PartialEq, Debug)]
pub struct Payment {
    pub body: Body,
    pub u: W,
}

impl Setting {
    /// the message that devices sign
    pub fn f(&self, head: &ledger::bundle::Head) -> W {
        self.net.h(tag::DS, &[head.cells[0], head.txid(&self.net), num(0), *head.cells.last().unwrap()])
    }
    pub fn v(&self, u: &W, f: &W, c: u64) -> W {
        self.net.h(V, &[*u, *f, num(c), self.fmt.id])
    }
    pub fn pi(&self, f: &W, u: &W) -> W {
        self.net.h2(PROVED, f, u)
    }
    pub fn fin(&self, account: &W, v: &W) -> W {
        self.net.h2(FIN, account, v)
    }
    pub fn ok(&self, need: u64, seats: u64, account: &W, f: &W) -> W {
        self.net.h(OK, &[num2(need, seats), *account, *f])
    }
    /// D_0, l_0, D_1, l_1, ..
    pub fn leaves(&self, p: &Payment) -> Vec<W> {
        let (h, net) = (&p.body.head, &self.net);
        let v = self.v(&p.u, &self.f(h), h.cells.len() as u64);
        (0..h.cells.len()).flat_map(|j| [p.body.vpub(net, j).digest(net), net.h2(LINK, &h.cells[j], &v)]).collect()
    }
    pub fn word(&self, book: &mut Book, p: &Payment) -> W {
        book.join(&self.net, &self.leaves(p))
    }
    /// each payment's word, then its pi
    pub fn list(&self, book: &mut Book, ps: &[Payment]) -> Vec<W> {
        ps.iter().flat_map(|p| [self.word(book, p), self.pi(&self.f(&p.body.head), &p.u)]).collect()
    }
    /// Rule (O): the words of a statement are nonzero and distinct, and all D, A and f are distinct.
    fn form(&self, ps: &[Payment], anchor: &W, riding: bool) -> bool {
        let (mut words, mut parts, mut groups) = (HashSet::from([Z]), HashSet::new(), 0);
        let mut ok = !ps.is_empty() && *anchor != Z;
        for p in ps {
            let h = &p.body.head;
            if h.cells.is_empty() {
                return false;
            }
            let (f, leaves) = (self.f(h), self.leaves(p));
            ok &= leaves.iter().copied().chain((!riding).then(|| self.pi(&f, &p.u))).all(|w| words.insert(w));
            ok &= [f].iter().chain(leaves.iter().step_by(2)).chain(&h.cells).all(|w| parts.insert(*w));
            groups += h.cells.len();
        }
        ok && groups <= 4095
    }
    /// The root of a lone payment whose key proof rides, if Ver accepts that proof. The object must come from the link.
    pub fn riding_root(&self, p: &Payment, anchor: &W, key_proof: &[u8]) -> Option<W> {
        let ok = self.form(std::slice::from_ref(p), anchor, true);
        let ok = ok && key_proof::verify::verify(&self.fmt, &self.f(&p.body.head), &p.u, key_proof).is_ok();
        ok.then(|| self.net.item(&self.word(&mut Book::default(), p), anchor))
    }
    /// The root of a list whose key proofs were merged. The object must come from mv, or in a block from seal.
    pub fn merged_root(&self, ps: &[Payment], anchor: &W) -> Option<W> {
        let book = &mut Book::default();
        let list = self.form(ps, anchor, false).then(|| self.list(book, ps))?;
        Some(self.net.item(&book.chain(&self.net, Z, &list), anchor))
    }
}
