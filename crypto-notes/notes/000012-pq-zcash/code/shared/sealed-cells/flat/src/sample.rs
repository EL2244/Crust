//! Sample accounts and payments for tests and benchmarks.
use crate::ap::Signer;
use crate::*;
use base::Rng;
use values::*;

pub struct Account {
    pub policy: Policy,
    /// The members' seeds, by seat.
    pub seeds: Vec<Dg>,
}
impl Account {
    pub fn new<S: Signer>(su: Suite, s: &S, r: &mut Rng, t: u64, n: usize) -> Account {
        let mut keys: Vec<(Dg, Dg)> = (0..n).map(|_| r.dg()).map(|seed| (s.key_digest(&seed), seed)).collect();
        keys.sort_by_key(|k| bytes(&k.0));
        let members: Vec<(Dg, Dg)> = keys.iter().map(|k| (k.0, r.dg())).collect();
        Account { policy: Policy::new(su, s.alg(), t, &members, &r.dg()), seeds: keys.iter().map(|k| k.1).collect() }
    }
    pub fn sign<S: Signer>(&self, s: &S, seat: usize, m: &[Dg; 3], class: usize, mask: u64) -> Signed<S::Witness> {
        let sig = s.sign(&self.seeds[seat], &message(&m[class], mask), &Z);
        Signed { policy: self.policy.clone(), seat, mask, class, sig }
    }
}

/// The part of a transaction that A reads.
pub struct Payment {
    pub m: [Dg; 3],
    pub rk: Vec<Dg>,
    pub cells: Vec<Option<Opening>>,
}
impl Payment {
    pub fn new(su: Suite, r: &mut Rng, funded_by: &[[&Account; 2]]) -> Payment {
        let open = |a: &[&Account; 2]| Opening { pol: a.map(|x| x.policy.pol), mask: values::sample::mask(r) };
        let cells: Vec<Opening> = funded_by.iter().map(open).collect();
        let rk = cells.iter().map(|o| o.rk(su)).collect();
        Payment { m: [r.dg(), r.dg(), r.dg()], rk, cells: cells.into_iter().map(Some).collect() }
    }
    /// Under the option of two proofs: commits cell 0 to the split c0, and returns the opening for proof 0.
    pub fn split(&mut self, su: Suite, r: &mut Rng, c0: u64) -> Split {
        let (all, rk0, c0_mask) = (self.all(), self.rk[0], values::sample::mask(r));
        self.rk[0] = split_commitment(su, &rk0, c0, &c0_mask);
        Split { side: 0, two: (all > 1) as u64, all, c0, c0_mask, rk0 }
    }
    pub fn all(&self) -> u64 {
        all_cells(self.rk.len())
    }
    pub fn root(&self) -> Dg {
        authority_root(self.all(), &self.m, &self.rk)
    }
    pub fn assemble<S: Signer>(&self, f: &Form, s: &S, given: &[Signed<S::Witness>]) -> Result<Witness<S::Witness>, Refusal> {
        assemble(f, s, &self.m, &self.rk, &self.cells, given)
    }
}
/// A payment of c cells from one t-of-n account, with the signatures of its first t seats.
pub fn quorum<S: Signer>(f: &Form, s: &S, seed: u64, t: u64, n: usize, c: usize) -> (Payment, Vec<Signed<S::Witness>>) {
    let r = &mut Rng::new(seed);
    let a = Account::new(f.suite, s, r, t, n);
    let p = Payment::new(f.suite, r, &vec![[&a, &a]; c]);
    let given = (0..t as usize).map(|i| a.sign(s, i, &p.m, 0, p.all())).collect();
    (p, given)
}
