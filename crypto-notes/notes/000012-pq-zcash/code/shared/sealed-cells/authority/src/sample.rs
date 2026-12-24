//! Sample accounts and signed masks for tests and benchmarks.
use crate::chain::*;
use crate::Params;
use base::Rng;
use values::signature::*;
use values::value::Witness;
use values::*;

pub struct Account {
    pub policy: Policy,
    pub keys: Vec<Key>,
}

impl Account {
    pub fn new(p: &Params, r: &mut Rng, t: u64, n: usize) -> Account {
        let mut keys: Vec<Key> = (0..n).map(|_| p.scheme.key(p.suite, &r.dg(), b"path", &Z)).collect();
        keys.sort_by_key(|k| bytes(&k.kd));
        let members: Vec<_> = keys.iter().map(|k| (k.kd, k.uw)).collect();
        Account { policy: Policy::new(p.suite, p.alg, t, &members, &r.dg()), keys }
    }
    pub fn pol(&self) -> Dg {
        self.policy.pol
    }
    pub fn sign(&self, p: &Params, i: usize, msg: &Dg) -> Signature {
        p.scheme.run(p.suite, &self.keys[i], msg, &Session::default(), Default::default())
    }
    pub fn quorum(&self, p: &Params, who: &[usize], msg: &Dg) -> Quorum {
        Quorum { policy: self.policy.clone(), signed: who.iter().map(|i| (*i, self.sign(p, *i, msg))).collect() }
    }
}

pub fn subject(r: &mut Rng, cells: &[Witness]) -> Subject {
    Subject { m: [r.dg(), r.dg(), r.dg()], rk: cells.iter().map(|w| w.fact.rk).collect(), ..Default::default() }
}

/// The listed cells, signed under the class by the listed members of each account.
pub fn masked(p: &Params, s: &Subject, all: &[Witness], cells: &[usize], class: usize, by: &[(&Account, &[usize])]) -> Masked {
    let open = |i: &usize| CellOpening { cell: *i, pol: [all[*i].input[0].pol, all[*i].input[1].pol],
        mask: all[*i].rk_mask, pad: [0; 15] };
    let mut m = Masked { class, quorums: vec![], cells: cells.iter().map(open).collect() };
    let msg = m.message(s);
    m.quorums = by.iter().map(|(a, who)| a.quorum(p, who, &msg)).collect();
    m
}
