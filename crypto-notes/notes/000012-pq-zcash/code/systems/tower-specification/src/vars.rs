//! Inputs of a statement as the circuits' variables. Words, numbers and bits are each numbered from 0 in the order of
//! the fields. Index i gives six limbs: word i, number i and bit i.
use crate::history::Row;
use crate::net::Net;
use crate::signer::{Scheme, Signature};
use crate::statement::*;
use crate::word::*;

#[derive(Default)]
pub struct Vars {
    pub ws: Vec<W>,
    pub ns: Vec<u64>,
    pub bs: Vec<bool>,
}

impl Vars {
    fn path(&mut self, p: &Path) {
        self.bs.extend(p.iter().map(|s| s.0));
        self.ws.extend(p.iter().map(|s| s.1));
    }

    fn row(&mut self, r: &Row) {
        self.ws.extend(&r.ws);
        self.ns.extend(&r.ns);
        self.bs.extend(&r.bs);
        self.path(&r.path);
    }

    /// V with its ports and picks, without the reads.
    pub fn of_v(x: &VPub, w: &VWit) -> Vars {
        let mut v = Vars::default();
        v.ws.extend([x.anchor, x.prev, x.a, x.u]);
        v.bs.extend([x.first, x.last, x.has_u]);
        for g in &x.pairs {
            v.bs.push(g.0);
            v.ws.extend([g.1, g.2]);
        }
        v.ns.extend([x.vbal, x.fee, x.e, w.e, w.e_max]);
        v.ws.extend([x.cm_chg, w.rt, w.hist, w.span, w.gamma, w.rho, w.tau, w.ground]);
        v.bs.extend([w.new, w.by_u]);
        for p in &w.pos {
            v.bs.extend([p.spend, p.by_cm, p.virt]);
            v.ns.push(p.v);
            v.ws.extend([p.ak, p.x, p.theta, p.f, p.t]);
            v.path(&p.path);
            v.row(&p.row);
        }
        v.ws.extend([w.prev.rk, w.prev.acts, w.prev.rho, w.kappa_chg]);
        v.ns.extend([w.prev.sigma, w.prev.e_max, w.w, w.feemax]);
        v.bs.push(w.prev.owed);
        w.history.ports.iter().chain(&w.history.picks).for_each(|r| v.row(r));
        v
    }

    pub fn of_s(x: &SPub, w: &SWit) -> Vars {
        let mut v = Vars::default();
        v.ws.extend([x.a, x.txid, x.prev, w.avk, w.gamma, w.rest]);
        v.ws.extend(&w.betas);
        v.ns.extend([x.j, w.lo, w.hi]);
        w.auth.iter().for_each(|r| v.row(r));
        v
    }

    pub fn of_row(r: &Row) -> Vars {
        let mut v = Vars::default();
        v.row(r);
        v
    }

    pub fn limbs(&self) -> Vec<u64> {
        let n = self.ws.len().max(self.ns.len()).max(self.bs.len());
        let mut out = Vec::with_capacity(6 * n);
        for i in 0..n {
            out.extend(self.ws.get(i).unwrap_or(&ZERO));
            out.push(*self.ns.get(i).unwrap_or(&0));
            out.push(*self.bs.get(i).unwrap_or(&false) as u64);
        }
        out
    }
}

/// A group's two statements with their witnesses, and one signature for each row of S.
#[derive(Clone)]
pub struct Witnessed {
    pub v: (VPub, VWit),
    pub s: (SPub, SWit),
    pub signatures: Vec<Signature>,
}

impl Witnessed {
    /// The pairs (key, message) at the rows of S.
    pub fn owed(&self, net: &Net) -> Vec<(W, W)> {
        let msg = net.msg(self.s.0.txid, self.s.1.lo, self.s.1.hi);
        self.s.1.auth[1..].iter().map(|r| (r.ws[0], msg)).collect()
    }

    /// Both statements are true, and the signatures verify and fit the circuit.
    pub fn holds(&self, net: &Net) -> bool {
        let scheme = Scheme::new(&net.chain_id);
        let signed = |(o, g): (&(W, W), &Signature)| scheme.verify(&o.0, &o.1, g) && scheme.fits_circuit(&o.0, &o.1, g);
        check_v(net, &self.v.0, &self.v.1).is_ok()
            && check_s(net, &self.s.0, &self.s.1).is_ok_and(|l| l.len() == self.signatures.len() && l.iter().zip(&self.signatures).all(signed))
    }
}

/// The files that the provers read, each as a name and one part for each group. A signature whose digests miss the
/// digit sum has no variables, and is written as zeros.
pub fn files<'a>(net: &'a Net, l: &'a [Witnessed]) -> Vec<(&'static str, Box<dyn Iterator<Item = Vec<u8>> + 'a>)> {
    let scheme = Scheme::new(&net.chain_id);
    let sig = move |y: &Witnessed| -> Vec<u8> {
        let one = |(o, g): (&(W, W), _)| limbs_to_bytes(&scheme.circuit_vars(&o.0, &o.1, g).unwrap_or(vec![0; crate::signer::CIRCUIT_VARS]));
        y.owed(net).iter().zip(&y.signatures).flat_map(one).collect()
    };
    let mut first = 0;
    let index = move |y: &Witnessed| {
        let n = y.v.1.history.reads.len() as u64;
        first += n;
        limbs_to_bytes(&[first - n, n])
    };
    let items = |y: &Witnessed| limbs_to_bytes([y.v.0.item(net), y.s.0.item(net), y.v.0.digest(net), y.v.0.anchor].as_flattened());
    vec![
        ("v.vars", Box::new(l.iter().map(|y| limbs_to_bytes(&Vars::of_v(&y.v.0, &y.v.1).limbs())))),
        ("s.vars", Box::new(l.iter().map(|y| limbs_to_bytes(&Vars::of_s(&y.s.0, &y.s.1).limbs())))),
        ("s.sig", Box::new(l.iter().map(sig))),
        ("reads.rows", Box::new(l.iter().map(|y| y.v.1.history.reads.iter().flat_map(|r| limbs_to_bytes(&Vars::of_row(r).limbs())).collect()))),
        ("reads.index", Box::new(l.iter().map(index))),
        ("items", Box::new(l.iter().map(items))),
    ]
}
