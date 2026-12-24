//! The device, and a host that holds a lasting key (Section 3, *The device*). Both are functions of a seed and the request.
use crate::statement::*;
use crate::Setting;
use key_proof::signer::{self, Input};
use ledger::bundle::Plan;
use ledger::keys::{self, Account, Label, Seat, ALG};
use ledger::{bytes, num, W, Z};

/// What a host sends: all groups with their openings, the format, and two words.
#[derive(Clone)]
pub struct Request {
    pub plan: Plan,
    pub format: W,
    pub alpha: W,
    pub omega: W,
}

pub struct Device {
    master: W,
    /// a digest of the signing code
    pub code: W,
}

impl Setting {
    /// the blinder that the device takes for a request
    pub fn blinder(&self, alpha: &W, plan: &Plan) -> W {
        self.net.h(BLINDER, &[*alpha, plan.head.cells[0], num(0), num(1)])
    }
}

pub fn name(label: Label) -> signer::Account {
    match label {
        Label::Single(i) => signer::Account { shared: false, alg: ALG, label: num(i) },
        Label::Shared(l) => signer::Account { shared: true, alg: ALG, label: l },
    }
}

impl Device {
    pub fn new(master: W) -> Device {
        Device { master, code: num(1) }
    }
    /// the baseline's device on the same seed, which derives the account and both keys of the seat
    pub fn keys(&self) -> keys::Device {
        keys::Device::new(bytes(&[self.master]).try_into().unwrap())
    }
    pub fn seat(&self, s: &Setting, label: Label) -> Seat {
        self.keys().seat(&s.net, label)
    }
    /// The reply to a request that the user has approved. noise is fresh and nonzero. The error names the check that fails.
    pub fn approve(&self, s: &Setting, label: Label, acct: &Account, rq: &Request, noise: W) -> Result<KeyProof, &'static str> {
        let (sigma, id) = (signer::child(&s.fmt.chain, &self.master), name(label));
        let need = |ok: bool, name| if ok { Ok(()) } else { Err(name) };
        need(rq.format == s.fmt.id, "format")?;
        need(noise != Z, "noise")?;
        need(!rq.plan.by_u, "one-plan account")?;
        need(acct.policy.seats.iter().any(|x| x.1 == signer::public(&s.fmt.chain, &sigma, &id)), "seat")?;
        rq.plan.device_checks(&s.net, acct)?;
        let x = Input { alpha: s.blinder(&rq.alpha, &rq.plan), omega: rq.omega, f: s.f(&rq.plan.head), code: self.code, noise };
        let (u, bytes) = signer::sign(&s.fmt, &sigma, &id, &x).ok_or("search")?;
        Ok(KeyProof { f: x.f, u, bytes })
    }
}
