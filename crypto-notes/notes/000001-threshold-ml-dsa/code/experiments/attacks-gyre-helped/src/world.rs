//! Keys from the crate's own key generation, and batches for them: real ones, or dealt ones where a play needs
//! hundreds of attempts and does not touch the batch.
use crate::dealer::{self, Batch, Shape};
use crate::run;
use gyre_helped::field::{add, mul};
use gyre_helped::hand_off::{Handed, Request, Sender, collect};
use gyre_helped::key::{HelperKey, HolderKey, N1, Public};
use gyre_helped::keygen::Committee;
use gyre_helped::sign::{Signer, weight_of};
use gyre_helped::wire::Abort;
use harness::Meter;
use harness::seed::Seeds;

/// What an honest key generation leaves.
pub struct Keys {
    /// The public data.
    pub public: Public,
    /// The key of each holder.
    pub holders: Vec<HolderKey>,
    /// The key of each helper.
    pub helpers: Vec<HelperKey>,
}

/// A copy of a holder's key.
pub fn copy(public: &Public, key: &HolderKey) -> HolderKey {
    let parts = (key.s1().to_vec(), key.sigma().to_vec(), key.k().to_vec());
    let (holders, helpers) = (key.holders().to_vec(), key.helpers().to_vec());
    HolderKey::from_parts(public, key.me(), parts.0, parts.1, parts.2, holders, helpers).unwrap()
}

impl Keys {
    /// An honest run of key generation on fixed seeds.
    pub fn generate(c: &Committee, label: &'static str) -> Keys {
        let mut parties = run::keygen(&mut Meter::new(c.parties()), c, Seeds::Fixed(label)).unwrap();
        let holders = parties.iter_mut().filter_map(|p| p.holder_key()).collect();
        let helpers = parties.iter_mut().filter_map(|p| p.helper_key()).collect();
        Keys { public: parties[0].take_public().unwrap(), holders, helpers }
    }

    /// s1, from the first T shares. It serves the set-up of a play and the judge, and never the adversary.
    pub fn secret(&self) -> Vec<u32> {
        let s: Vec<u32> = (0..self.public.threshold() as u32).collect();
        let term = |c: usize, j: usize| mul(weight_of(&s, j), self.holders[j].s1()[c]);
        (0..N1).map(|c| (0..s.len()).fold(0, |sum, j| add(sum, term(c, j)))).collect()
    }

    /// A signer for each holder, with no nonce given yet.
    pub fn signers(&self) -> Vec<Signer> {
        self.holders.iter().map(|key| Signer::new(copy(&self.public, key))).collect()
    }

    /// A dealt batch: lanes by the formulas of the circuit, on random polynomials of degree D0, and 2 D0 for m.
    pub fn dealt_batch(&self, label: &str, groups: usize) -> Batch {
        let [n, t, m, h, k, _] = self.public.shape();
        let mut dealt = dealer::deal(Shape { t, n, m, h, k, same: false }, "unused");
        let p = &self.public;
        dealt.public = Public::new(p.rho(), p.t(), &p.kid(), p.shape()).unwrap().on_matrix(&p.stock().a);
        dealer::prepare(&dealt, label, groups)
    }

    /// A sender for each helper, which takes its groups out of a dealt batch.
    pub fn senders(&self, batch: &mut Batch) -> Vec<Sender> {
        let (p, shape) = (&self.public, dealer::shape_of(&self.public));
        let groups = std::mem::take(&mut batch.groups).into_iter().zip(&self.helpers);
        groups
            .map(|(g, key)| Sender::from_parts(p, key.copy(), p.kid(), batch.rid, shape, g).unwrap())
            .collect()
    }
}

/// A request for one group at the given level, with a new nonce of each signer.
pub fn request(signers: &mut [Signer], group: u32, s: &[u32], level: usize, named: &[u32]) -> Request {
    let nonces = s.iter().map(|&j| signers[j as usize].nonce(&[0; 32]).unwrap()).collect();
    Request { groups: vec![group], signers: s.to_vec(), nonces, level: level as u32, senders: named.to_vec() }
}

/// A whole hand-off from a batch: the messages of the named senders, the coordinator's step and each signer's take.
pub fn hand_off(
    public: &Public,
    batch: &Batch,
    senders: &mut [Sender],
    signers: &mut [Signer],
    request: &Request,
) -> Result<Handed, Abort> {
    let bytes = request.encode();
    let replies: Result<Vec<_>, _> =
        request.senders.iter().map(|&a| senders[a as usize].hand_off(public, &bytes)).collect();
    let handed = collect(public, &batch.rid, &dealer::shown_of(batch, &request.groups), &bytes, &replies?)?;
    for (q, &j) in request.signers.iter().enumerate() {
        signers[j as usize].take(public, &handed.takes[q])?;
    }
    Ok(handed)
}
