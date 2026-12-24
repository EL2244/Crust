//! Batches by the trusted party.
use super::{Fail, World};
use harness::meter::Silence;
use mldsa::Set::MlDsa65;
use mldsa::encode::SecretParts;
use yedoma::ideal::{self, Twist};
use yedoma::items::{Name, Order, Seen};
use yedoma::profile::Kind;

/// The clear nonces of attempts and the clear gates, by name.
#[derive(Default)]
pub struct Record {
    pub nonces: Vec<(Name, Vec<u32>)>,
    pub gates: Vec<(Name, Vec<u32>)>,
}

impl Record {
    pub fn nonce(&self, name: &Name) -> &[u32] {
        &self.nonces.iter().find(|x| x.0 == *name).expect("a nonce").1
    }

    pub fn gate(&self, name: &Name) -> &[u32] {
        &self.gates.iter().find(|x| x.0 == *name).expect("a gate").1
    }
}

impl World {
    /// All preparers join a request, and the trusted party runs the batch.
    pub fn run_ideal(&mut self, request: &[u8], order: &Order, twist: &Twist) -> Result<Seen, Fail> {
        let mut rids = Vec::new();
        for &i in &self.preparers {
            rids.push(self.parties[i].join_ideal(request).map_err(|e| Fail::Party(i, Silence::Aborted(e)))?);
        }
        assert!(rids.iter().all(|r| *r == rids[0]), "Join passes");
        let who: Vec<_> = self.preparers.iter().map(|&i| &self.parties[i]).collect();
        let (made, seen, clear) = ideal::batch(&who, order, &rids[0], &self.seeds.get("ideal", 0, 0), twist);
        for (&i, made) in self.preparers.iter().zip(made) {
            self.parties[i].pass_ideal(made).map_err(|e| Fail::Party(i, Silence::Aborted(e)))?;
        }
        let name = |index| Name { batch: seen.digest, index };
        self.clear
            .nonces
            .extend(clear.y.into_iter().enumerate().map(|(k, y)| (name(order.index(Kind::Low, k)), y)));
        self.clear.gates.extend(clear.gates.into_iter().enumerate().map(|(g, m)| (name(order.gate(g)), m)));
        Ok(seen)
    }

    /// The secret key of World::dealt.
    pub fn secret(&self) -> SecretParts {
        mldsa::encode::sk_decode(MlDsa65, &super::stock_key(&self.seeds.get("key", 0, 0)).1)
    }
}
