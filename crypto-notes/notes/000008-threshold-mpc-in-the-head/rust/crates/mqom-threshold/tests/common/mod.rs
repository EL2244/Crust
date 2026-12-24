//! Parties as threads of one process.

#![allow(dead_code)]

use mqom::Params;
use mqom_threshold::{KeyShare, MemoryStore, Order, PartySet, Presignature, Request, RoundPrice, Rule};
use tf_cli::Backend;
use tf_mpc::{Abb, Security, clear::Clear};
use tf_net::{Net, Result, memory};

/// A group and the MPC that it runs.
#[derive(Clone, Copy)]
pub struct Group {
    pub threshold: usize,
    pub parties: usize,
    /// `None` computes in the clear, which is quick.
    pub backend: Option<Backend>,
}

pub const REP3: Group = Group { threshold: 2, parties: 3, backend: Some(Backend::Rep3) };
pub const SHAMIR: Group = Group { threshold: 3, parties: 5, backend: Some(Backend::Shamir(None)) };

/// One party's results from presigning.
pub struct Prepared {
    pub store: MemoryStore,
    pub batch: Vec<Presignature>,
}

impl Group {
    pub fn in_the_clear(self) -> Self {
        Self { backend: None, ..self }
    }

    /// `coins` must be the same at all parties, and matter only in the clear.
    pub fn start(self, net: Net, coins: [u8; 32]) -> Result<Box<dyn Abb>> {
        match self.backend {
            Some(backend) => backend.start(net, Security::Malicious128),
            None => Ok(Box::new(Clear::new(net, coins))),
        }
    }

    pub fn run<T: Send>(self, protocol: impl Fn(&mut dyn Abb) -> Result<T> + Sync) -> Result<Vec<T>> {
        let coins = tf_core::prg::os_random();
        memory::run(self.parties, |net| protocol(&mut *self.start(net, coins)?)).into_iter().collect()
    }

    pub fn generate(self, params: &'static Params) -> Vec<KeyShare> {
        self.run(|abb| {
            let key = mqom_threshold::generate(abb, params, self.threshold)?;
            mqom_threshold::confirm(abb.net(), &key).map(|()| key)
        })
        .unwrap()
    }

    /// A request for presignatures that any quorum of the group can use.
    pub fn request(self, count: usize, round_price: RoundPrice) -> Request {
        Request { signers: PartySet::all(self.parties), rule: Rule::External, count, round_price }
    }

    pub fn presign(self, keys: &[KeyShare], request: &Request) -> Result<Vec<Prepared>> {
        self.run(|abb| presign(abb, keys, request))
    }
}

/// Presigning at one party, which must store its secrets if and only if it succeeds.
pub fn presign(abb: &mut dyn Abb, keys: &[KeyShare], request: &Request) -> Result<Prepared> {
    let key = &keys[abb.net().me()];
    let store = MemoryStore::new(key);
    let batch = mqom_threshold::presign(abb, key, &store, request);
    let stores = batch.is_ok() && request.signers.contains(key.me());
    assert_eq!(store.unused().unwrap(), if stores { request.count } else { 0 });
    Ok(Prepared { store, batch: batch? })
}

/// Both signing rounds at the party of `quorum` that `net` belongs to.
pub fn sign_at(
    net: &mut Net,
    keys: &[KeyShare],
    prepared: &[Prepared],
    index: usize,
    quorum: PartySet,
    message: &[u8],
) -> Result<Vec<u8>> {
    let me = usize::from(quorum.iter().nth(net.me()).unwrap());
    let Prepared { store, batch } = &prepared[me];
    let order = Order { sid: batch[index].sid(), quorum, message };
    mqom_threshold::sign(net, &keys[me], store, &batch[index], &order)
}

/// The signature that all members of `quorum` output.
pub fn sign(
    keys: &[KeyShare],
    prepared: &[Prepared],
    index: usize,
    quorum: PartySet,
    message: &[u8],
) -> Result<Vec<u8>> {
    let party = |mut net| sign_at(&mut net, keys, prepared, index, quorum, message);
    let signatures = memory::run(quorum.len(), party).into_iter().collect::<Result<Vec<_>>>()?;
    assert!(signatures.iter().all(|signature| *signature == signatures[0]));
    Ok(signatures[0].clone())
}
