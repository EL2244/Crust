//! A deployment that shares nothing with `tfaest`: its own channels, and a shared log against reuse.

use faest::hash::Digest;
use faest::{EM_128F, Scheme, Variant};
use std::collections::HashMap;
use std::sync::Mutex;
use tf_mpc::clear::Clear;
use tf_net::{Error, Link, Net, Result, memory};
use tf_threshold::potluck::{self, Order, Presignature};
use tf_threshold::{MemoryStore, PartyId, PartySet, Request, SecretBytes, Sid, Store, keygen};

/// A channel that carries messages and nothing else.
struct Unmetered(Box<dyn Link>);

impl Link for Unmetered {
    fn send(&mut self, _depth: u32, message: &[u8]) -> Result<()> {
        self.0.send(0, message)
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.0.recv(message)
    }
}

/// A store that keeps its bindings in a log that all signers share.
struct Logged<'a> {
    secrets: &'a MemoryStore,
    log: &'a Mutex<HashMap<Sid, Digest>>,
}

impl Store for Logged<'_> {
    fn owner(&self) -> Result<[u8; 32]> {
        self.secrets.owner()
    }

    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()> {
        self.secrets.insert(secrets)
    }

    fn read(&self, sid: Sid) -> Result<SecretBytes> {
        self.secrets.read(sid)
    }

    fn bind(&self, sid: Sid, digest: Digest) -> Result<()> {
        self.read(sid)?;
        let assigned = *self.log.lock().unwrap().entry(sid).or_insert(digest);
        (assigned == digest).then_some(()).ok_or(Error::Refused("the log names another message"))
    }
}

#[test]
fn a_rule_chosen_after_presigning_lets_any_quorum_use_any_presignature() {
    let scheme = Scheme { params: EM_128F, variant: Variant::Prime };
    let everyone = PartySet::all(4);
    let party = |links: Vec<Option<Box<dyn Link>>>| {
        let unmetered = |link| Box::new(Unmetered(link)) as Box<dyn Link>;
        let net =
            Net::new(links.into_iter().map(|link| link.map(unmetered)).collect(), b"alice, bob, carol, dave");
        // `Clear` keeps nothing secret. A real deployment uses a backend such as `tf_rep3::Rep3`.
        let abb = &mut Clear::new(net, [1; 32]);
        let key = keygen::generate(abb, scheme, 2).unwrap();
        let secrets = MemoryStore::new(&key);
        let pool = potluck::presign(abb, &key, &secrets, &Request::new(everyone, everyone, 2)).unwrap();
        (key, secrets, pool)
    };
    let parties: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = memory::mesh(4).into_iter().map(|links| scope.spawn(|| party(links))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });

    let (log, public_key, pool) = (&Mutex::default(), parties[0].0.public_key(), &parties[0].2);
    let sign = |presignature: &Presignature, members: [PartyId; 2], message: &[u8]| -> Result<Vec<u8>> {
        let order = Order { sid: presignature.sid(), quorum: PartySet::new(members), message };
        let signers =
            members.map(usize::from).map(|i| (i, &parties[i].0, Logged { secrets: &parties[i].1, log }));
        let first = signers.iter().map(|(_, key, store)| potluck::round1(key, store, &order));
        let tickets = presignature.tickets(public_key, message, &first.collect::<Result<Vec<_>>>()?)?;
        let second = signers
            .iter()
            .map(|(i, key, store)| potluck::round2(key, store, order.sid, message, &tickets[*i]));
        presignature.combine(public_key, message, &tickets[0], &second.collect::<Result<Vec<_>>>()?)
    };

    let signature = sign(&pool[0], [0, 1], b"first").unwrap();
    assert!(public_key.verify(b"first", &signature));
    assert!(matches!(sign(&pool[0], [2, 3], b"second"), Err(Error::Refused(_))));
    assert_eq!(sign(&pool[0], [2, 3], b"first").unwrap(), signature);
    assert!(public_key.verify(b"second", &sign(&pool[1], [1, 3], b"second").unwrap()));
}
