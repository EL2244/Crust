//! Groups with a key and one presignature.

use faest::{EM_128F, FAEST_128F, Scheme, SecretKey, Variant};
use std::sync::OnceLock;
use tf_mpc::clear::Clear;
use tf_threshold::potluck::{self, Order, Presignature, Ticket};
use tf_threshold::{Access, KeyShare, MemoryStore, NodeCode, Request, SecretBytes, Store, keygen};

pub const MESSAGE: &[u8] = b"message";

pub struct Group {
    pub keys: Vec<KeyShare>,
    pub presignature: Presignature,
    /// What each signer stores.
    pub records: Vec<SecretBytes>,
    /// The tickets for [`MESSAGE`], and the signature on it.
    pub tickets: Vec<Ticket>,
    pub signature: Vec<u8>,
}

impl Group {
    /// 2 of 3, 3 of 5, or 2 of 2 with a helper.
    pub fn get(choice: u8) -> &'static Self {
        static GROUPS: [OnceLock<Group>; 3] = [const { OnceLock::new() }; 3];
        let index = usize::from(choice % 3);
        GROUPS[index].get_or_init(|| {
            let (params, threshold, helpers, parties, node_code) = [
                (&EM_128F, 2, 0, 3, NodeCode::Table),
                (&FAEST_128F, 3, 0, 5, NodeCode::Sketch),
                (&EM_128F, 2, 1, 3, NodeCode::Sketch),
            ][index];
            let secret = SecretKey::generate(Scheme { params: *params, variant: Variant::Prime });
            let keys = keygen::split(&secret, Access { threshold, helpers }, parties).unwrap();
            let (key, quorum) = (secret.public_key(), keys[0].holders());
            let request = Request { node_code, ..Request::new(keys[0].parties(), quorum, 1) };
            let stores: Vec<_> = keys.iter().map(MemoryStore::new).collect();
            let presign = |net: tf_net::Net| {
                let me = net.me();
                potluck::presign(&mut Clear::new(net, [1; 32]), &keys[me], &stores[me], &request).unwrap()
            };
            let presignature = tf_net::memory::run(parties, presign).remove(0).remove(0);
            let (sid, signers) = (presignature.sid(), || keys.iter().zip(&stores).take(quorum.len()));
            let order = Order { sid, quorum, message: MESSAGE };
            let first: Vec<_> =
                signers().map(|(key, store)| potluck::round1(key, store, &order).unwrap()).collect();
            let tickets = presignature.tickets(key, MESSAGE, &first).unwrap();
            let respond = |((key, store), ticket): ((_, &MemoryStore), _)| {
                potluck::round2(key, store, sid, MESSAGE, ticket).unwrap()
            };
            let second: Vec<_> = signers().zip(&tickets).map(respond).collect();
            let signature = presignature.combine(key, MESSAGE, &tickets[0], &second).unwrap();
            let records = signers().map(|(_, store)| store.read(sid).unwrap()).collect();
            Self { keys, presignature, records, tickets, signature }
        })
    }

    /// A new store of `signer` that holds `record`, unbound.
    pub fn store(&self, signer: usize, record: &[u8]) -> MemoryStore {
        let store = MemoryStore::new(&self.keys[signer]);
        store.insert(&[(self.presignature.sid(), record.to_vec().into())]).unwrap();
        store
    }
}
