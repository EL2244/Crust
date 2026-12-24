//! Common to the fuzz targets. Inputs are read as in the targets of note 000006.

// The private parts of tmqom, under the names that they use for each other.
#[path = "../../crates/mqom-cli/src/home.rs"]
pub mod home;
#[path = "../../crates/mqom-cli/src/store.rs"]
pub mod store;

// The MQOM team's code and a rule-breaking signer.
#[path = "../../crates/mqom/tests/support/reference.rs"]
pub mod reference;
#[path = "../../crates/mqom/tests/support/signer.rs"]
pub mod signer;
use tf_fuzz::differential;

use mqom::{PublicKey, SecretKey};
use mqom_threshold::{
    KeyShare, MemoryStore, Order, Presignature, Request, RoundPrice, Rule, SecretBytes, Store, Ticket,
};
use std::sync::OnceLock;
use tf_mpc::clear::Clear;

/// Picks one of the two sets. The short set is slower and is chosen less often.
pub fn set(input: &mut tf_fuzz::Input) -> usize {
    usize::from(input.byte() >= 224)
}

/// Our verdict, which must be that of the library in `MQOM_LIBRARIES`, if that is set.
pub fn verify(key: &PublicKey, message: &[u8], signature: &[u8]) -> bool {
    static THEIRS: [OnceLock<Option<reference::Reference>>; 2] = [const { OnceLock::new() }; 2];
    let load = |directory| reference::Reference::load(&format!("{directory}/mqom-{}.so", key.params.name()));
    let theirs = &THEIRS[usize::from(key.params == mqom::SHORT)];
    let ours = key.verify(message, signature);
    if let Some(theirs) = theirs.get_or_init(|| std::env::var("MQOM_LIBRARIES").ok().map(load)) {
        assert_eq!(ours, theirs.verify(&key.to_bytes(), message, signature), "our verdict and theirs");
    }
    ours
}

pub const MESSAGE: &[u8] = b"message";

/// A group with a key and one presignature.
pub struct Group {
    pub keys: Vec<KeyShare>,
    pub rule: Rule,
    pub presignature: Presignature,
    /// What each signer stores.
    pub records: Vec<SecretBytes>,
    /// The tickets for [`MESSAGE`], and the signature on it.
    pub tickets: Vec<Ticket>,
    pub signature: Vec<u8>,
}

impl Group {
    /// 2 of 3 under a log, 3 of 5 with overlapping quorums, or 2 of 4 with one quorum.
    pub fn get(choice: u8) -> &'static Self {
        static GROUPS: [OnceLock<Group>; 3] = [const { OnceLock::new() }; 3];
        let index = usize::from(choice % 3);
        GROUPS[index].get_or_init(|| {
            let (params, threshold, parties, rule) = [
                (&mqom::FAST, 2, 3, Rule::External),
                (&mqom::FAST, 3, 5, Rule::Overlap),
                (&mqom::SHORT, 2, 4, Rule::Allot),
            ][index];
            let secret = SecretKey::generate(params);
            let keys = mqom_threshold::split(&secret, threshold, parties).unwrap();
            let (key, signers) = (secret.public_key(), keys[0].parties());
            let request = Request { signers, rule, count: 1, round_price: RoundPrice::ZERO };
            let stores: Vec<_> = keys.iter().map(MemoryStore::new).collect();
            let presign = |net: tf_net::Net| {
                let me = net.me();
                mqom_threshold::presign(&mut Clear::new(net, [1; 32]), &keys[me], &stores[me], &request)
                    .unwrap()
            };
            let presignature = tf_net::memory::run(parties, presign).remove(0).remove(0);
            let sid = presignature.sid();
            let quorum =
                mqom_threshold::default_quorum(&keys[0], &stores[0], sid).unwrap().unwrap_or(signers);
            let consent = |i: usize| {
                mqom_threshold::round1(&keys[i], &stores[i], &Order { sid, quorum, message: MESSAGE })
                    .unwrap()
            };
            let first: Vec<_> = quorum.iter().map(usize::from).map(consent).collect();
            let tickets = presignature.tickets(key, MESSAGE, &first).unwrap();
            let respond =
                |i: usize| mqom_threshold::round2(&keys[i], &stores[i], sid, MESSAGE, &tickets[i]).unwrap();
            let second: Vec<_> = (0..parties).map(respond).collect();
            let signature = presignature.combine(key, MESSAGE, &tickets[0], &second).unwrap();
            let records = stores.iter().map(|store| store.read(sid).unwrap()).collect();
            Self { keys, rule, presignature, records, tickets, signature }
        })
    }

    /// A new store of `signer` that holds `record`, unbound.
    pub fn store(&self, signer: usize, record: &[u8]) -> MemoryStore {
        let store = MemoryStore::new(&self.keys[signer]);
        store.insert(&[(self.presignature.sid(), record.to_vec().into())]).unwrap();
        store
    }
}
