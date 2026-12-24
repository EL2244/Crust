//! A record with the right checksum but terms that do not fit the key.

use faest::{EM_128F, Scheme, SecretKey, Variant};
use tf_core::shake::tagged_hash;
use tf_threshold::potluck::{self, Order};
use tf_threshold::{Access, MemoryStore, PartySet, SOURCE_CHECKSUM, Store, keygen};

#[test]
fn a_record_for_other_signers_or_another_threshold_is_refused() {
    let secret = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
    let (key, sid) = (&keygen::split(&secret, Access { threshold: 2, helpers: 1 }, 4).unwrap()[0], [1; 32]);
    // Party 3 is a helper, and there is no party 4.
    let cases = [([0, 1, 2], 2, true), ([0, 1, 3], 2, false), ([0, 1, 4], 2, false), ([0, 1, 2], 3, false)];
    for (signers, threshold, fits) in cases {
        let quorum = PartySet::new(signers);
        let body = [&quorum.to_bytes()[..], &[threshold, 0, 0], &[7; 32 + 56]].concat();
        let sum =
            tagged_hash("threshold-faest record", &[SOURCE_CHECKSUM.as_bytes(), &sid, &body]).bytes::<16>();
        let store = MemoryStore::new(key);
        store.insert(&[(sid, [&body[..], &sum].concat().into())]).unwrap();
        assert_eq!(potluck::round1(key, &store, &Order { sid, quorum, message: b"m" }).is_ok(), fits);
        assert_eq!(store.ready().is_empty(), fits);
    }
}
