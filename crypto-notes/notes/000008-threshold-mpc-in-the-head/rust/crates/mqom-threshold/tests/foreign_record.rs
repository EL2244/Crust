//! A record with a correct checksum whose signers do not hold the key.

use mqom::{FAST, SecretKey};
use mqom_threshold::{MemoryStore, Order, PartySet, Rule, SOURCES, Store, default_quorum, round1, split};
use tf_core::shake::tagged_hash;

#[test]
fn a_record_for_other_signers_is_refused() {
    let (key, sid) = (&split(&SecretKey::generate(&FAST), 2, 3).unwrap()[0], [1; 32]);
    for (signers, fits) in [([0, 1, 2], true), ([0, 1, 3], false), ([0, 0, 0], false)] {
        let quorum = PartySet::new(signers);
        let body = [&quorum.to_bytes()[..], &[Rule::External as u8], &[7; 32 + 400]].concat();
        let [ours, theirs] = SOURCES.map(str::as_bytes);
        let sum = tagged_hash("tmqom record", &[ours, theirs, &sid, &body]).bytes::<16>();
        let store = MemoryStore::new(key);
        store.insert(&[(sid, [&body[..], &sum].concat().into())]).unwrap();
        assert_eq!(default_quorum(key, &store, sid).is_ok(), fits);
        assert_eq!(round1(key, &store, &Order { sid, quorum, message: b"m" }).is_ok(), fits);
        assert_eq!(store.unused().unwrap(), usize::from(!fits));
    }
}
