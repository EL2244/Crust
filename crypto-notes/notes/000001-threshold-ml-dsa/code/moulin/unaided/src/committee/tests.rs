//! Committees and stored shares read back, and refuse each fault of form.
use crate::binding::may_follow;
use crate::ext::KEM_KEY;
use crate::hash::{encode, spans};
use crate::share::{GroupKey, Share};
use crate::testing::{committee, share_of as share};
use crate::{Committee, Identity};

#[test]
fn a_committee_has_distinct_keys_a_threshold_and_an_order() {
    let keys = Vec::from_iter((0..3).map(|i| Identity::new([i; 64]).public_key().to_vec()));
    let made = |t, set, keys: &[Vec<u8>]| Committee::new(t, set, keys, [0; 32], 5).is_some();
    assert!(
        made(2, 0, &keys)
            && made(3, 2, &keys)
            && !made(1, 0, &keys)
            && !made(4, 0, &keys)
            && made(2, 3, &keys)
            && !made(2, 4, &keys)
    );
    assert!(!made(2, 0, &[keys[0].clone(), keys[0].clone()]) && !made(2, 0, &[keys[0].clone(), vec![0; 9]]));
    // Two keys whose lengths add up to the due sum, and bytes of other lengths.
    let joined = keys[..2].concat();
    assert!(!made(2, 0, &[joined[..KEM_KEY + 1].to_vec(), joined[KEM_KEY + 1..].to_vec(), keys[2].clone()]));
    let old = committee(2, 3, 1).1;
    let (bytes, longer) = (old.bytes(), [old.bytes(), &[0]].concat());
    let read = |bytes: &[u8]| Committee::read(bytes).is_some();
    assert_eq!(
        [bytes, &longer, &bytes[..bytes.len() - 1], &bytes[..1]].map(read),
        [true, false, false, false]
    );
    assert!(
        old.is_quorum(&[1, 3]) && !old.is_quorum(&[2]) && !old.is_quorum(&[3, 1]) && !old.is_quorum(&[1, 4])
    );
    let same_keys = Committee::new(2, 0, &[old.key(1).to_vec(), keys[0].clone()], [0; 32], 2).unwrap();
    assert!(may_follow(&old, &committee(2, 3, 2).1) && !may_follow(&committee(2, 3, 2).1, &old));
    assert!(!may_follow(&old, &same_keys));
}

/// No committee has more than 128 parties, also when its bytes come from elsewhere than new.
#[test]
fn a_committee_has_at_most_128_parties() {
    let keys = Vec::from_iter((0..129u8).map(|i| Identity::new([i; 64]).public_key().to_vec()));
    assert!(Committee::new(2, 0, &keys[..128], [0; 32], 1).is_some());
    assert!(Committee::new(2, 0, &keys, [0; 32], 1).is_none());
    let mut bytes = vec![2, 129, 0];
    keys.iter().for_each(|key| bytes.extend_from_slice(key));
    bytes.extend_from_slice(&[0; 40]);
    assert!(Committee::read(&bytes).is_none());
    let mut twin = vec![2, 128, 0];
    keys[..128].iter().for_each(|key| twin.extend_from_slice(key));
    twin.extend_from_slice(&[0; 40]);
    assert!(Committee::read(&twin).is_some());
    // A repeated key, or T out of range, is refused from bytes too.
    let mut repeated = twin.clone();
    repeated[3 + KEM_KEY..3 + 2 * KEM_KEY].copy_from_slice(&keys[0]);
    assert!(Committee::read(&repeated).is_none());
    for t in [0u8, 1, 129] {
        let mut out_of_range = twin.clone();
        out_of_range[0] = t;
        assert!(Committee::read(&out_of_range).is_none(), "T = {t}");
    }
}

#[test]
fn a_share_reads_back_whole_and_for_its_committee_alone() {
    let (own, other) = (committee(2, 3, 1).1, committee(2, 3, 2).1);
    let bytes = share(&own, 2).write().to_vec();
    assert_eq!(Share::read(&own, &bytes).unwrap().write().to_vec(), bytes);
    assert!(Share::read(&other, &bytes).is_none() && Share::read(&own, &bytes[1..]).is_none());
    let mut damaged = bytes.clone();
    damaged[20_000] ^= 1;
    assert!(Share::read(&own, &damaged).is_none());
    assert!(Share::read(&own, &bytes[..63]).is_none());
    // The image follows rho and t, before the CRS seed.
    let mut public = share(&own, 2).group_key().write();
    assert!(GroupKey::read(&public).is_some());
    let mut parts = Vec::from_iter(spans(&public, 7).unwrap().iter().map(|span| span.of(&public)));
    parts[3] = &parts[3][1..];
    assert!(GroupKey::read(&encode(&parts)).is_none());
    let at = public.len() - 70;
    public[at] ^= 1;
    assert!(GroupKey::read(&public).is_none());
}
