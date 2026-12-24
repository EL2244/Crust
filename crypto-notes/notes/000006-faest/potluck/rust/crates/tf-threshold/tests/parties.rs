//! Sets of parties.

use tf_threshold::PartySet;

#[test]
fn too_many_parties_are_refused() {
    assert_eq!(PartySet::all(32).len(), 32);
    for parties in [33, 256] {
        assert!(std::panic::catch_unwind(|| PartySet::all(parties)).is_err());
    }
}
