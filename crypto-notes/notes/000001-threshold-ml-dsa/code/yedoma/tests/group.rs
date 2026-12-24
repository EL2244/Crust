//! The bytes of a group.
mod common;

use common::World;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use yedoma::Abort;
use yedoma::key::Group;
use yedoma::profile::Profile;

#[test]
fn a_group_of_another_length_is_refused() {
    let w = World::dealt(&Profile::least(1), Long::Aes, Seeds::Fixed("group"));
    let mut b = w.parties[0].group().encode();
    assert_eq!(Group::decode(&b).unwrap().encode(), b);
    for len in [0, 7, 8, 167, 168, b.len() - 1] {
        assert_eq!(Group::decode(&b[..len]).err(), Some(Abort::Malformed));
    }
    b.push(0);
    assert_eq!(Group::decode(&b).err(), Some(Abort::Malformed));
}
