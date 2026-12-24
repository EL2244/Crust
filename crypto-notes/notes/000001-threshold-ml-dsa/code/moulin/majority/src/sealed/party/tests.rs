//! What an old party's run holds after its last message.
use harness::Meter;
use harness::seed::Seeds;

use crate::Abort;
use crate::run::World;

#[test]
fn an_old_party_erases_its_keys_and_its_copy_of_the_share_with_its_last_message() {
    for mut world in [World::new(6, Seeds::Fixed("leave")), World::unsealed(6, Seeds::Fixed("leave"))] {
        let (old, new, meter) = (world.committee(3, 0, 3), world.committee(3, 3, 3), &mut Meter::new(6));
        let on = world.keygen(meter, &old, 0).ok().unwrap();
        // A new party needs its sum of tags to confirm, so the sealed run passes only if it keeps this sum.
        assert!(world.reshare(meter, &on, 0, &[1, 2, 3], &new, 3).is_ok());
        for node in &mut world.nodes[..3] {
            let run = node.reshare.as_mut().unwrap();
            assert_eq!([run.inner.ch.pair_keys.capacity(), run.layer.due.capacity()], [0, 0]);
            assert_eq!(
                [run.inner.held.0.capacity(), run.inner.held.1.capacity()],
                [0, 0],
                "the copy of the share"
            );
            assert!(node.share.as_ref().unwrap().pair_keys.iter().any(|&x| x != 0), "the stored share stays");
            // A reply that passes the outer tests with no sum meets a closed channel.
            let mut reply = vec![0; 4];
            if world.sealed {
                reply.extend([super::super::private_hash(&[]); 6].concat());
            }
            assert_eq!(run.round(&reply).err(), Some(Abort::OutOfTurn));
        }
    }
}
