//! Reuse of nonces: a signer accepts the name of an old nonce only once that nonce's own batch has finished at it.
//! The attack: a corrupt E1 stalls a batch after its nonce side and names that batch's nonce in a second batch,
//! whose relations are all true; the honest E2 refuses the name. The twin: once the first batch has finished, the
//! same name is accepted.
mod common;

use common::World;
use harness::seed::Seeds;
use nunatak::{Abort, OldNonce, Plan, Roles, hash};

/// Runs batch one with a single fresh nonce until E2 has taken the given number of E1's messages of the exchange, or
/// to its end if None. It gives the batch's name and the length of E2's last reply.
fn first_batch(world: &mut World, taken: Option<usize>) -> (hash::Sid, usize) {
    let roles = Roles::new(2, 0, 1).unwrap();
    let p = &mut world.parties;
    let plan = p[0].plan(roles, 1);
    let m0 = p[0].begin(plan, &[1; 32], 1).unwrap();
    let n2 = p[1].join(roles, &m0, &[2; 32], 1).unwrap();
    let rq = p[0].ask(&n2).unwrap();
    let sid = hash::sid(&rq[..rq.len() - 64]);
    let reply = p[2].deal(roles, &rq).unwrap();
    let mut m = p[0].dealt(&reply).unwrap();
    let (mut count, mut last) = (0, 0);
    loop {
        if taken == Some(count) {
            break;
        }
        if !p[0].awaits_reply() {
            p[1].exchange(&m).unwrap();
            break;
        }
        let back = p[1].exchange(&m).unwrap().unwrap();
        (count, last) = (count + 1, back.len());
        match p[0].exchange(&back).unwrap() {
            Some(next) => m = next,
            None => break,
        }
    }
    (sid, last)
}

/// E1's round 0 of a second batch that names nonce 0 of the batch sid, sent as a corrupt E1 would, past its own
/// checks; E2's answer.
fn name_it(world: &mut World, sid: hash::Sid) -> Result<Vec<u8>, Abort> {
    let roles = Roles::new(2, 0, 1).unwrap();
    let plan = Plan { roles, fresh: 0, old: vec![OldNonce { sid, number: 0 }], attempts: vec![0] };
    let m0 = [plan.encode(), vec![3; 32]].concat();
    world.parties[1].join(roles, &m0, &[4; 32], 2)
}

#[test]
fn a_nonce_of_a_stalled_batch_cannot_be_named_beside_a_twin_whose_batch_finished() {
    // After k messages of E1, E2 has made 2k - 1 openings. So it knows g, which takes 16, after the ninth, and its reply
    // holds two halves of the commitment side (24 words each, between five bytes of flags and count and a MAC). After
    // the sixteenth it has made all 31 openings, and after the twentieth most of the check. E2 then gives up.
    for taken in [9, 16, 20] {
        let mut world = World::import(Seeds::Fixed("reuse"));
        let (sid, last) = first_batch(&mut world, Some(taken));
        if taken == 9 {
            assert_eq!(last, 5 + 2 * 24 * 8 + 32, "E2 has ended the nonce side");
        }
        assert!(world.parties[1].awaits_reply(), "the batch is still in work after {taken} messages");
        world.parties[1].abandon();
        assert_eq!(name_it(&mut world, sid).err(), Some(Abort::Order), "stalled after {taken} messages");
    }

    let mut twin = World::import(Seeds::Fixed("reuse"));
    let (sid, _) = first_batch(&mut twin, None);
    assert!(name_it(&mut twin, sid).is_ok(), "a nonce of a finished batch may be named");
}
