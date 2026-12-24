//! What a session hands out and when: the masks and keys of a coin are its own slots, the pads are new in each
//! session, the last echo comes before the coins, and the reference string names the public key.
#[allow(dead_code)]
mod common;
use glaze::session::{Coins, Key, group_digest};
use glaze_engine::gates::Gates;
use glaze_engine::place::Placement;
use glaze_engine::{Pool, Request};
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::error::Abort;
use moulin_mpc::program::Program;
use moulin_mpc::program::audit::play;
use moulin_mpc::session::Step;
use moulin_mpc::testing::World;

const SEEDS: Seeds = Seeds::Fixed("glaze-engine/session");

/// The coins of a session on the insecure engine. With flip, the last reply to the first signer has a changed bit.
fn run(request: &Request, keys: &[Key], fresh: u8, flip: bool) -> Result<Vec<Coins>, Abort> {
    let mut crs = Crs::new();
    request.expand(&mut crs)?;
    let (mut coordinator, task) = Pool::<Plain>::coordinator(request)?;
    let start = |k| Pool::<Plain>::party(&crs, k, request, &task, &[fresh; 64]).expect("a start");
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
    let mut made = Vec::new();
    while made.is_empty() {
        for (place, message) in messages.iter().enumerate() {
            coordinator.take(place, message)?;
        }
        let turn = coordinator.close(&crs)?;
        for place in 0..keys.len() {
            let mut reply = turn.replies.to(place);
            if flip && place == 0 && turn.done.is_some() {
                reply[0] ^= 1;
            }
            match parties[place].round(&crs, &reply)? {
                Step::Send(message) => messages[place] = message,
                Step::Done(coins) => made.push(coins),
                _ => return Err(Abort::OutOfTurn),
            }
        }
    }
    Ok(made)
}

#[test]
fn the_masks_and_keys_of_a_coin_are_its_own_slots() {
    let place = Placement::new(4, 13).expect("within the caps");
    let world = World::new(place.layout(), 1, "keep");
    let mut gates = [Gates::new(&place, 77), Gates::new(&place, 77)];
    let run = play(world, |i: usize, p: &mut Program| gates[i].stage(p).expect("squares"), |_| ());
    let (coins, slots) = (gates[0].keep(&run.world.programs[0]), &run.world.slots);
    for k in 0..4 {
        // Mask 0 hides E when it opens, so the link's masks are 1 to 4.
        assert_eq!(coins[k].mu.map(|x| x.to_u64()), [1, 2, 3, 4].map(|j| slots[place.mask(k, j).0].value()));
        assert_eq!(
            coins[k].key.map(|x| x.to_u64()),
            [0, 1, 2].map(|l| slots[place.key(k, false, l)].value())
        );
    }
}

#[test]
fn each_session_has_pads_of_its_own() {
    let (group, mut keys) = common::cut(3, 13, 4, SEEDS).expect("a key");
    let request = common::request(&group, 1);
    let e =
        |keys: &[Key], fresh| common::read(&mut run(&request, keys, fresh, false).expect("coins"))[0][0].e;
    // Another pair key moves a share by the difference of two pads, which must differ between sessions.
    let before = [e(&keys, 0), e(&keys, 1)];
    keys[0].pairs[2][0] ^= 1;
    keys[2].pairs[0][0] ^= 1;
    assert_ne!(before[0] - e(&keys, 0), before[1] - e(&keys, 1));
}

#[test]
fn the_coins_wait_for_the_last_echo() {
    let (group, keys) = common::cut(3, 13, 4, SEEDS).expect("a key");
    let request = common::request(&group, 1);
    assert_eq!(run(&request, &keys, 0, false).map(|made| made.len()), Ok(3));
    assert_eq!(run(&request, &keys, 0, true).map(|made| made.len()), Err(Abort::Echo));
}

#[test]
fn the_reference_string_names_the_public_key() {
    let (group, _) = common::cut(2, 4, 1, SEEDS).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let place = request.placement().expect("a placement");
    let holds = |g: &[u8]| {
        let mut x = Xof::labelled(b"glaze/engine-crs");
        x.absorb_string(g);
        crs.holds(Some(x.digest64()), &[1, 2], place.layout())
    };
    assert!(holds(&group_digest(&group)) && !holds(&[0; 64]));
}
