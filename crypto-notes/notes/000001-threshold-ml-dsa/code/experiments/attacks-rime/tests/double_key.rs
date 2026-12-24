//! A double key beside an empty one, at 3 of 5 in a suite with repair.
//!
//! The list of the application has five parties, of which 1 and 3 are corrupt. Party 1 hands in two keys as one, and
//! party 3 an empty one. Joined end to end, the list puts the keys of the adversary at places 1 and 2, and the honest
//! party 2 at place 3. Party 3 then asks for a repair of number 3, and the honest party 4 confirms it with party 3.
#[allow(dead_code)]
#[path = "../../../rime/tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, stock};
use rime::{Signer, Suite};

const SEEDS: Seeds = Seeds::Fixed("double key");
const SUITE: Suite = Suite::Seeded65;

/// The play, with or without the test of lengths where the description is formed and the test of the own number before
/// an acknowledgement. double says whether the corrupt parties hand in such keys, and helped whether honest helpers answer.
fn play(lengths: bool, numbers: bool, double: bool, helped: bool) -> &'static str {
    let k: Vec<Vec<u8>> = (0..5).map(|i| rime::identity_key(&SEEDS.get("seed", i, 0)).unwrap()).collect();
    let list = match double {
        true => vec![[&k[0][..], &k[1][..]].concat(), k[2].clone(), vec![], k[3].clone(), k[4].clone()],
        false => k.clone(),
    };
    let description = match lengths {
        true => rime::describe(SUITE, false, 3, b"demo", &list),
        false => [&[1, SUITE.byte(), 3, 5, 4][..], b"demo", &list.concat()].concat(),
    };
    if description.is_empty() {
        return "no description";
    }
    // The run on these bytes, in which each seed stands at the place of its key.
    let (data, mut at) = common::keygen(&mut Meter::new(5), SUITE, false, 3, 5, SEEDS).unwrap();
    assert_eq!(at[0].description, description);
    let share = |place: u16| at[usize::from(place) - 1].signer.as_ref().unwrap();
    let (corrupt, second) = if double { ([1, 2], 3) } else { ([1, 3], 2) };
    if numbers && [(2, second), (4, 4), (5, 5)].iter().any(|&(number, place)| share(place).party() != number)
    {
        return "an honest party does not acknowledge";
    }
    let acks: Vec<_> = (1..=5).map(|j| share(j).acknowledge(&[j as u8; 32]).unwrap()).collect();
    let confirmed = rime::confirm(&description, &data, &acks).unwrap();
    // The adversary asks for the third of the places 1 to 3. An honest helper asks the party that has this number on its
    // list, which says yes only if it is corrupt.
    let device = [7; 32];
    let (gid, ek) = rime::repair_key(&device, &description, &confirmed, second).unwrap();
    let honest = if helped && [1, 3].contains(&second) { &[4][..] } else { &[] };
    let parcel = |&j: &u16| share(j).repair_parcel(&gid, second, &ek).unwrap();
    let parcels: Vec<_> = corrupt.iter().chain(honest).map(parcel).collect();
    let Ok(boxed) = Signer::take_parcels(&device, &description, &data, &gid, second, &parcels) else {
        return "seeds are missing";
    };
    let taken = &mut at[usize::from(second) - 1];
    taken.signer = Some(Signer::recover_repaired(&device, &description, &data, second, &boxed).unwrap());
    taken.seed = device;
    let made = common::sign_made(&mut Meter::new(5), &data, &mut at, &[0, 1, 2], 1, SEEDS).unwrap();
    stock::assert_verifies(&made.pk, &made.ctx, &made.message, &made.signature);
    "the corrupt parties sign alone"
}

#[test]
fn a_double_key_and_one_honest_repair_give_the_key() {
    assert_eq!(play(false, false, true, true), "the corrupt parties sign alone");
}

#[test]
fn each_of_the_two_tests_stops_it() {
    assert_eq!(play(true, false, true, true), "no description");
    assert_eq!(play(false, true, true, true), "an honest party does not acknowledge");
}

#[test]
fn it_needs_the_double_key_and_the_honest_helper() {
    assert_eq!(play(false, false, false, true), "seeds are missing");
    assert_eq!(play(false, false, true, false), "seeds are missing");
}
