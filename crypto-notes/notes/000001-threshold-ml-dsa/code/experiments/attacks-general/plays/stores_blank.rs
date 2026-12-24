//! A KEM key of zeros in a committee of majority Moulin, at 5 of 7 with the sealed layer on. The coordinator and
//! parties 1 and 2 are corrupt. The coordinator lets a machine of its own speak for place 7. On the seed below, the
//! build of this machine claims the key that place 7 lists and decapsulates under the secret vector 0. No honest party
//! holds this seed.
#[path = "stores/moulin.rs"]
mod moulin;
#[path = "../../../moulin/majority/support/run.rs"]
mod run;
mod stores;

use attacks_general::report;
use harness::Meter;
use harness::seed::Seeds;
use moulin_majority::committee::Committee;
use moulin_majority::ext::{CLAIMED, kem_key};

const MARKED: [u8; 64] = [0xee; 64];

/// Key generation with the adversary's machine at place 7. If that run fails, the owner of a true key takes part.
fn generation(play: &str, blank: bool) {
    let mut world = run::World::new(7, Seeds::Fixed("stores/majority/blank"));
    let mut keys = Vec::from_iter(world.nodes.iter().map(|node| kem_key(node.kem[..].try_into().unwrap())));
    if blank {
        keys[6].fill(0);
    }
    let (committee, mut machine) = (Committee::new(5, &keys, &[0; 96]).unwrap(), run::Node::default());
    (*CLAIMED.lock().unwrap(), machine.kem, machine.hedge) = (keys[6].clone(), MARKED.to_vec(), vec![9; 64]);
    let owner = std::mem::replace(&mut world.nodes[6], machine);
    let (on, held) = match world.keygen(&mut Meter::new(7), &committee, 0) {
        Ok(on) => (on, vec![0, 1, 6]),
        Err(_) if blank => return report(play, false, false, "no key is made"),
        Err(_) => {
            world.nodes[6] = owner;
            (world.keygen(&mut Meter::new(7), &committee, 0).ok().unwrap(), vec![0, 1])
        }
    };
    let point = |&i: &usize| (i as u8 + 1, world.nodes[i].share.as_ref().unwrap().mod_q.to_vec());
    let s1 = moulin::through(&Vec::from_iter(held.iter().map(point)), 0);
    let gained = stores::forges(on.key.bytes(), &Vec::from_iter(s1.iter().map(|x| x.value())));
    report(play, gained, false, &format!("the adversary holds {} shares", held.len()));
}

#[test]
fn a_blank_kem_key() {
    generation("majority Moulin, a KEM key of zeros at place 7", true);
    generation("majority Moulin, the owner's KEM key at place 7", false);
}
