//! Seven parties make keys for two views. One is late, and one lies on the squares and is named. A message
//! sealed by a stock library opens after five votes.
#[path = "../tests/common/mod.rs"]
mod common;
use aws_lc_rs::kem::{Ciphertext, DecapsulationKey, EncapsulationKey, ML_KEM_1024};
use common::*;
use harness::seed::{Seeds, fresh};
use harness::{Meter, stock};
use varve::Plan;
use varve_keys::{Step, certified, from_path, key};

/// Party 3 posts false points of the squares.
struct FalseSquares;
impl Faults for FalseSquares {
    fn change(&mut self, draft: &mut Draft) -> bool {
        let hit = draft.sender == 3 && draft.step == Step::Spread as u8;
        if hit {
            draft.parts.iter_mut().filter(|part| !part.is_empty()).for_each(|part| bump(part, 0));
        }
        hit
    }
}

fn main() {
    let plan = Plan { views: 16, spare: 0, first: 8, every: 8, count: 2, timely: true };
    let world = World::new(7, plan, Seeds::Fresh);
    let setup = &world.setup;
    let (table, carries) = prepare(&world, &[7]);
    let (keys, proof, voids) = keys(&mut Meter::new(7), &world, &table, carries, &mut FalseSquares).unwrap();
    println!("The first batch was void and named {:?}. The second gave keys.", voids[0].0);

    // A sender reads the key of view 16 under the certified root, and runs a stock encapsulation.
    assert!(certified(setup, &table.root(), &keys.root(), &proof));
    let (leaf, path) = (key::leaf(&keys.keys[1]), keys.path(1));
    let key = from_path(setup, &keys.root(), &table.head.run, 16, &leaf, &path).unwrap().unwrap();
    let (capsule, shared) = EncapsulationKey::new(&ML_KEM_1024, &key.ek).unwrap().encapsulate().unwrap();
    let message = *b"a bid that opens at view sixteen";
    let sealed = key
        .seal_with(setup, b"bid/1", &message, 0, capsule.as_ref(), shared.as_ref().try_into().unwrap())
        .unwrap();
    println!("A message of 32 bytes is sealed in {} bytes.", sealed.len());

    // Five parties vote, the late one among them. Their fields travel beside the signatures.
    let voters = [1, 2, 4, 6, 7];
    for j in voters {
        let vote = world.of(j).sign(b"vote", b"notarize 16", &fresh()).unwrap();
        stock::assert_verifies(&world.listings[j as usize - 1].verifying, b"vote", b"notarize 16", &vote);
    }
    let opened = key.open(&key.released(&value(&world, &table, 16, &voters)).unwrap()).unwrap();
    assert_eq!(opened.unseal(b"bid/1", &sealed), Some(message));
    assert_eq!(opened.unseal(b"bid/2", &sealed), None);
    let stock_key = DecapsulationKey::new(&ML_KEM_1024, &opened.dk).unwrap();
    let again = stock_key.decapsulate(Ciphertext::from(capsule.as_ref())).unwrap();
    assert_eq!(again.as_ref(), shared.as_ref());
    println!("Five votes open it, and the stock library decapsulates under the released key.");
}
