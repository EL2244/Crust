//! Unchanged Simplex engines over the relay, on the simulated links of the relay's own tests, with no cheater.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/scene/mod.rs"]
mod scene;

use chain_attacks::played;
use chain_relay::Settings;
use scene::{Form, Scene, Toy, ms, play};

/// More than f validators are cut off from 3 s to 9 s, so all time out and repeat their best lists each second.
/// Gives the blocks that are finalized in the 20 s after the cut, on three seeds.
fn after_a_cut(n: usize, uplink: fn(usize) -> u64) -> String {
    let blocks = |seed| {
        let cut = Some(((n - 1) / 3 + 1, ms(3000), ms(9000)));
        let form = Form::Relay(Settings::default());
        let scene = Scene {
            uplink,
            one_queue: true,
            cut,
            warm: ms(9000),
            end: ms(29_000),
            seed,
            ..Scene::new(n, form)
        };
        play::<Toy>(&scene).blocks().to_string()
    };
    [1, 2, 3].map(blocks).join(", ")
}

#[test]
fn repeats_after_a_cut() {
    let name = |how| format!("blocks in 20 s after a cut, 25 validators, uplinks of {how}");
    played(&name("4 Mbit/s"), &after_a_cut(25, |_| 4_000_000), "41, 41, 40");
    played(&name("10 Mbit/s"), &after_a_cut(25, |_| 10_000_000), "78, 79, 79");
}
