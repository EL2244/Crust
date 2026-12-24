//! Seven validators with ML-DSA-65 votes, two of them corrupt, with and without the relay.

#[path = "../tests/scene/mod.rs"]
mod scene;

use chain_relay::Settings;
use chain_scheme::RustCrypto;
use scene::{Corrupt, Form, Lies, Scene, Votes, ms, play};

fn main() {
    let lies = Lies { draw: true, ..Lies::default() };
    let scenes = [
        ("calm", Corrupt::None),
        ("one holder, and corrupt peers that ask for all", Corrupt::Acting(Votes::OneHolder, lies)),
    ];
    for (name, corrupt) in scenes {
        println!("{name}");
        for (form, label) in [(Form::Plain, "plain"), (Form::Relay(Settings::default()), "relay")] {
            let outcome = play::<RustCrypto>(&Scene { corrupt, end: ms(4000), ..Scene::new(7, form) });
            assert!(outcome.blocks() > 10 && !outcome.framed(7));
            let (view, votes, lists) = (outcome.view_ms(), outcome.bytes(0).0, outcome.bytes(1).0);
            println!(
                "  {label}: {view:.0} ms a view, {votes:.0} bytes of votes, {lists:.0} for certificates"
            );
        }
    }
}
