//! Ten holders make seeds and a key with no dealer, and changing sets of seven sign on fresh seeds, under the stock verifiers.
//! In the third run the first list on each message starts on an announcement, and World::sign shows the order of the calls.
//! Then nine holders on a covering move their key to five fixed signers.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use frazil::profile::{Form, Profile};
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

fn main() {
    for (form, t, n, late) in [
        (Form::Three, 7, 10, false),
        (Form::Two, 7, 10, false),
        (Form::Three, 7, 10, true),
        (Form::Three, 5, 9, false),
    ] {
        let (p, mut m) =
            (Profile::row(form, t, n, 3).expect("a row").with_late_approval(late), Meter::new(n));
        let mut world = World::with_no_dealer(&mut m, &p, Long::Aes, Seeds::Fresh).small(12);
        for (i, message) in ["one", "two", "three"].iter().enumerate() {
            let sig =
                world.sign(&mut m, world.signers(3 * i), b"demo", message.as_bytes()).expect("a signature");
            println!("{message}: {} bytes", sig.len());
        }
        let after = if late { "approvals" } else { "messages" };
        println!("{} rounds after the {after}, {:?}", m.of(Online).rounds, world.coordinator.counts);
    }
}
