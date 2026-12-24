//! Four parties generate one ML-DSA-65 key with no trusted party, and sign three messages, one of them with a silent
//! party. Each signature is checked by the stock verifiers. World::generate takes keys from a dealer instead.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{CALM, World, four_triples};
use harness::seed::Seeds;
use harness::{Meter, Phase};

fn main() {
    let mut meter = Meter::new(4);
    let mut world = World::keygen(&mut meter, Seeds::Fresh);
    println!("key generation: {} rounds, the last delivery among them", meter.of(Phase::Keygen).rounds);
    for (i, message) in ["first message", "second message", "third message"].iter().enumerate() {
        if i == 2 {
            // From the fifth round on, no reply of party 1 arrives, and the coordinator's caller times it out.
            meter.tamper(
                |hop, m| if hop.from_party && hop.party == 1 && hop.step >= 4 { None } else { Some(m) },
            );
        }
        let (sig, counts) =
            world.sign(&mut meter, b"", message.as_bytes(), CALM, &four_triples()).expect("a signature");
        harness::stock::assert_verifies(&world.pk, b"", message.as_bytes(), &sig);
        println!(
            "{message:?}: {} bytes, accepted by the stock verifiers; {} sessions, {} rounds, {} failed triples, {} timers run out",
            sig.len(),
            counts.sessions,
            counts.rounds,
            counts.failed_triples,
            world.timed_out
        );
    }
    println!("signing: {} rounds in all", meter.of(Phase::Online).rounds);
}
