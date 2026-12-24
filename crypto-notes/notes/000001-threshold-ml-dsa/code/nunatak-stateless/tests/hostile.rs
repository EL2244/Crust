//! Altered messages cause no panic and no false signature: a run signs one message with one triple and one pass over
//! it, so that a change that the parties refuse ends the run (with all four triples, or more passes, the coordinator
//! would outlast it, as the tests of cheating show), and each replay changes one request or reply on its way. A
//! changed message between parties stops at its slot or MAC; tests/insider.rs changes messages behind that MAC. A
//! coordinator that neither signs nor gives up is a fault.
mod common;

use common::{CALM, FAILS, SIGNS, World, four_triples};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::link::formatted;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(meter: &mut Meter, seeds: Seeds, message: &[u8]) -> Result<(), Abort> {
    let mut world = World::generate(seeds);
    let approved = formatted(b"", message).ok_or(Abort::Malformed)?;
    let (s, triple) = (CALM, four_triples()[..1].to_vec());
    let mut c =
        common::coordinator(&world.pk, world.kd, &approved, s.plan, s.nonces, s.spare, s.attempts, triple)?
            .with_passes(1);
    let signed = world.drive(meter, &mut c, b"", message);
    assert_ne!(*c.status(), Status::Going);
    signed.map(|_| ())
}

#[test]
fn each_change_to_a_message_is_refused_or_borne() {
    // A message that signs in two sessions under the keys of the campaign's replays, so that they are short.
    let world = World::generate(Seeds::Fixed("hostile/first"));
    let message = world.message_with("hostile", &[(0, 1, SIGNS), (0, 0, FAILS)]);
    let report = campaign(|| Meter::new(4), |meter, seeds| run(meter, seeds, &message));
    report.assert_clean();
    // A session for a nonce and one for attempts: 8 and 11 rounds, with a request and a reply for each live party.
    assert_eq!(report.messages, 2 * (6 + 8 + 8) + 2 * (6 + 11 + 10));
}
