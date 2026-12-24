//! A guard on a length that a cast leans on, in unaided Moulin (crate moulin-unaided) at 2 of 3.
//! The call formatted writes the length of the context in one byte, and refuses a context above 255 bytes, as FIPS 204 does.
//! In the variant it does not refuse, and a length of 256 is written as 0.
//! The callers of two honest signers approve a message under a context of 256 bytes that the requester chose.
//! Keys and batches come from the engine for tests, which bears on secrecy alone.
//! The judge verifies the signature on the context and the message as one string under the empty context, which nobody approved.
#[path = "../../../moulin/unaided/tests/common/mod.rs"]
mod common;
use attacks_general::report;
use common::{STANDARD, Slot, batch, carry, keygen, lucky};
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_unaided::engine::Plain;
use moulin_unaided::{Crs, Prepared, Signing, formatted};

#[test]
fn a_context_of_256_bytes() {
    let (context, message) = ([b'c'; 256], b"approved");
    let Some(approved) = formatted(&context, message) else {
        return report("unaided Moulin, a long context", false, false, "the callers refuse");
    };
    let (mut meter, mut crs, seeds) = (Meter::new(3), Crs::new(), Seeds::Fixed("flags"));
    let group =
        lucky(|number| keygen::<Plain>(&mut meter, &mut crs, (2, 3), STANDARD, seeds, number)).unwrap();
    let mut ready =
        lucky(|number| batch::<Plain>(&mut meter, &mut crs, &group, &[1, 2], 16, seeds, number)).unwrap();
    meter.begin(Phase::Online);
    let (coordinator, request) = ready.coordinator.request(&ready.coordinator.left(), &approved).unwrap();
    let mut slots: Vec<(&mut Prepared, Slot<Signing>)> =
        ready.signers.iter_mut().map(|p| (p, Slot::empty())).collect();
    let start = |_, (p, slot): &mut (&mut Prepared, Slot<Signing>), asked: &[u8]| {
        slot.begin(p.sign(&ready.sharing, asked, &approved))
    };
    let step = |_, (p, slot): &mut (&mut Prepared, Slot<Signing>), reply: &[u8]| slot.step(p, reply);
    let made =
        carry(&mut meter, coordinator, &ready.coordinator, &request, &ready.numbers, &mut slots, start, step);
    let other = [&context[..], message].concat();
    let forged = made.unwrap().iter().any(|sig| stock::verifies(group.key.public_key(), b"", &other, sig));
    report(
        "unaided Moulin, a long context",
        forged,
        false,
        &format!("it verifies under the empty context: {forged}"),
    );
}
