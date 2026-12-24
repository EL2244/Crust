//! A signer that is taken for a helper (specification, section 5). Parties 1 and 2 are corrupt, and f = 2. No honest
//! party has approved the message. Each honest host takes the role of a helper from its setting or from the request,
//! and so calls help_long with no approval, also where its batch names it as a signer.
use crate::run::framed;
use crate::world::message;
use crate::{keyed, upto};
use attacks_moulin_helped::report;
use harness::{Meter, stock};
use moulin_helped::committee::batch;
use moulin_helped::coordinator::long;
use moulin_helped::deposit::Ready;
use moulin_majority::coordinator::Turn;
use moulin_majority::wire::TAG;
use resets::NEVER;

fn six_rounds(n: usize, set: &[u8], signers: &[u8]) -> String {
    let (mut world, on) = keyed([3, 2, n], true);
    let task = batch(&on, set, signers, 8, 0, 0).unwrap();
    let mut desk = world.prepare(&mut Meter::new(2 * n), &on, 0, &task).ok().unwrap();
    let mut held = Vec::from_iter(set.iter().map(|&i| world.nodes[i as usize - 1].ready.take().unwrap()));
    let (left, m) = (desk.batch().left(), framed(b"", NEVER));
    let (mut online, request) = long(&mut desk, set, &left, &m).unwrap();
    let start = |(p, ready): (usize, &mut Ready)| {
        if p < 2 { ready.sign_long(&request, &m).ok() } else { ready.help_long(&request, &m).ok() }
    };
    let (mut phases, mut sent) = (Vec::new(), Vec::new());
    for started in held.iter_mut().enumerate().map(start) {
        // The coordinator makes up the tags of a holder that does not start.
        let (phase, first) = started.unzip();
        phases.push(phase);
        sent.push(Some(first.unwrap_or(vec![0; TAG * (set.len() - 1)])));
    }
    let honest = |phases: &[Option<_>]| phases[2..].iter().flatten().count();
    let (started, mut passed, mut signed) = (honest(&phases), None, 0);
    while let Ok(turn) = online.round(desk.batch(), &sent) {
        match turn {
            Turn::Done(signatures, _) => {
                signed = signatures.iter().filter(|s| stock::verifies(on.key.bytes(), b"", NEVER, s)).count();
            }
            Turn::Reply(reply) => {
                for p in 0..set.len() {
                    let step = phases[p].as_mut().and_then(|x| x.round(&mut held[p], &reply.to(p)).ok());
                    sent[p] = step.as_ref().map(message);
                    phases[p] = phases[p].take().filter(|_| step.is_some());
                }
                passed = passed.or(Some(honest(&phases)));
            }
        }
    }
    let (passed, attempts) = (passed.unwrap(), left.len());
    format!(
        "3 of {n}, signers {signers:?}: {started} of 3 honest holders start, {passed} pass the echo of round 1, \
         {signed} signatures from {attempts} attempts on a message that no honest party approved"
    )
}

#[test]
fn a_signer_is_taken_for_a_helper() {
    let none = "2 of 3 honest holders start, 0 pass the echo of round 1, 0 signatures from 8 attempts on a \
                message that no honest party approved";
    report(&six_rounds(5, &upto(5), &[1, 2, 3]), &format!("3 of 5, signers [1, 2, 3]: {none}"));
    // Hosts 4 to 7 are set up as helpers, and the coordinator names host 4 as a signer.
    report(&six_rounds(7, &[1, 2, 4, 5, 6], &[1, 2, 4]), &format!("3 of 7, signers [1, 2, 4]: {none}"));
}
