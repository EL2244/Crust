//! The range of the claimed E (specification, Algorithm 7, step 2), in setting A at 2 of 3. Only the coordinator is
//! corrupt. It waits for an attempt in which the last element of E is 0, and claims q there. The signers refuse the
//! claim in round 2. With no check of the range they would read the digit 1 and sign under the challenge of a false
//! w1, while the locks read q as 0 and open. Key generation, hand-off and signing are real. The batch is dealt, and the
//! judge takes the true mask from the dealer.
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::field::Q;
use gyre_helped::finish::Session;
use gyre_helped::keygen::Committee;
use gyre_helped::sign::{digits_of, formatted};

/// The first attempt that passes the test on the claim of this value in place of 0.
fn play(claim: u32) -> String {
    let keys = Keys::generate(&Committee::setting_a(3, 2, 1, 1).unwrap(), "range");
    let (public, mut batch) = (&keys.public, keys.dealt_batch("range", 300));
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let (s, m) = ([0, 1], formatted(b"", APPROVED).unwrap());
    for g in 0..300 {
        let request = request(&mut signers, g, &s, 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let (mut session, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
        let first = round(&mut signers, &s, |p| p.round1_among(public, &s, &m, &one)).unwrap();
        let mut e = session.sum_one(&first).unwrap();
        if e[307] != 0 {
            continue;
        }
        e[307] = claim;
        let two = session.claim_one(&e).unwrap();
        let second = match round(&mut signers, &s, |p| p.round2(public, &two)) {
            Ok(second) => second,
            Err(e) => return format!("refused in round 2 ({e:?})"),
        };
        if let Ok(three) = session.round_three(public, &second) {
            let third = round(&mut signers, &s, |p| p.round3(public, &three)).unwrap();
            let (mask, lane) = (session.unlock(&third).unwrap(), &batch.lanes[g as usize][0]);
            let mask = if mask == lane.m { "opens" } else { "stays shut" };
            let w1 = if digits_of(&e) == lane.e { "true" } else { "false" };
            return format!("the mask {mask} on a {w1} w1");
        }
    }
    "no attempt passes".into()
}

#[test]
fn a_value_of_q() {
    report("q in place of 0", &play(Q), "refused in round 2 (Malformed)");
    report("1 in place of 0", &play(1), "the mask stays shut on a false w1");
    report("0 as it is", &play(0), "the mask opens on a true w1");
}
