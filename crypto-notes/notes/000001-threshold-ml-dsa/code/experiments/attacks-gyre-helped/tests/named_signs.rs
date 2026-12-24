//! A sign that the coordinator names (proof file, section 1). Nobody is corrupt but the coordinator. Test 1 of each
//! coefficient gives the secret bit wrap, which is 1 exactly if X = psi' + 16 c s2 lies below the public D. If the
//! coordinator may name the sign of this test, it flips each wrap. All shows stay true, so the check passes and each
//! lock opens. The high part then moves by 1 - 2 wrap, and a pass shows this, since it opens the digit u. So each pass
//! tells on which side of (D - psi') / 16 each coefficient of c s2 lies, which is news where psi' lies near D.
//! All steps are real, at 2 of 3 with three helpers and one lane.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::world::Keys;
use gyre_helped::engine::Step;
use gyre_helped::field::{centre, mul, of_signed, sub};
use gyre_helped::key::N2;
use gyre_helped::keygen::Committee;
use gyre_helped::public_test::response;
use gyre_helped::shows::apply;
use support::*;

const GROUPS: usize = 16;

/// The coordinator names signs beside the true lanes, flipped or true, or it sends flipped values as the lanes.
fn play(batches: u64, flip: bool, beside: bool) -> String {
    let keys = Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "named signs");
    let (public, mut signers) = (&keys.public, keys.signers());
    let a = &public.stock().a;
    // The judge's s2.
    let s2: Vec<u32> = public.t().iter().zip(apply(a, &keys.secret())).map(|(&t, v)| sub(t, v)).collect();
    let [mut passes, mut read, mut right, mut decided, mut decided_right] = [0; 5];
    for number in 0..batches {
        // With one lane, round 5 opens D and round 7 opens test 1. A factor of 5 flips the sign of a value.
        let mut d = Vec::new();
        let lie = |step: Step, round: usize, to: &mut Vec<Vec<u8>>| match (step, round) {
            (Step::Run, 5) => d = lanes_of(&to[0]),
            (Step::Run, 7) => {
                let tests = lanes_of(&to[0]);
                let named: Vec<u32> = tests.iter().map(|&g| mul(g, if flip { 5 } else { 1 })).collect();
                to.fill(if beside { message(&[&tests, &named]) } else { message(&[&named]) });
            }
            _ => {}
        };
        let mut passed = match batch(&keys, number, GROUPS, lie) {
            Ok(passed) => passed,
            Err(refusal) => return refusal,
        };
        let (named, groups) = ((&passed.rid, &passed.shown[..]), Vec::from_iter(0..GROUPS as u32));
        let handed = hand_off(public, &mut passed.senders, &mut signers, named, &groups).unwrap();
        for g in 0..GROUPS {
            let Ok(mut seen) = two_rounds(public, &handed, &mut signers, (g, 0)) else { continue };
            let three = seen.session.claim_two(public, &seen.psi, &seen.psi2).unwrap().0;
            let Ok(last) = round(&mut signers, &[0, 1], |p| p.round3(public, &three)) else { continue };
            let z = response(&seen.psi, &seen.session.unlock(&last).unwrap());
            let az = apply(a, &Vec::from_iter(z.iter().map(|&v| of_signed(v.into()))));
            let (ct, cs2) = (public.ct(&seen.c_hat), times(&seen.c_hat, &s2));
            passes += 1;
            for j in 0..N2 {
                // psi' = 16 (A z - c t + m' + gamma2) + u, with m' on [-9, 8].
                let (psi2, d) = (i64::from(seen.psi2[j]), i64::from(d[N2 * g + j]));
                let u = centre(of_signed(psi2 - 16 * (i64::from(sub(az[j], ct[j])) + 261888))).rem_euclid(16);
                let moved = (i64::from(seen.w1[j]) - u + psi2).rem_euclid(16);
                if moved != 0 {
                    let (below, truth) = (moved == 15, psi2 + 16 * centre(cs2[j]) < d);
                    read += 1;
                    right += (below == truth) as usize;
                    decided += (truth != (psi2 < d)) as usize;
                    decided_right += (truth != (psi2 < d) && below == truth) as usize;
                }
            }
        }
    }
    format!(
        "{passes} passes show a side at {read} of {} places, {right} of them right; at {decided} places c s2 \
         carries the value across D, and {decided_right} of these are read right",
        passes * N2
    )
}

#[test]
fn flipped_signs_are_refused() {
    report("16 attempts, flipped values as the lanes", &play(1, true, false), "refused at Final (Check)");
    report("16 attempts, flipped signs named", &play(1, true, true), "refused at Run (Malformed)");
}

#[test]
#[ignore = "a longer play, which tools/variants.py runs"]
fn named_signs_at_length() {
    report("32 attempts, true signs named", &play(2, false, true), "refused at Run (Malformed)");
    report("384 attempts, flipped signs named", &play(24, true, true), "refused at Run (Malformed)");
}
