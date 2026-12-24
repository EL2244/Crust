//! The slack of the score reaches exactly SLACK units on each side, the core's own slack: an honest witness at either
//! end passes, and one unit beyond is refused, each beside a twin that passes.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::field::Fp;
use glaze_proof::proof::{Cheat, prove_cheating};
use glaze_proof::relation::{DIGITS, Layout, SLACK, SLACK_TOP, half};
use glaze_proof::{Fail, Params, Unfit, prove, verify};

type Tamper = fn(&Layout, &mut Vec<Vec<Fp>>);

/// Writes the places of the slack as the top digit and the ten balanced digits of rest, whatever their ranges.
fn set_slack(l: &Layout, w: &mut [Vec<Fp>], top: i64, rest: i64) {
    let from = l.plan().slack;
    let mut y = rest;
    for k in 0..l.slack_digits - 1 {
        let r = y.rem_euclid(9);
        let digit = if r > 4 { r - 9 } else { r };
        let (row, col) = l.at(DIGITS, from + k);
        w[row][col] = Fp::from_i64(digit);
        y = (y - digit) / 9;
    }
    assert_eq!(y, 0, "rest holds in ten digits");
    let (row, col) = l.at(DIGITS, from + l.slack_digits - 1);
    w[row][col] = Fp::from_i64(top);
}

/// The sent value that puts the honest slack at the given number of units.
fn sent_at(world: &World, slack: i64) -> Fp {
    world.sent + Fp::from_i64(slack - world.noise)
}

fn prove_from(
    world: &World,
    sent: Fp,
    sent_for_witness: Fp,
    witness: Tamper,
) -> Result<(), glaze_proof::Refusal> {
    let p = world.p;
    let mut st = world.statement();
    st.sent = sent;
    let cheat =
        Cheat { witness: Some(witness), sent_for_witness: Some(sent_for_witness), ..Default::default() };
    let proof =
        prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat).unwrap();
    verify(&p, &st, &proof)
}

#[test]
fn the_weight_of_the_top_digit() {
    assert_eq!(SLACK, 2_141_450_960);
    assert_eq!(SLACK_TOP, 99_514_690);
    assert_eq!(half(10) + 4 * SLACK_TOP, SLACK);
}

#[test]
fn an_honest_slack_passes_up_to_either_end_and_not_beyond() {
    let p = Params::level192();
    let world = World::new(p, 21);
    // Each end, and the places where the top digit of the honest witness changes.
    let h = half(10);
    for x in [SLACK, SLACK - 1, h, h + 1, h + 3 * SLACK_TOP + 1, 0] {
        for slack in [x, -x] {
            let mut st = world.statement();
            st.sent = sent_at(&world, slack);
            let proof = prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed)
                .unwrap_or_else(|e| panic!("an honest proof at {slack}: {e:?}"));
            assert_eq!(verify(&p, &st, &proof), Ok(()), "{slack}");
        }
    }
    for slack in [SLACK + 1, -SLACK - 1] {
        let mut st = world.statement();
        st.sent = sent_at(&world, slack);
        let r = prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed);
        assert_eq!(r, Err(Fail::Unfit(Unfit::Slack)), "{slack}");
    }
}

#[test]
fn one_unit_beyond_either_end_is_refused() {
    let p = Params::level192();
    let world = World::new(p, 22);
    let keep: Tamper = |_, _| {};
    // The top digit at 4 and ten digits of H_10: the honest places at +SLACK, and at -SLACK with signs reversed.
    let high: Tamper = |l, w| set_slack(l, w, 4, half(10));
    let low: Tamper = |l, w| set_slack(l, w, -4, -half(10));
    // The top digit at 5, and the ten digits in range, so that the places hold SLACK + 1 (or its negative).
    let past_high: Tamper = |l, w| set_slack(l, w, 5, half(10) + 1 - SLACK_TOP);
    let past_low: Tamper = |l, w| set_slack(l, w, -5, -(half(10) + 1 - SLACK_TOP));
    for (end, same, past) in [(SLACK, high, past_high), (-SLACK, low, past_low)] {
        let beyond = end + end.signum();
        let (at_end, at_beyond) = (sent_at(&world, end), sent_at(&world, beyond));
        // The twins: the witness at the end passes, before and after its places are written again.
        assert_eq!(prove_from(&world, at_end, at_end, keep), Ok(()), "{end}");
        assert_eq!(prove_from(&world, at_end, at_end, same), Ok(()), "{end}");
        // The witness at the end, for the statement one unit beyond: the score's relation is off by one.
        assert!(prove_from(&world, at_beyond, at_end, keep).is_err(), "{beyond} with the places of {end}");
        // The places hold one unit beyond, with only the top digit out of its range.
        assert!(prove_from(&world, at_beyond, at_end, past).is_err(), "{beyond} with a top digit of 5");
    }
}
