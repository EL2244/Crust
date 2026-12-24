//! Links, base transfers and the two runs of a pair: honest turns, and each test beside a passing twin.
#[path = "common/transfers.rs"]
mod common;
use common::{COUNT, Ends, SID, links};
use glaze_lasting::error::Abort;
use glaze_lasting::setup::links::{open, seal};
use glaze_lasting::setup::transfers::{bytes, grows};
use glaze_lasting::trees::message_bytes;
use moulin_core::field::{Fp, P};

/// Where the corrections begin in the first message of a run.
const TREES: usize = 27 * message_bytes(8);

#[test]
fn the_holder_is_the_lower_party_at_an_odd_distance() {
    assert_eq!([grows(0, 1), grows(1, 0), grows(0, 2), grows(2, 0)], [false, true, true, false]);
    assert_eq!([grows(3, 8), grows(8, 3), grows(3, 9), grows(9, 3)], [false, true, true, false]);
}

#[test]
fn transfers_fit_in_both_directions() {
    for (numbers, count) in [([1, 0], COUNT), ([2, 6], 62), ([30, 7], 8)] {
        let mut ends = Ends::new(numbers, count, 1);
        ends.play(&mut |_, _| ()).expect("an honest pair passes");
        let mut ones = 0;
        for sender in 0..2 {
            let both = ends.pair[sender].sending().expect("strings");
            let (choices, picked) = ends.pair[1 - sender].receiving().expect("choices");
            assert_eq!([both.len(), choices.len(), picked.len()], [64 * count, count, 32 * count]);
            for j in 0..count {
                let (at, other) =
                    (64 * j + 32 * choices[j] as usize, 64 * j + 32 * (1 - choices[j] as usize));
                assert_eq!(both[at..at + 32], picked[32 * j..32 * (j + 1)]);
                assert_ne!(both[other..other + 32], picked[32 * j..32 * (j + 1)]);
                ones += choices[j] as usize;
            }
            assert!(ends.pair[sender].sending().is_none() && ends.pair[1 - sender].receiving().is_none());
        }
        assert!(count < COUNT || (4 * count / 5..6 * count / 5).contains(&ones), "{ones}");
    }
}

#[test]
fn bytes_are_those_of_the_count() {
    let sent = |grower| (0..9).map(|t| bytes(t, grower, COUNT)).collect::<Vec<_>>();
    assert_eq!(sent(true), [0, TREES + 26 * 90, 0, 560, 0, 32, 0, 0, 0]);
    assert_eq!(sent(false), [1188, 0, 32, 0, TREES + 26 * 63, 0, 560, 0, 0]);
}

#[test]
fn outputs_wait_for_the_end_of_their_run() {
    for stop in 0..8 {
        let mut ends = Ends::new([1, 0], 8, 2);
        ends.until(stop, &mut |_, _| ()).expect("turns");
        let held = |i: usize, ends: &mut Ends| {
            [ends.pair[i].sending().is_some(), ends.pair[i].receiving().is_some()]
        };
        assert_eq!(held(0, &mut ends), [stop >= 7, stop >= 3], "the grower after turn {stop}");
        assert_eq!(held(1, &mut ends), [stop >= 4, stop >= 6], "the holder after turn {stop}");
    }
}

/// The turn that refuses, and why, if the message of one turn is changed.
fn refused(at: usize, change: impl Fn(&mut Vec<u8>)) -> Option<(usize, Abort)> {
    let mut ends = Ends::new([1, 0], 8, 3);
    let out = ends.play(&mut |turn, m| {
        if turn == at {
            change(m)
        }
    });
    out.err()
}

#[test]
fn a_false_difference_ends_at_the_check_of_the_trees() {
    assert_eq!(refused(0, |_| ()), None);
    assert_eq!(refused(0, |m| m[0] ^= 2), Some((2, Abort::Transfer)));
    assert_eq!(refused(0, |m| m[1186] ^= 1), Some((2, Abort::Transfer)));
    let with = |x: u64| {
        move |m: &mut Vec<u8>| {
            let word = x | (m[16] as u64 >> 4) << 44;
            m[11..17].copy_from_slice(&word.to_le_bytes()[..6]);
        }
    };
    assert_eq!(refused(0, with(P - 1)), Some((2, Abort::Transfer)));
    assert_eq!(refused(0, with(P)), Some((1, Abort::Form)));
}

#[test]
fn errors_in_the_handed_values_end_the_first_run() {
    for (end, wide, at) in [(0, true, 7), (0, false, 269), (1, true, 1079), (1, false, 0)] {
        let mut ends = Ends::changed([1, 0], 8, 4, &|i, h| {
            if i == end {
                let list = if wide { &mut h.wide } else { &mut h.other };
                list[at] = list[at] + Fp::ONE;
            }
        });
        assert_eq!(ends.play(&mut |_, _| ()), Err((2, Abort::Transfer)), "{end} {wide}");
    }
}

#[test]
fn false_trees_are_refused() {
    for (turn, tree) in [(1, 0), (1, 26), (4, 0), (4, 26)] {
        let at = tree * message_bytes(8);
        for place in [512, 512 + 64 + 63] {
            assert_eq!(refused(turn, |m| m[at + place] ^= 1), Some((turn + 1, Abort::Transfer)));
        }
        let both = |m: &mut Vec<u8>| (m[at + 64] ^= 1, m[at + 96] ^= 1).0;
        assert_eq!(refused(turn, both), Some((turn + 1, Abort::Transfer)));
    }
}

#[test]
fn false_corrections_seeds_and_answers_fail_the_check() {
    for (first, size) in [(1, 28 + 20), (4, 1 + 20)] {
        let fails = Some((first + 3, Abort::Transfer));
        for at in [0, size - 20, size - 1, 25 * size, 26 * size - 1] {
            assert_eq!(refused(first, |m| m[TREES + at] ^= 0x81), fails, "{first} {at}");
        }
        assert_eq!(refused(first + 1, |m| m[31] ^= 1), fails);
        for at in [0, 19, 20, 30, 39, 40, 540, 559] {
            assert_eq!(refused(first + 2, |m| m[at] ^= 0x80), fails, "{first} {at}");
        }
    }
}

fn times(a: u8, b: u8) -> u8 {
    (0..8).rev().fold(0, |x: u8, i| (x << 1) ^ ((x >> 7) * 0x1b) ^ (a * (b >> i & 1)))
}

/// A lie on mask row 8 s + e of one column moves sum s by the key's byte times x^e, so one guess of 256 passes.
#[test]
fn a_lie_on_a_mask_passes_for_one_guess_of_the_byte() {
    let (column, s, e, size) = (5, 17, 3, 28 + 20);
    let mut honest = Ends::new([1, 0], 8, 3);
    honest
        .until(3, &mut |turn, m| {
            if turn == 1 {
                m[TREES + (column - 1) * size + 28 + s] ^= 1 << e;
            }
        })
        .expect("turns");
    let passes = (0..=255u8).filter(|&guess| {
        let mut answer = honest.last.clone();
        answer[20 * (column + 1) + s] ^= times(guess, 1 << e);
        honest.holder_again().turn(4, &honest.draws[1], &answer).is_ok()
    });
    assert_eq!(passes.count(), 1);
}

#[test]
fn each_turn_runs_once_and_in_order() {
    for stop in 0..8 {
        for again in [stop, stop + 2] {
            for end in 0..2 {
                let mut ends = Ends::new([1, 0], 8, 5);
                ends.until(stop, &mut |_, _| ()).expect("turns");
                let size = if again == 0 { 0 } else { bytes(again - 1, end == 1, 8) };
                let next = vec![0; bytes(stop, end == 1, 8)];
                assert_eq!(ends.pair[end].turn(again, &ends.draws[end], &vec![0; size]), Err(Abort::State));
                assert_eq!(ends.pair[end].turn(stop + 1, &ends.draws[end], &next), Err(Abort::State));
                assert!(ends.pair[end].sending().is_none() && ends.pair[end].receiving().is_none());
            }
        }
    }
    let mut ends = Ends::new([1, 0], 8, 5);
    ends.play(&mut |_, _| ()).expect("turns");
    assert_eq!(ends.pair[0].turn(8, &ends.draws[0], &[]), Err(Abort::State));
}

#[test]
fn other_lengths_are_refused() {
    for turn in 0..7 {
        assert_eq!(refused(turn, |m| m.push(0)), Some((turn + 1, Abort::Form)));
        assert_eq!(refused(turn, |m| m.truncate(m.len() - 1)), Some((turn + 1, Abort::Form)));
    }
    let mut ends = Ends::new([1, 0], 8, 5);
    assert_eq!(ends.pair[0].turn(0, &ends.draws[0], &[0]), Err(Abort::Form));
    for end in 0..2 {
        let mut ends = Ends::changed([1, 0], 8, 4, &|i, h| {
            if i == end {
                h.other.push(Fp::ZERO);
            }
        });
        assert_eq!(ends.play(&mut |_, _| ()), Err((1 - end, Abort::State)));
    }
}

#[test]
fn a_column_lies_in_one_block() {
    assert_eq!(Ends::new([1, 0], 392, 5).play(&mut |_, _| ()), Ok(()));
    assert_eq!(Ends::new([1, 0], 393, 5).play(&mut |_, _| ()), Err((0, Abort::State)));
}

#[test]
fn a_failed_check_ends_the_pair() {
    let mut ends = Ends::new([1, 0], 8, 6);
    let out = ends.play(&mut |turn, m| {
        if turn == 6 {
            m[0] ^= 1;
        }
    });
    assert_eq!(out, Err((7, Abort::Transfer)));
    assert!(ends.pair[0].sending().is_none() && ends.pair[0].receiving().is_none());
}

#[test]
fn names_keep_pairs_and_runs_apart() {
    let first = |numbers, sid: [u8; 64]| {
        let mut ends = Ends::named(numbers, 8, 7, &sid, &|_, _| ());
        ends.until(1, &mut |_, _| ()).expect("turns");
        ends.last
    };
    let (a, b, c) = (first([1, 0], SID), first([1, 0], [9; 64]), first([3, 0], SID));
    for at in (0..a.len() - 32).step_by(32) {
        assert!(a[at..at + 32] != b[at..at + 32] && a[at..at + 32] != c[at..at + 32]);
    }
}

#[test]
fn a_link_hides_and_binds() {
    let (ends, digest, message) = (links(4), [3; 64], vec![0u8; 300]);
    let sealed = seal(&ends[1], &SID, &digest, 2, 11, &message);
    assert_eq!(sealed.len(), 332);
    assert_eq!(**open(&ends[2], &SID, &digest, 1, 11, &sealed).expect("the twin opens"), message[..]);
    for at in [0, 299, 300, 331] {
        let mut changed = sealed.clone();
        changed[at] ^= 1;
        assert!(open(&ends[2], &SID, &digest, 1, 11, &changed).is_none());
    }
    assert!(open(&ends[2], &SID, &digest, 1, 12, &sealed).is_none());
    assert!(open(&ends[2], &SID, &[4; 64], 1, 11, &sealed).is_none());
    assert!(open(&ends[2], &[4; 64], &digest, 1, 11, &sealed).is_none());
    assert!(open(&ends[1], &SID, &digest, 2, 11, &sealed).is_none());
    assert!(open(&ends[3], &SID, &digest, 1, 11, &sealed).is_none());
    assert!(open(&ends[2], &SID, &digest, 1, 11, &sealed[..31]).is_none());
    let pads = [
        sealed,
        seal(&ends[2], &SID, &digest, 1, 11, &message),
        seal(&ends[1], &SID, &digest, 2, 12, &message),
        seal(&ends[1], &[4; 64], &digest, 2, 11, &message),
        message,
    ];
    for i in 0..pads.len() {
        for j in 0..i {
            assert!(pads[i][..16] != pads[j][..16] && pads[i][284..300] != pads[j][284..300]);
        }
    }
}
