//! With helpers ahead, the steps of a block refuse a changed request or a step out of order, each beside a twin that
//! passes. The names (D7) to (D12) are those of specs/glaze-helped-ahead.md.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod rig;
use common::ahead;
use glaze_helped::Abort::{self, Malformed, Refused, Test};
use glaze_helped::ahead::Approval;
#[cfg(feature = "lab")]
use glaze_helped::ahead::lab::Cheat;
use harness::seed::Seeds;
use rig::Step::{self, *};
use rig::{CTX, MSG, Rig, shape, small};

type End = Result<bool, (Step, usize, Abort)>;

const FORMS: [bool; 2] = [false, true];
/// The call at the head of a request, and in a proof the places of path, masked entries, chi and field values.
const CALL: usize = 58;
const PATH: usize = 32;
const MASKED: usize = 160;
const CHI: usize = MASKED + 2300;
const VALUES: usize = CHI + 2;

/// The end of a run in which the request of a step to one place is changed.
fn with(coin: bool, step: Step, place: usize, change: impl Fn(&mut Vec<u8>)) -> End {
    let mut rig = Rig::at(coin, step);
    change(&mut rig.asks[place]);
    rig.signs()
}

/// The same change at all signers.
fn with_all(coin: bool, step: Step, change: impl Fn(&mut Vec<u8>)) -> End {
    let mut rig = Rig::at(coin, step);
    rig.asks.iter_mut().for_each(change);
    rig.signs()
}

/// x + P, the second string of 32 bytes for a field value.
fn second(x: &mut [u8]) {
    let mut carry = 0;
    for i in 0..32 {
        let sum = x[i] as u16 + [0xed, 0xff, 0x7f][(i > 0) as usize + (i == 31) as usize] + carry;
        (x[i], carry) = (sum as u8, sum >> 8);
    }
}

fn steps(coin: bool) -> &'static [Step] {
    if coin {
        &[Commit, Reveal, Score, Prove, Coin, Second, Open, Answer]
    } else {
        &[Commit, Reveal, Score, Prove, Open, Answer]
    }
}

/// The step that reads the call and the proofs or first parts.
fn reader(coin: bool) -> Step {
    if coin { Coin } else { Open }
}

#[test]
fn each_request_has_its_length_and_a_refusal_uses_the_block_up() {
    for coin in FORMS {
        for &step in steps(coin) {
            for long in [false, true] {
                let mut rig = Rig::at(coin, step);
                let mut m = rig.asks[1].clone();
                m.resize(if long { m.len() + 1 } else { (m.len() - 1).max(2) }, 0);
                if m != rig.asks[1] {
                    assert_eq!(rig.call(step, 1, &m), Err(Malformed), "{step:?}");
                    assert_eq!(rig.ask(1), Err(Refused));
                }
                rig.block(2);
                assert_eq!(rig.signs(), Ok(true));
            }
        }
    }
}

#[test]
fn a_request_for_no_block_changes_nothing() {
    for coin in FORMS {
        let mut rig = Rig::at(coin, Commit);
        while rig.step != Done {
            let (step, mut m) = (rig.step, rig.asks[2].clone());
            m[0] = 4;
            assert_eq!(rig.call(step, 2, &m), Err(Refused));
            (m[0], m[1]) = (0, 1);
            assert_eq!(rig.call(step, 2, &m), Err(Refused));
            assert_eq!(rig.call(step, 2, &m[..1]), Err(Malformed));
            rig.next().unwrap();
        }
        assert!(rig.signature.is_some());
    }
}

/// Each step takes one state alone. The request of the step that is due, of the one before and of the one that is
/// called in an honest run all fail, and use the block up.
#[test]
fn steps_of_a_block_come_once_and_in_order() {
    for coin in FORMS {
        let (mut honest, mut asked) = (Rig::at(coin, Commit), Vec::new());
        while honest.step != Done {
            asked.push((honest.step, honest.asks[0].clone()));
            honest.next().unwrap();
        }
        for &now in steps(coin).iter().chain(&[Done]) {
            for &other in steps(true).iter().filter(|&&s| s != now) {
                let mut rig = Rig::at(coin, now);
                let own = asked.iter().find(|a| a.0 == other).or(asked.iter().find(|a| a.0 == now));
                let m = own.map_or(vec![0, 0], |a| a.1.clone());
                assert_eq!(rig.call(other, 0, &m), Err(Refused), "{other:?} at {now:?}");
                if now != Done {
                    assert_eq!(rig.ask(0), Err(Refused));
                }
            }
        }
    }
    // The request of Coin has the form of a plain Open.
    let mut rig = Rig::at(true, Coin);
    let m = rig.asks[0].clone();
    assert_eq!(rig.call(Open, 0, &m), Err(Refused));
}

/// (D7)
#[test]
fn an_approval_names_key_sets_and_party() {
    let mut rig = Rig::at(false, Reveal);
    let (key, m) = (rig.keys[1].clone(), rig.asks[1].clone());
    let changes: [&dyn Fn(&mut Approval); 11] = [
        &|a| a.did[0] ^= 1,
        &|a| a.did[63] ^= 1,
        &|a| a.kid[0] ^= 1,
        &|a| a.kid[63] ^= 1,
        &|a| a.set[4] = 5,
        &|a| a.set.truncate(4),
        &|a| a.set = vec![1, 3, 4, 0, 2],
        &|a| a.signers[0] = 0,
        &|a| a.signers.clear(),
        &|a| a.party = 4,
        &|a| a.party = 1,
    ];
    for change in changes {
        let mut approval = ahead::approval(&key, 3, CTX, MSG);
        change(&mut approval);
        assert_eq!(rig.pools[1].approve(&m, &approval), Err(Refused));
    }
    assert_eq!(rig.signs(), Ok(true));
}

/// (C6)
#[test]
fn reveal_tests_the_context_and_the_own_digest() {
    for (len, fits) in [(255, true), (256, false)] {
        let mut rig = Rig::at(false, Reveal);
        let approval = ahead::approval(&rig.keys[0], 1, &vec![7; len], MSG);
        assert_eq!(rig.pools[0].approve(&rig.asks[0], &approval).is_ok(), fits);
        assert_eq!(rig.ask(0), Err(Refused));
    }
    for at in [66, 129] {
        assert_eq!(with(true, Reveal, 1, |m| m[at] ^= 1), Err((Reveal, 1, Refused)));
    }
    assert_eq!(with(true, Reveal, 1, |m| m[2..130].rotate_left(64)), Err((Reveal, 1, Refused)));
    assert_eq!(with(true, Reveal, 1, |m| m[2] ^= 1), Err((Score, 1, Test)));
}

/// Signers that bind other contents release nothing, also if they agree on the called attempt.
#[test]
fn another_message_or_sum_at_one_signer_signs_nothing() {
    for coin in FORMS {
        let mut rig = Rig::at(coin, Reveal);
        let other = ahead::approval(&rig.keys[2], 4, CTX, b"another");
        let last = rig.pools[2].approve(&rig.asks[2], &other).unwrap();
        rig.sent = vec![rig.ask(0).unwrap(), rig.ask(1).unwrap(), last];
        rig.relay();
        assert_eq!(rig.signs(), Err((reader(coin), 2, Refused)));
        // The cells of attempt 1 differ, and attempt 0 is called.
        assert_eq!(with(coin, Reveal, 2, |m| *m.last_mut().unwrap() ^= 1), Ok(false));
    }
}

/// (C7)
#[test]
fn each_string_opens_its_digest() {
    for at in [2, 50, 97, 145] {
        assert_eq!(with(false, Score, 1, |m| m[at] ^= 1), Err((Score, 1, Test)));
    }
    assert_eq!(with(false, Score, 1, |m| m[2..98].rotate_left(48)), Err((Score, 1, Test)));
}

/// Coins this many steps from the middle of the window.
fn off(coin: bool, steps: i32) -> Rig {
    let mut rig = Rig::on(small(), shape(coin), Seeds::Fixed("rig"));
    rig.off = steps;
    rig
}

/// (C8)
#[test]
fn prove_tests_attempt_score_and_window() {
    for coin in FORMS {
        assert_eq!(with(coin, Prove, 1, |m| m[2] = 2), Err((Prove, 1, Refused)));
        assert_eq!(with(coin, Prove, 1, |m| m[2] = 1), Err((Prove, 1, Refused)));
        assert_eq!(with(coin, Prove, 1, |m| m[6] ^= 1), Err((Prove, 1, Refused)));
        assert_eq!(with(coin, Prove, 1, |m| m[5] ^= 16), Err((Prove, 1, Refused)));
        assert_eq!(with(coin, Prove, 1, |m| m[5] ^= 32), Err((Prove, 1, Malformed)));
        // Prove reads the scores of others through the window only.
        assert_eq!(with(coin, Prove, 1, |m| m[4] ^= 1), Ok(true));
        let mut rig = off(coin, 4096);
        rig.until(Score).unwrap();
        rig.next().unwrap();
        assert_eq!(rig.step, Done);
        let scores: Vec<u8> = rig.sent.iter().flat_map(|s| s[..2].to_vec()).collect();
        assert_eq!(rig.call(Prove, 0, &[&[0; 4], &scores[..]].concat()), Err(Refused));
    }
}

/// The second attempt of a block, in the second block of the second series, has a leaf, a coin and bits of its own.
#[test]
fn any_attempt_in_the_window_may_be_called() {
    for coin in FORMS {
        let mut rig = Rig::at(coin, Commit);
        rig.block(3);
        rig.until(Score).unwrap();
        rig.next().unwrap();
        let (k, m) = rig.c.scored(rig.session.as_mut().unwrap(), &rig.sent, 1).unwrap().unwrap();
        rig.asks = vec![m; 3];
        assert_eq!((k, rig.signs()), (1, Ok(true)));
    }
}

/// The bytes of a block in the second series are pinned, since each of its names reads the series.
#[test]
fn a_later_series_repeats() {
    for (coin, want) in [(false, "717e3f9e44f000fd"), (true, "11baf2840666af08")] {
        let (mut rig, mut all) = (Rig::at(coin, Commit), Vec::new());
        rig.block(3);
        while rig.step != Done {
            rig.next().unwrap();
            all.extend(rig.sent.concat());
        }
        assert_eq!(harness::hex(&harness::vectors::digest(&all)[..8]), want);
    }
}

/// (D8): block 1 waits in some state while block 0 is called.
#[test]
fn prove_takes_the_series_whatever_follows() {
    for coin in FORMS {
        for waits in [Commit, Reveal, Score, Prove] {
            for (other, fails) in [(1, false), (1, true), (2, false)] {
                let mut rig = Rig::at(coin, Commit);
                rig.block(other);
                rig.until(waits).unwrap();
                let kept = (core::mem::take(&mut rig.asks), rig.session.take());
                rig.block(0);
                rig.until(Prove).unwrap();
                if fails {
                    rig.asks[0][2] = 2;
                }
                assert_eq!(rig.signs(), if fails { Err((Prove, 0, Refused)) } else { Ok(true) });
                (rig.b, rig.step, rig.asks, rig.session) = (other, waits, kept.0, kept.1);
                assert_eq!(rig.signs(), if other == 1 { Err((waits, 0, Refused)) } else { Ok(true) });
            }
        }
        // A request for a block that has not scored uses this block up, and leaves the series.
        let mut rig = Rig::at(coin, Score);
        (0..3).for_each(|p| assert_eq!(rig.call(Prove, p, &[0; 10]), Err(Refused)));
        rig.block(1);
        assert_eq!(rig.signs(), Ok(true));
    }
}

/// (C12) and the window of (C11)
#[test]
fn the_call_is_the_one_that_was_proved() {
    for coin in FORMS {
        let step = reader(coin);
        for at in [2, 4, 51, 54] {
            assert_eq!(with(coin, step, 1, |m| m[at] ^= 1), Err((step, 1, Refused)));
        }
        assert_eq!(with(coin, step, 1, |m| m[2] = 2), Err((step, 1, Refused)));
        assert_eq!(with(coin, step, 1, |m| m[53] ^= 16), Err((step, 1, Refused)));
        assert_eq!(with(coin, step, 1, |m| m[53] ^= 32), Err((step, 1, Malformed)));
        assert_eq!(with(coin, step, 1, |m| m[52] ^= 1), Ok(false));
        // Another attempt, with a score of another signer that keeps the sum where it was.
        let masked = Rig::at(coin, step).masked;
        let moved = |m: &mut Vec<u8>| {
            let score = u16::from_le_bytes([m[52], m[53]]).wrapping_add(masked[0]).wrapping_sub(masked[1]);
            m[52..54].copy_from_slice(&(score & 8191).to_le_bytes());
            m[2] = 1;
        };
        assert_eq!(with(coin, step, 1, moved), Err((step, 1, Refused)));
    }
}

/// (C11) and (D9)
#[test]
fn proofs_have_one_form_and_open_their_leaves() {
    for coin in FORMS {
        let (step, len) = (reader(coin), VALUES + 32 * if coin { 30 } else { 19 });
        assert_eq!(Rig::at(coin, step).asks[1].len(), CALL + 2 * len);
        for from in [CALL, CALL + len] {
            for at in [0, 31, PATH, MASKED - 1, MASKED, MASKED + 1900] {
                assert_eq!(with(coin, step, 1, |m| m[from + at] ^= 1), Err((step, 1, Test)));
            }
            let malformed = Err((step, 1, Malformed));
            assert_eq!(with(coin, step, 1, |m| m[from + CHI - 1] ^= 128), malformed);
            assert_eq!(with(coin, step, 1, |m| m[from + CHI + 1] ^= 32), malformed);
            for at in [VALUES, len - 32] {
                assert_eq!(with(coin, step, 1, |m| second(&mut m[from + at..from + at + 32])), malformed);
            }
            // The other fields are free, and a change at one signer shuts all locks.
            for at in [MASKED + 1910, CHI - 1, CHI, VALUES, len - 32] {
                assert_eq!(with(coin, step, 1, |m| m[from + at] ^= 1), Ok(false));
            }
        }
        assert_eq!(with(coin, step, 1, |m| m[CALL..].rotate_left(len)), Err((step, 1, Test)));
    }
}

/// A signer reads its own proof and parts from memory, so a change on the way to all others splits the view.
#[test]
fn own_proofs_and_parts_stand() {
    for (coin, step, at) in
        [(false, Prove, CHI), (true, Prove, VALUES), (true, Second, 0), (true, Second, 320)]
    {
        let mut rig = Rig::at(coin, step);
        rig.changed(|sent| sent[1][at] ^= 1);
        assert_eq!(rig.signs(), Ok(false));
    }
}

/// (D9): the leaf of the same attempt in the other block of the series, or in another series, does not serve.
#[test]
fn a_leaf_has_one_place() {
    for coin in FORMS {
        for other in [1, 2] {
            let mut twin = Rig::at(coin, Commit);
            twin.block(other);
            twin.until(reader(coin)).unwrap();
            let theirs = twin.sent[0].clone();
            let put = |m: &mut Vec<u8>| m[CALL..CALL + theirs.len()].copy_from_slice(&theirs);
            assert_eq!(with(coin, reader(coin), 1, put), Err((reader(coin), 1, Test)));
        }
    }
}

/// (D10), (D11)
#[test]
fn the_coin_and_the_second_parts_are_residues() {
    assert_eq!(with(true, Second, 2, |m| second(&mut m[2..])), Err((Second, 2, Malformed)));
    assert_eq!(with(true, Second, 2, |m| m[2] ^= 1), Ok(false));
    assert_eq!(with_all(true, Second, |m| m[2] ^= 1), Ok(false));
    for at in [2, 322, 354, 674] {
        assert_eq!(with(true, Open, 0, |m| second(&mut m[at..at + 32])), Err((Open, 0, Malformed)));
        assert_eq!(with(true, Open, 0, |m| m[at] ^= 1), Ok(false));
    }
    assert_eq!(with(true, Open, 0, |m| m[2..].rotate_left(352)), Ok(false));
}

/// A false coin on which the signers and the coordinator agree shuts the locks, also at a node of the first level.
#[test]
fn a_false_coin_shuts_the_locks() {
    for node in [false, true] {
        let mut rig = Rig::at(true, Coin);
        rig.changed(|sent| {
            sent.iter_mut().filter(|_| node).for_each(|m| m.fill(0));
            sent[0][0] ^= 2;
        });
        assert_eq!(rig.signs(), Ok(false));
    }
}

/// (D12)
#[test]
fn the_sums_are_free_and_bound_to_the_view() {
    for coin in FORMS {
        assert_eq!(with(coin, Answer, 1, |m| second(&mut m[2..34])), Err((Answer, 1, Malformed)));
        for at in [2, 34, 65] {
            assert_eq!(with(coin, Answer, 1, |m| m[at] ^= 1), Ok(false));
            assert_eq!(with_all(coin, Answer, |m| m[at] ^= 1), Ok(false));
            // Signers and coordinator agree on the false sum.
            let mut rig = Rig::at(coin, Open);
            rig.changed(|sent| sent[2][at - 2] ^= 1);
            assert_eq!(rig.signs(), Ok(false));
        }
    }
}

#[test]
fn close_uses_a_block_up_and_with_the_last_one_its_series() {
    for coin in FORMS {
        for &step in steps(coin) {
            let mut rig = Rig::at(coin, step);
            rig.pools[1].close(4);
            rig.pools[1].close(3);
            rig.pools[1].close(0);
            assert_eq!(rig.signs(), Err((step, 1, Refused)));
            rig.block(2);
            assert_eq!(rig.signs(), Ok(true));
        }
        let mut rig = Rig::at(coin, Commit);
        rig.pools[0].close(2);
        rig.pools[1].close(2);
        rig.pools[1].close(3);
        assert_eq!((rig.pools[0].ahead(1), rig.pools[1].ahead(1)), (Ok(()), Err(Refused)));
        assert_eq!(rig.pools[1].ahead(0), Ok(()));
    }
}

#[test]
fn a_coordinator_takes_no_block_of_another_pool() {
    let mut other = Rig::on(small(), shape(true), Seeds::Fixed("other"));
    other.until(Commit).unwrap();
    let (c, mut rig) = (&other.c, Rig::at(true, Commit));
    while rig.step != Answer {
        let step = rig.step;
        rig.next().unwrap();
        let (sent, s) = (&rig.sent, rig.session.as_mut().unwrap());
        let refused = match step {
            Commit => c.reveal(rig.c.committed(0, sent).unwrap(), CTX, MSG).err(),
            Reveal => c.revealed(s, sent).err(),
            Score => c.scored(s, sent, 0).err(),
            Prove => c.proved(s, sent).err(),
            Coin => c.coined(s, sent).err(),
            Second => c.folded(s, sent).err(),
            _ => c.opened(s, sent).err(),
        };
        assert_eq!(refused, Some(Refused), "{step:?}");
    }
    let sent: Vec<_> = (0..3).map(|p| rig.ask(p).unwrap()).collect();
    assert_eq!(c.answered(rig.session.take().unwrap(), &sent).err(), Some(Refused));
}

#[test]
fn work_ahead_changes_no_byte() {
    for coin in FORMS {
        let (mut plain, mut early) = (Rig::at(coin, Commit), Rig::at(coin, Commit));
        plain.block(2);
        early.block(2);
        for p in &mut early.pools[..3] {
            assert_eq!((p.ahead(2), p.ahead(1), p.ahead(1)), (Err(Refused), Ok(()), Err(Refused)));
        }
        while plain.step != Done {
            assert_eq!((plain.next(), early.next()), (Ok(()), Ok(())));
            assert_eq!(plain.sent, early.sent);
        }
        assert_eq!(early.pools[0].ahead(1), Err(Refused));
        assert!(early.signature.is_some() && early.pools[0].stored() > 2 * 258 * 48);
    }
}

/// (C8) to (C10), and the rotation in (D9)
#[cfg(feature = "lab")]
#[test]
fn own_tests_send_nothing() {
    for coin in FORMS {
        let cheat = |step, place: usize, cheat| {
            let mut rig = Rig::at(coin, step);
            rig.pools[place].cheat(cheat);
            rig
        };
        let none = Cheat::default();
        for own in [Cheat { slip: 3, ..none }, Cheat { long: 2, ..none }] {
            let mut rig = cheat(Commit, 2, own);
            assert_eq!(rig.signs(), Err((Prove, 2, Abort::Own)));
            rig.block(1);
            assert_eq!(rig.signs(), Err((Commit, 0, Refused)));
        }
        let mut rig = cheat(Commit, 0, Cheat { void: Some((0, 0, 1)), ..none });
        rig.until(Prove).unwrap();
        assert_eq!(rig.sent[0][..2], [0, 0]);
        let scores: Vec<u8> = rig.sent.iter().flat_map(|s| s[..2].to_vec()).collect();
        assert_eq!(rig.call(Prove, 0, &[&[0; 4], &scores[..]].concat()), Err(Refused));
        let mut rig = cheat(Prove, 0, Cheat { void: Some((0, 0, 4)), ..none });
        assert_eq!(rig.signs(), Err((reader(coin), 0, Test)));
        assert_eq!(cheat(Prove, 0, Cheat { void: Some((0, 1, 4)), ..none }).signs(), Ok(true));
    }
}
