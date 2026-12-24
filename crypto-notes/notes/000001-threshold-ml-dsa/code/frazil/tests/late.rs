//! Late approval: each rule beside a twin, refusals with the state after them, and signing on real batches.
mod common;

use common::World;
use common::play::Play;
use frazil::Abort::{Malformed, Order, Test, Used};
use frazil::coordinator::{Turn, entry};
use frazil::items::Order as Body;
use frazil::key::Share;
use frazil::party::MOST_HELD;
use frazil::profile::Form::{self, Three, Two};
use frazil::profile::Profile;
use frazil::view::{CLOSE, SHOW, SPEND, key_bytes};
use frazil::{Announcement, Approval, rule};
use harness::meter::Phase::{Offline, Online};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

const S: u32 = 0b111;

/// The form, the positions of the Mask that runs ahead, and those that the Step that waits names.
type Shape = (Form, usize, usize);
const USUAL: [Shape; 2] = [(Three, 6, 2), (Two, 0, 6)];
const OTHERS: [Shape; 6] =
    [(Three, 8, 0), (Three, 6, 0), (Three, 1, 0), (Three, 1, 1), (Two, 0, 1), (Two, 0, 8)];

fn holding(form: Form, late: bool, run: u64, rules: u64, (attempts, coins): (usize, usize)) -> World {
    let p = Profile::row(form, 3, 4, 1).unwrap().with_late_approval(late);
    let (mut w, kits) = (World::ideal(&p, Seeds::Run(run), rules), attempts * (form == Three) as usize);
    w.batch(&mut Meter::new(4), &Body { attempts, kits, coins, short: false, turn: 0 }).unwrap();
    w
}

/// Items for this many lists of eight positions.
fn world(form: Form, run: u64, rules: u64, lists: usize) -> World {
    holding(form, true, run, rules, (8 * lists, 8))
}

/// A list of eight positions on an announcement, up to the Step that waits.
fn announced(w: &mut World, signers: u32, message: &[u8], (_, masked, count): Shape) -> Play {
    let mut x = Play { announced: true, ..Play::fresh(w, signers, message, 8) };
    x.round(w).unwrap();
    if masked > 0 {
        x.go(w, masked).unwrap();
    }
    x.step(w, count, &x.reply.clone());
    x
}

/// Whether all signers answer and a response opens.
fn opens(w: &mut World, x: &mut Play) -> bool {
    (0..3).all(|rank| x.hand(w, rank).is_ok()) && x.read(w) && x.passed().is_some()
}

/// The number of runs, of six, in which a move opens a response.
fn count(shape: Shape, rules: u64, play: impl Fn(&mut World) -> bool) -> usize {
    (0..6).filter(|&run| play(&mut world(shape.0, run, rules, 2))).count()
}

/// The move opens nothing under all rules, and opens responses without this one.
fn twins(shape: Shape, rule: u64, play: impl Fn(&mut World) -> bool) {
    let bodies = if shape.0 == Three { shape.1 } else { shape.2 };
    assert_eq!(count(shape, 0, &play), 0);
    assert!(count(shape, rule, &play) >= if bodies > 1 { 4 } else { 1 });
}

#[test]
fn a_signer_that_has_not_approved_does_not_answer() {
    for shape in USUAL.into_iter().chain(OTHERS) {
        twins(shape, rule::APPROVAL, |w| {
            let mut x = announced(w, S, b"m", shape);
            opens(w, &mut x)
        });
        for approving in 0..8 {
            let mut w = world(shape.0, 0, 0, 1);
            let (mut x, approves) =
                (announced(&mut w, S, b"m", shape), |rank: usize| approving >> rank & 1 == 1);
            (0..3).filter(|&rank| approves(rank)).for_each(|rank| x.approve(&mut w, rank).unwrap());
            for rank in 0..3 {
                assert_eq!(x.hand(&mut w, rank), if approves(rank) { Ok(()) } else { Err(Order) });
            }
        }
    }
}

#[test]
fn beside_a_cheater_the_approvals_of_all_honest_signers_sign() {
    for shape in USUAL {
        let with = |honest: usize| {
            count(shape, 0, |w| {
                w.parties[0].leave_out((rule::APPROVAL, 0));
                let mut x = announced(w, S, b"m", shape);
                (1..=honest).for_each(|rank| x.approve(w, rank).unwrap());
                opens(w, &mut x)
            })
        };
        assert!(with(1) == 0 && with(2) >= 4);
    }
}

#[test]
fn an_approval_counts_for_its_list_alone() {
    for shape in USUAL {
        twins(shape, rule::APPROVED_LIST, |w| {
            let (mut first, second) = (announced(w, S, b"m", shape), announced(w, S, b"m", shape));
            (0..3).for_each(|rank| second.approve(w, rank).unwrap());
            opens(w, &mut first)
        });
    }
}

#[test]
fn an_approval_counts_for_its_message_alone() {
    for shape in USUAL {
        twins(shape, rule::APPROVED_MESSAGE, |w| {
            let (mut x, group) = (announced(w, S, b"other", shape), w.parties[0].group().clone());
            let approval = || Approval::new(&group, S, b"", b"m").unwrap();
            (0..3).for_each(|j| _ = w.parties[j].approve(approval(), &x.first));
            opens(w, &mut x)
        });
    }
}

#[test]
fn no_message_changes_and_a_step_that_waits_changes_nothing() {
    for shape in USUAL.into_iter().chain(OTHERS) {
        let (mut early, mut late) = (world(shape.0, 1, 0, 1), world(shape.0, 1, 0, 1));
        let mut x = Play::fresh(&mut early, S, b"m", 8);
        let mut y = Play { announced: true, ..Play::fresh(&mut late, S, b"m", 8) };
        x.round(&mut early).unwrap();
        y.round(&mut late).unwrap();
        assert_eq!(x.answers, y.answers);
        if shape.1 > 0 {
            x.go(&mut early, shape.1).unwrap();
            y.go(&mut late, shape.1).unwrap();
            assert_eq!(x.answers, y.answers);
        }
        x.go(&mut early, shape.2).unwrap();
        y.step(&late, shape.2, &y.reply.clone());
        let (held, mut other) = (late.parties[1].held(), y.out.clone());
        other[12] ^= 1;
        assert_eq!((y.hand(&mut late, 1), late.parties[1].sign(None, &other)), (Err(Order), Err(Order)));
        let beside = y.approval(&late);
        assert_eq!(late.parties[1].sign(beside, &y.out), Err(Order));
        assert_eq!((late.parties[1].held(), late.parties[1].waiting()), (held, vec![y.waiting()]));
        (0..3).for_each(|rank| y.approve(&mut late, rank).unwrap());
        assert!(late.parties[1].waiting().is_empty() && early.parties[1].waiting().is_empty());
        y.round(&mut late).unwrap();
        assert_eq!(x.answers, y.answers);
    }
}

#[test]
fn entries_ahead_of_a_step_that_waits_are_taken_and_may_come_again() {
    for shape in USUAL {
        let mut w = world(shape.0, 6, 0, 2);
        let (a, b) = (announced(&mut w, S, b"a", shape), announced(&mut w, S, b"b", shape));
        let (before, both) = (w.parties[0].held(), [entry(CLOSE, &a.coin, &[]), b.out.clone()].concat());
        let after = [before[0] - 8, before[1] - 8 * (shape.0 == Three) as usize, before[2], 1];
        for _ in 0..2 {
            assert_eq!(w.parties[0].sign(None, &both), Err(Order));
            assert_eq!((w.parties[0].held(), w.parties[0].waiting()), (after, vec![b.waiting()]));
        }
        b.approve(&mut w, 0).unwrap();
        assert!(w.parties[0].sign(None, &both).is_ok());
        assert_eq!(w.parties[0].held(), after);
        // A second copy after the approval costs the list.
        assert_eq!((w.parties[0].sign(None, &both), w.parties[0].held()[3]), (Err(Malformed), 0));
    }
}

#[test]
fn an_approval_needs_its_key_its_signers_and_a_list_that_waits() {
    for shape in USUAL {
        let (mut w, strange) = (world(shape.0, 2, 0, 1), world(shape.0, 3, 0, 1));
        let (x, group) = (announced(&mut w, S, b"m", shape), w.parties[0].group().clone());
        let mut named = group.clone();
        named.kid[0] ^= 1;
        let wrong = [
            Approval::new(strange.parties[0].group(), S, b"", b"m"),
            Approval::new(&named, S, b"", b"m"),
            Approval::new(&group, 0b1011, b"", b"m"),
            Approval::new(&group, S, b"c", b"m"),
        ];
        for approval in wrong {
            assert_eq!(w.parties[0].approve(approval.unwrap(), &x.first), Err(Order));
        }
        let good = || Approval::new(&group, S, b"", b"m").unwrap();
        assert_eq!(w.parties[0].approve(good(), &x.d), Err(Order));
        assert_eq!(w.parties[3].approve(good(), &x.first), Err(Order));
        assert_eq!(w.parties[0].waiting().len(), 1);
        assert_eq!((x.approve(&mut w, 0), x.approve(&mut w, 0)), (Ok(()), Err(Order)));
        w.parties[1].withdraw();
        assert_eq!(x.approve(&mut w, 1), Err(Order));
    }
}

#[test]
fn a_list_that_is_never_approved_spends_its_items() {
    for shape in USUAL {
        for end in 0..10 {
            let (mut w, three) = (world(shape.0, 4, 0, 2), shape.0 == Three);
            let (before, x) = (w.parties[0].held(), announced(&mut w, S, b"m", shape));
            // A Step holds its kind, the short name of the coin, the count and the reply.
            let with = |at: usize, bytes: &[u8]| [&x.out[..at], bytes, &x.out[at + bytes.len()..]].concat();
            let again = Play::new(&w, S, b"m", x.coin, &x.positions).out;
            let (how, why) = match end {
                0 => (entry(CLOSE, &x.waiting().coin, &[]), Ok(Vec::new())),
                1 => (entry(SHOW, &x.coin, &[&[0], &vec![0; key_bytes(&w.p)]]), Err(Test)),
                2 => (entry(SPEND, &x.positions[7].0, &[&[0]]), Ok(Vec::new())),
                3 => (x.out[..x.out.len() - 1].to_vec(), Err(Malformed)),
                4 => (x.out[..11].to_vec(), Err(Malformed)),
                5 => (with(11, &[9 - shape.1 as u8]), Err(Malformed)),
                6 if three => (with(12, &[255, 255, 255, 255, 255, 255, 1]), Err(Malformed)),
                6 => (with(11, &[0]), Err(Malformed)),
                7 => (again, Err(Order)),
                _ => (Vec::new(), Ok(Vec::new())),
            };
            assert_eq!(w.parties[0].sign(None, &how), why);
            match end {
                8 => w.parties[0].withdraw(),
                9 => assert!(w.parties[0].decline(&x.first)),
                _ => (),
            }
            assert_eq!(
                w.parties[0].held(),
                [before[0] - 8, before[1] - 8 * three as usize, before[2] - 1, 0]
            );
            assert_eq!((x.approve(&mut w, 0), w.parties[0].sign(None, &x.out)), (Err(Order), Err(Used)));
        }
    }
}

#[test]
fn a_declined_list_closes_alone() {
    for shape in USUAL {
        let mut w = world(shape.0, 7, 0, 3);
        let [mut a, mut b, mut c] = [S, 0b1011, S].map(|signers| announced(&mut w, signers, b"m", shape));
        assert_eq!(w.parties[0].waiting(), [a.waiting(), b.waiting(), c.waiting()]);
        assert_eq!(w.parties[3].waiting(), [b.waiting()]);
        a.approve(&mut w, 0).unwrap();
        let before = w.parties[0].held();
        assert!(!w.parties[0].decline(&c.d) && w.parties[0].held() == before);
        assert!(w.parties[0].decline(&c.first) && !w.parties[0].decline(&c.first));
        let after = [before[0] - 8, before[1] - 8 * (shape.0 == Three) as usize, before[2], 2];
        assert_eq!((w.parties[0].held(), w.parties[0].waiting()), (after, vec![b.waiting()]));
        b.approve(&mut w, 0).unwrap();
        assert_eq!([a.hand(&mut w, 0), b.hand(&mut w, 0), c.hand(&mut w, 0)], [Ok(()), Ok(()), Err(Used)]);
    }
}

#[test]
fn an_approval_is_taken_back_only_before_the_first_bodies() {
    for shape in USUAL {
        // Signer 0 approves and takes its approval back, and only then the others approve.
        let with = |answers: bool| {
            count(shape, 0, |w| {
                let mut x = announced(w, S, b"m", shape);
                x.approve(w, 0).unwrap();
                assert!(!answers || x.hand(w, 0).is_ok());
                assert_eq!((w.parties[0].decline(&x.first), w.parties[0].held()[3]), (!answers, 0));
                (1..3).for_each(|rank| x.approve(w, rank).unwrap());
                (answers as usize..3).all(|rank| x.hand(w, rank).is_ok()) && x.read(w) && x.passed().is_some()
            })
        };
        assert!(with(false) == 0 && with(true) >= 4);
    }
}

#[test]
fn withdraw_closes_all_lists() {
    for shape in USUAL {
        let mut w = world(shape.0, 10, 0, 4);
        let mut all = [0; 3].map(|_| announced(&mut w, S, b"m", shape));
        all[1].approve(&mut w, 0).unwrap();
        Play::fresh(&mut w, S, b"m", 8).hand(&mut w, 0).unwrap();
        assert_eq!(w.parties[0].held()[3], 4);
        w.parties[0].withdraw();
        assert_eq!(w.parties[0].held(), [0, 0, 4, 0]);
        assert!(all.iter_mut().all(|x| x.hand(&mut w, 0) == Err(Used)));
    }
}

#[test]
fn lists_that_wait_count_as_open() {
    let mut w = holding(Three, true, 8, 0, (MOST_HELD + 1, MOST_HELD + 1));
    for _ in 0..MOST_HELD {
        Play { announced: true, ..Play::fresh(&mut w, S, b"m", 1) }.hand(&mut w, 0).unwrap();
    }
    let (mut next, oldest) = (Play::fresh(&mut w, S, b"m", 1), w.parties[0].waiting()[0]);
    assert_eq!(next.hand(&mut w, 0), Err(Order));
    assert!(w.parties[0].decline(&oldest.list));
    assert_eq!(next.hand(&mut w, 0), Ok(()));
}

#[test]
fn the_next_message_of_the_coordinator_spends_a_list_that_waits() {
    for form in [Three, Two] {
        let mut w = world(form, 9, 0, 3);
        let (group, before, mut seen) = (w.parties[0].group().clone(), w.parties[0].held(), Vec::new());
        for message in [b"a", b"b"] {
            let Ok(Turn::List(lists)) = w.coordinator.begin(S, b"", message) else { panic!("a List") };
            w.parties[0].announce(Announcement::new(&group, S, b"", message).unwrap(), &lists[0]).unwrap();
            seen.extend(w.parties[0].waiting());
        }
        assert!(seen.len() == 2 && seen[0] != seen[1] && w.parties[0].held()[0] == before[0] - 9);
    }
}

#[test]
fn only_a_profile_with_the_option_takes_announcements() {
    for form in [Three, Two] {
        for late in [false, true] {
            let mut w = holding(form, late, 5, 0, (3, 1));
            let (mut x, held) = (Play::fresh(&mut w, S, b"m", 3), w.parties[0].held());
            x.announced = true;
            assert_eq!(x.hand(&mut w, 0), if late { Ok(()) } else { Err(Order) });
            assert_eq!(w.parties[0].held() == held, !late);
            let (bytes, share) = (w.p.encode(), w.parties[0].secrets().0.encode());
            assert_eq!(bytes[0], 2 + (form == Three) as u8 + 16 * late as u8);
            assert_eq!(Profile::decode(&bytes), Some(w.p));
            let mut other = share.to_vec();
            other[0] ^= 16;
            let keys = w.parties[0].secrets().1;
            assert!(Share::decode(&share).unwrap().fits(keys) && !Share::decode(&other).unwrap().fits(keys));
        }
    }
    // The byte 4 names the robust form, and bytes from 32 on the sealed form.
    let end = if cfg!(feature = "sealed") { 31 } else { 255 };
    let taken = (0..=end).filter(|&b| b != 4 && Profile::decode(&[b, 3, 4, 1, 1]).is_some());
    assert_eq!(taken.collect::<Vec<u8>>(), [2, 3, 18, 19]);
}

/// The benchmark counts the rounds on an announcement as online, and parts this tally at the approval. On small batches
/// some runs end with a list that fails after its approval.
#[test]
fn the_online_tally_parts_at_the_approval() {
    for (form, run) in [(Three, 1), (Three, 2), (Three, 3), (Two, 1), (Two, 2), (Two, 3)] {
        let p = Profile::row(form, 3, 4, 1).unwrap().with_late_approval(true);
        let [(_, early), (w, late)] = [false, true].map(|counted| {
            let w = World::ideal(&p, Seeds::Run(run), 0).small(4);
            let (mut w, mut m) = (World { counted, last: 4, ..w }, Meter::new(4));
            let signed = (0..=99u8).take_while(|i| w.sign(&mut m, S, b"c", &[*i]).is_ok()).count();
            assert!(signed > 2 && signed < 99);
            (w, m)
        });
        let (after, all) = (early.of(Online), late.of(Online));
        assert!(w.approved.rounds == after.rounds && w.approved.sent == after.sent);
        assert!(w.approved.wall < all.wall && (0..4).all(|j| w.approved.cpu[j] <= all.cpu[j]));
        assert_eq!((all.rounds - after.rounds, all.sent[0] - after.sent[0]), w.announced);
        assert_eq!((late.of(Offline).rounds, late.of(Offline).begun), (w.batches, w.batches));
    }
}

#[test]
fn real_batches_sign_in_one_round_after_the_approval() {
    for (form, (t, n, f), riding) in [
        (Three, (3, 4, 1), 3),
        (Three, (3, 3, 1), 0),
        (Two, (3, 3, 1), 0),
        (Three, (5, 7, 2), 3),
        (Two, (5, 7, 2), 0),
        (Three, (5, 6, 2), 3),
        (Two, (5, 6, 2), 0),
    ] {
        let (p, mut m) = (Profile::row(form, t, n, f).unwrap(), Meter::new(n));
        let mut w = World::made(&mut m, &p.with_late_approval(true), Long::Aes, Seeds::Run(1));
        let plain = World::made(&mut Meter::new(n), &p, Long::Aes, Seeds::Run(1));
        assert_ne!(w.parties[0].group().kid, plain.parties[0].group().kid);
        w.pace(3, riding);
        (0..10).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"c", &[i as u8]).unwrap()));
        let ahead = 1 + (form == Three) as u64;
        assert_eq!(w.announced, (10 * ahead, 10 * (64 + 19 * (ahead - 1))));
        assert_eq!(w.waited.into_inner(), 10 * t as u64);
        assert!((10..20).contains(&m.of(Online).rounds));
    }
}
