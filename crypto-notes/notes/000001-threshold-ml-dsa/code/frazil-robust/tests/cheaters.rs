//! Lies and silence, mostly after the message. Where blamed is called, only the listed holders are put out.
mod common;

use common::play::kernel;
use common::{Lie, World, both, in_bodies, last, once, other_key};
use frazil_robust::Abort;
use frazil_robust::certificate::judge;
use frazil_robust::coordinator::Counts;
use frazil_robust::letter::{
    self, ACCOUNT, ANSWER, DISPUTE, LANES, LIST, NEXT, PAIR, PLACES, SEAL, SKETCH, STEP,
};
use frazil_robust::{rule, story};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::Set;
use seed_engine::firm::account;
use seed_engine::firm::certificate::sign_value;
use seed_engine::firm::claims::SIGNATURE_BYTES;
use seed_engine::firm::rule::TRUE_ROWS;
use seed_engine::keys::Long;
use seed_engine::wire;

/// Tests who is named and who is late. Each event puts one holder out, so their count shows that nobody else was hit.
#[track_caller]
fn blamed(w: &World, named: Set, late: Set) {
    let (c, out) = (&w.coordinator, named | late);
    let end = (c.named(), w.p.all() & !c.active(), c.counts().events);
    assert_eq!(end, (named, out, out.count_ones() as u64), "{:?}", c.counts());
}

/// The refused releases that gave a signature after all, among so many signatures.
fn finished(c: &Counts, signed: u64) -> u64 {
    signed + c.refused - c.passed
}

/// Signs until the events have come, and once more. It gives the counts and the finished releases.
#[track_caller]
fn play(f: usize, ideal: bool, lie: Lie, named: Set, late: Set) -> (Counts, u64) {
    let mut w = World::dealt(f, Seeds::Run(3), ideal).small(12);
    let (mut m, mut signed) = (Meter::new(w.p.n), 0);
    (w.lie, w.last) = (Some(lie), 30);
    while signed < 40 && w.coordinator.active() & (named | late) != 0 {
        w.sign(&mut m, b"", &[signed]).unwrap();
        signed += 1;
    }
    w.sign(&mut m, b"", b"after").unwrap();
    blamed(&w, named, late);
    (w.coordinator.counts(), finished(&w.coordinator.counts(), signed as u64 + 1))
}

#[test]
fn a_false_point_of_the_response_is_named_and_the_release_is_finished() {
    for f in [1, 2] {
        let (c, finished) = play(f, true, in_bodies(1, 32 + 32 * (2 * f as isize + 1) + 5), 0b10, 0);
        assert!(c.disputes == 0 && c.trials == 0 && finished == 1, "{c:?}");
    }
}

#[test]
fn a_second_cheater_lies_in_the_points_of_places() {
    let lie = both(in_bodies(1, 32 + 160 + 5), once(3, PLACES, 1, 100));
    assert_eq!(play(2, true, lie, 0b1010, 0).1, 1);
}

/// Holder 3 has seen the weights of the first (Z1), and changes twelve points of (Z2) so that its sums under them stay.
/// The second (Z1) has other weights.
#[test]
fn a_second_cheater_hides_false_points_under_the_first_weights_and_is_named() {
    let mut change = None;
    let hidden: Lie = Box::new(move |j, p, body, x| {
        let parts = letter::open(body).unwrap();
        if let (3, None, Some((_, b))) = (j, &change, parts.iter().find(|y| y.0 == LANES)) {
            let d = p.sent_under(b, b[10] as usize).unwrap();
            change = Some(kernel(&story::bundle_weights(p.group(), &d, b[10] as usize, &b[43..])));
        }
        if let (3, PLACES, Some(e), Some(x)) = (j, last(body).0, &change, x) {
            let (mut places, lanes) = (wire::take_residues(x, 1280).unwrap(), p.group().profile.lanes());
            (0..12).for_each(|t| places[lanes * t] = ring::add(places[lanes * t], e[t]));
            x.clear();
            wire::put_values(x, &places, 23);
        }
    });
    assert_eq!(play(2, true, both(in_bodies(1, 32 + 160 + 5), hidden), 0b1010, 0).1, 1);
}

/// Holder 1 lies in its response, 3 in its places and second sums, and 0 in its values on the accounts of others.
#[test]
fn three_cheaters_do_not_stop_a_release() {
    let mut w = World::dealt(3, Seeds::Run(4), true).small(12);
    let later = both(once(3, LANES, 2, 3), once(0, ANSWER, 1, 5));
    w.lie = Some(both(both(in_bodies(1, 32 + 224 + 5), once(3, PLACES, 1, 100)), later));
    let signed =
        (0..).take_while(|_| w.sign(&mut Meter::new(10), b"", b"m").is_some() && w.coordinator.named() == 0);
    let (signed, c) = (signed.count() as u64 + 1, w.coordinator.counts());
    assert!(c.trials == 1 && c.passed == signed, "{c:?}");
    blamed(&w, 0b11, 0b1000);
}

#[test]
fn a_false_point_of_an_opened_key_names_its_sender() {
    play(2, true, both(other_key(2), once(3, PAIR, 1, 5)), 0b1100, 0);
}

#[test]
fn items_with_too_few_preparers_left_are_spent() {
    let mut w = World::dealt(1, Seeds::Run(3), true).small(12);
    w.choose(|c| c.preparers = 0b111);
    w.lie = Some(Box::new(|j, _, body, x| {
        x.as_mut().filter(|_| j == 2 && last(body).0 == LIST).map(Vec::pop);
    }));
    w.last = 1;
    assert!(w.sign(&mut Meter::new(4), b"", b"m").is_none() && w.coordinator.free() == [0; 3]);
    w.rest(&mut Meter::new(4));
    assert_eq!(w.parties[0].held(), [0; 5]);
}

#[test]
fn malformed_answers_are_named() {
    for kind in [LIST, NEXT] {
        let cut: Lie = Box::new(move |j, _, body, x| {
            x.as_mut().filter(|_| j == 2 && last(body).0 == kind).map(Vec::pop);
        });
        play(1, true, cut, 0b100, 0);
    }
}

fn asks(body: &[u8], kind: u8) -> bool {
    letter::open(body).unwrap().iter().any(|x| x.0 == kind)
}

/// Signs up to the first release that Verify refuses.
fn refused(lie: Lie) -> World {
    let mut w = World::dealt(2, Seeds::Run(3), true).small(12);
    w.lie = Some(lie);
    while w.coordinator.counts().refused == 0 {
        w.sign(&mut Meter::new(7), b"", b"m").unwrap();
    }
    w
}

/// Holder 1 sends a false response, or also false sums, and holder 3 five bytes to the List beside (Z1).
#[test]
fn a_malformed_answer_to_a_list_that_stops_is_named() {
    for sums in [99, 1] {
        let five: Lie = Box::new(|j, _, body, x| {
            if let (true, Some(b)) = (j == 3 && asks(body, LANES) && last(body).0 == LIST, x) {
                *b = letter::join(&[letter::split(b, 2).unwrap()[0].to_vec(), vec![0; 5]]);
            }
        });
        let w = refused(both(both(in_bodies(1, 32 + 160 + 5), once(1, LANES, sums, 3)), five));
        let (c, trials) = (&w.coordinator, (sums == 1) as u64);
        assert!(c.named() >> 3 == 1 && c.active() == 0b111_0101 && c.counts().trials == trials);
    }
}

/// Holder 1 sets a fill bit of its points in each body. It answers (Z1) with true sums, with false ones or not at all.
#[test]
fn malformed_points_at_a_pass_name_a_sender_that_answers() {
    for how in 0..3 {
        let w = refused(Box::new(move |j, p, body, x| {
            let each = 32 + frazil::view::body_bytes(&p.group().profile);
            if let Some(b) = x.as_mut().filter(|b| j == 1 && last(body).0 == NEXT && b.len() > 1000) {
                let len = b.len();
                (0..len / each).for_each(|i| b[len - 1 - each * i] ^= 128);
            }
            assert!(!asks(body, LANES) || !asks(body, LIST));
            if let Some(b) = x.as_mut().filter(|_| j == 1 && asks(body, LANES)) {
                b[3] ^= how;
            }
            x.take_if(|_| j == 1 && how == 2 && asks(body, LANES));
        }));
        let (c, named) = (&w.coordinator, if how == 2 { 0 } else { 0b10 });
        assert_eq!((c.named(), c.active(), c.counts().trials), (named, 0b111_1101, 0));
    }
}

/// Holder 1 sends a false term and cuts its account, with a false sketch or not. Another answer is missing.
#[test]
fn a_cut_account_is_named_also_if_sketches_differ_or_are_missing() {
    for (f, sketch, quiet) in [(1, 1, (1, SKETCH)), (1, 1, (1, PAIR)), (2, 0, (3, DISPUTE))] {
        for cut in [false, true] {
            let mut w = World::dealt(f, Seeds::Run(4), false).small(12);
            let then: Lie = Box::new(move |j, p, b, x| {
                p.leave_out((rule::OWN_SKETCH * (j == 1) as u64, TRUE_ROWS * (j == 1) as u64));
                if let Some(x) = x.as_mut().filter(|_| j == 1 && last(b).0 == DISPUTE) {
                    x[3] ^= sketch;
                    x.truncate(x.len() - cut as usize);
                }
                x.take_if(|_| (j, last(b).0) == quiet);
            });
            (w.lie, w.last) = (Some(both(once(1, LIST, 1, 40), then)), 30);
            w.sign(&mut Meter::new(w.p.n), b"", b"m").unwrap();
            assert_eq!(w.coordinator.named(), 2 * (cut || quiet.1 == PAIR) as Set, "{f} {quiet:?}");
        }
    }
}

/// Holder 3 reads a false key, and holder 5 fills its answer to the step that closes the batch.
#[test]
fn a_filled_answer_to_the_closing_step_is_named() {
    for len in [0, 9] {
        let mut w = World::dealt(2, Seeds::Run(8), false).small(3);
        w.parties[3].inside().0.crew.spoil(3, 6);
        w.short = true;
        w.lie = Some(Box::new(move |j, _, b, x| {
            if let (true, Some(x)) = (j == 5 && asks(b, STEP) && last(b).0 != STEP, x) {
                *x = letter::join(&[vec![7; len], letter::split(x, 2).unwrap()[1].to_vec()]);
            }
        }));
        w.batch(&mut Meter::new(7));
        assert_eq!(w.coordinator.named(), if len == 0 { 0b1000 } else { 0b10_0000 });
    }
}

#[test]
fn a_new_coordinator_takes_names_from_certificates() {
    let certified = |j: usize| {
        let mut w = World::dealt(1, Seeds::Run(5), true).small(12);
        w.lie = Some(other_key(j));
        w.choose(|c| c.certify = true);
        w.sign(&mut Meter::new(4), b"", b"m").unwrap();
        w.coordinator.certificates().remove(0).1
    };
    let ([one, two], mut m) = ([1, 2].map(certified), Meter::new(4));
    let mut w = World::dealt(1, Seeds::Run(5), true).small(12);
    let turn = w.coordinator.prepare(3, true).unwrap();
    assert_eq!(w.coordinator.name(&two), Err(Abort::Order));
    w.drive(&mut m, turn, (b"", b""));
    assert!(w.coordinator.name(&two[..two.len() - 1]).is_err() && w.coordinator.active() == 0b1111);
    assert_eq!([w.coordinator.name(&two), w.coordinator.name(&two)], [Ok(0b100); 2]);
    assert_eq!((w.coordinator.named(), w.coordinator.active()), (0b100, 0b1011));
    w.silent = 0b100;
    w.sign(&mut m, b"", b"m").unwrap();
    assert_eq!(w.coordinator.counts().events, 1);
    assert_eq!((w.coordinator.name(&one), w.coordinator.named()), (Err(Abort::Test), 0b100));
    assert!(w.coordinator.stopped());
}

#[test]
fn false_sums_on_a_response_end_in_accounts() {
    let c = play(2, true, both(in_bodies(0, 32 + 160 + 5), once(0, LANES, 1, 3)), 0, 0b1).0;
    assert!(c.trials == 1);
}

/// Holder 4 lies in its response and its sums and gives no account, and holder 0 cuts its account.
#[test]
fn a_silent_prover_shifts_no_blame_to_lower_ones() {
    let accounts: Lie = Box::new(|j, _, body, answer| {
        if last(body).0 == ACCOUNT {
            answer.take_if(|_| j == 4);
            answer.iter_mut().filter(|_| j == 0).for_each(|x| _ = x.pop());
        }
    });
    play(2, true, both(both(in_bodies(4, 32 + 160 + 5), once(4, LANES, 1, 3)), accounts), 1, 0b1_0000);
}

/// The coordinator loses the public rows of one prover, after false sums and in a dispute. Nobody is named or late on
/// these accounts, and the twin with all rows puts the liar out.
#[test]
fn accounts_with_rows_missing_hit_nobody() {
    // The false bodies end when the sums are asked for, so the liar does not lie again after the trial.
    let sums = || -> Lie {
        let (mut bodies, mut asked) = (in_bodies(0, 32 + 160 + 5), false);
        let until: Lie = Box::new(move |j, party, body, answer| {
            asked |= letter::open(body).unwrap().iter().any(|x| x.0 == LANES);
            if !asked {
                bodies(j, party, body, answer);
            }
        });
        both(until, once(0, LANES, 1, 3))
    };
    let lies: [(&dyn Fn() -> Lie, bool); 2] = [(&sums, true), (&|| once(0, NEXT, 2, 33), false)];
    for (lie, ideal) in lies {
        for lost in [None, Some(4), Some(1), Some(0)] {
            let mut w = World::dealt(2, Seeds::Run(4), ideal).small(12);
            (w.lie, w.last, w.coordinator.lost) = (Some(lie()), 30, lost);
            let mut signed = 0;
            while w.coordinator.counts().trials == 0 {
                w.sign(&mut Meter::new(7), b"", &[signed]).unwrap();
                signed += 1;
            }
            assert!(w.coordinator.lost.is_none() && w.coordinator.counts().trials == 1);
            blamed(&w, 0, lost.is_none() as Set);
        }
    }
}

#[test]
fn false_terms_and_tags_end_in_disputes() {
    let all: [(&str, Lie); 8] = [
        ("coin", once(1, LIST, 1, 40)),
        ("mask", once(1, NEXT, 1, 0)),
        ("key of the coin", once(1, NEXT, 2, 33)),
        ("key of a keeper", once(1, NEXT, 2, 96 + 5)),
        ("tag on the chain", in_bodies(1, -1)),
        ("tag on the reject key", in_bodies(1, 0)),
        ("tag on the accept key", in_bodies(1, 16)),
        ("term of a seed", in_bodies(1, 32 + 40)),
    ];
    for (what, lie) in all {
        let named = if what.starts_with("tag") { 0b10 } else { 0 };
        let c = play(1, false, lie, named, 0b10 ^ named).0;
        assert!(c.disputes == 1 && c.trials == 1, "{what}: {c:?}");
    }
}

#[test]
fn a_false_pad_opens_the_key_of_its_pair() {
    for (f, j) in [(1, 2), (3, 6)] {
        let c = play(f, f > 1, other_key(j), 1 << j, 0).0;
        assert!(c.disputes == 1 && c.trials == 0);
    }
}

/// A false answer of holder 1 to List leads to a dispute, in which this lie follows.
#[track_caller]
fn end(lie: Lie, named: Set, late: Set) {
    let mut w = World::dealt(2, Seeds::Run(4), false).small(12);
    w.lie = Some(both(once(1, LIST, 1, 0), lie));
    (0..3).for_each(|i| drop(w.sign(&mut Meter::new(7), b"", &[i]).unwrap()));
    blamed(&w, named, late);
}

#[test]
fn lies_inside_a_dispute_are_named_or_late() {
    end(once(3, DISPUTE, 1, 3), 0, 0b1000);
    end(once(3, DISPUTE, 1, 200), 0, 0b1000);
    end(once(3, DISPUTE, 1, -1), 0, 0b1010);
    end(once(3, ANSWER, 1, 5), 0b1000, 0b10);
    // Holder 3 signs the false sketch that it has sent, and in the second case it changes this signature.
    let signed = || {
        let own: Lie = Box::new(|j, p, _, _| p.leave_out((rule::OWN_SKETCH * (j == 3) as u64, 0)));
        both(own, once(3, DISPUTE, 1, 3))
    };
    end(signed(), 0b1000, 0);
    end(both(signed(), once(3, SKETCH, 1, 9)), 0, 0b1000);
}

#[test]
fn a_malformed_entry_is_left_out_and_a_false_one_is_named_by_the_certificate() {
    assert_eq!([255, 0].map(sealed), [0b100, 0b10_0100]);
}

/// Holder 2 signs a false account, and holder 5 fills the end of its value for the certificate and signs it.
fn sealed(fill: u8) -> Set {
    let mut w = World::dealt(2, Seeds::Run(5), false).small(6);
    w.lie = Some(Box::new(move |j, p, b, a| {
        let (h, stock) = p.inside();
        if j == 2 && last(b).0 == LIST {
            h.without.1 = TRUE_ROWS;
            stock.0.iter_mut().flat_map(|x| &mut x.kits).flatten().for_each(|k| k.0.mask ^= 1);
        }
        if let (5, (SEAL, body), Some(x)) = (j, last(b), a) {
            let (parts, kid) = (letter::split(&body[1..], 3).unwrap(), h.group().kid);
            let on = account::signed(&h.roster, &kid, &parts[0], &parts[2]).unwrap().1;
            x.truncate(x.len() - SIGNATURE_BYTES);
            x.iter_mut().rev().take(10).for_each(|b| *b = fill);
            x.extend(sign_value(&mut h.signer, &kid, &on, &account::rings(&parts[2]).unwrap(), x));
        }
    }));
    w.short = true;
    w.choose(|c| c.certify = true);
    w.sign(&mut Meter::new(7), b"", b"m").unwrap();
    assert_eq!(w.coordinator.named(), 0b10_0100);
    w.coordinator.certificates()[0].0
}

#[test]
fn a_false_sketch_has_a_certificate() {
    let mut w = World::dealt(1, Seeds::Run(5), true).small(12);
    w.lie = Some(other_key(2));
    w.choose(|c| c.certify = true);
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    let ((claims, terms), mut found) =
        (common::terms(1, Long::Aes, w.seeds), w.coordinator.certificates().remove(0).1);
    assert_eq!(judge(w.parties[0].group(), &terms, &claims, &found), Ok(0b100));
    for at in [4, 5, 9, 80, 200, found.len() - 9] {
        found[at] ^= 1;
        assert!(judge(w.parties[0].group(), &terms, &claims, &found).is_err(), "{at}");
        found[at] ^= 1;
    }
    found[4] = 2;
    assert!(judge(w.parties[0].group(), &terms, &claims, &found).is_err());
    found[4] = 0;
    let (len, each) = (found.len(), 1 + 64 + SIGNATURE_BYTES);
    found[len - 2 * each..].rotate_left(each);
    assert!(judge(w.parties[0].group(), &terms, &claims, &found).is_err());
}

#[test]
fn a_malformed_point_is_named_also_if_too_few_are_left() {
    let cut: Lie = Box::new(|j, _, b, x| match (j, last(b).0) {
        (2, PAIR) => *x = Some(vec![0; 5]),
        (3, PAIR) => *x = None,
        _ => {}
    });
    let mut w = World::dealt(1, Seeds::Run(3), true).small(12);
    (w.lie, w.last) = (Some(both(other_key(2), cut)), 30);
    (0..2).for_each(|i| drop(w.sign(&mut Meter::new(4), b"", &[i]).unwrap()));
    // Holder 3 was late once, and finds no place in the queue beside f named holders.
    let c = &w.coordinator;
    assert_eq!((c.named(), c.active(), c.counts().events), (0b100, 0b1011, 2));
}

#[test]
fn a_false_sketch_modulo_p_has_a_certificate() {
    let mut w = World::dealt(1, Seeds::Run(5), true).small(12);
    let own: Lie = Box::new(|j, p, _, _| p.leave_out((rule::OWN_SKETCH * (j == 2) as u64, 0)));
    w.lie = Some(both(both(own, in_bodies(2, -1)), once(2, DISPUTE, 1, 64 + 3)));
    w.choose(|c| c.certify = true);
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    let found = w.coordinator.certificates();
    assert!(w.coordinator.named() == 0b100 && found.len() == 1 && found[0].1[4] == 1);
}

/// Holder 2 signs a false account on (Z1), and (Z2) finishes the release.
#[test]
fn a_certificate_that_is_due_after_the_signature_comes_at_resume() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
    w.lie = Some(Box::new(|j, p, b, _| {
        let (h, stock) = p.inside();
        if j == 2 && last(b).0 == LIST {
            h.without.1 = TRUE_ROWS;
            let all = stock.0.iter_mut().flat_map(|x| &mut x.attempts).flatten();
            all.for_each(|a| a.data.lanes[0] = (a.data.lanes[0] + 1) % 8_380_417);
        }
    }));
    w.choose(|c| c.certify = true);
    w.sign(&mut m, b"", b"m").unwrap();
    assert!(w.coordinator.named() == 0b100 && w.coordinator.certificates().is_empty());
    let turn = w.coordinator.resume().unwrap();
    w.drive(&mut m, turn, (b"", b""));
    assert!(w.coordinator.certificates().len() == 1 && w.coordinator.resume().is_err());
}

#[test]
fn signers_with_no_second_approval_are_late_and_not_named() {
    let mut w = World::dealt(1, Seeds::Run(5), true);
    w.again = false;
    while w.coordinator.counts().refused == 0 {
        w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    }
    assert!(w.coordinator.named() == 0 && w.coordinator.counts().events == 3);
}

#[test]
fn the_timer_of_an_older_batch_touches_no_later_one() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(9), false).small(3), Meter::new(4));
    let timer: Lie = Box::new(|_, p, _, _| p.abandon(p.used().batches.saturating_sub(1)));
    (w.short, w.last, w.lie) = (true, 6, Some(timer));
    (0..2).for_each(|_| w.batch(&mut m));
    (0..2).for_each(|i| drop(w.sign(&mut m, b"", &[i]).unwrap()));
    assert_eq!(w.coordinator.counts().events, 0);
}

#[test]
fn a_holder_with_a_fault_in_a_key_signs_no_sketch() {
    let mut lie = other_key(2);
    let fault: Lie = Box::new(move |j, p, b, x| {
        lie(j, p, b, x);
        p.leave_out((0, 0));
    });
    play(1, false, fault, 0, 0b100);
}

/// Holder 1 sends a false response, and nobody approves the list beside (Z1).
#[test]
fn a_release_is_finished_with_no_second_approval() {
    let mut w = World::dealt(1, Seeds::Run(5), true);
    (w.lie, w.again) = (Some(in_bodies(1, 32 + 96 + 5)), false);
    w.last = 3;
    let mut signed = 0;
    while w.coordinator.counts().events == 0 {
        w.sign(&mut Meter::new(4), b"", b"m").unwrap();
        signed += 1;
    }
    blamed(&w, 0b10, 0);
    assert_eq!(finished(&w.coordinator.counts(), signed), 1);
}

/// Holders 0 and 1 are down, and holder 1 opens a new link whenever holder 0 is in the queue. After 300 stays holder 0
/// answers and prepares.
#[test]
fn a_holder_that_was_away_for_long_joins_again() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(3), false).small(2), Meter::new(4));
    (w.short, w.silent) = (true, 0b11);
    w.batch(&mut m);
    let mut stays = 0;
    while stays < 300 || w.coordinator.active() & 1 == 0 {
        if w.coordinator.active() & 1 == 1 {
            stays += 1;
            w.batch(&mut m);
        } else {
            w.coordinator.relink(1).unwrap();
        }
    }
    let before = w.coordinator.counts().events;
    w.silent = 0b10;
    w.batch(&mut m);
    assert!(
        w.coordinator.active() & 1 == 1
            && w.coordinator.counts().events == before
            && w.parties[0].held()[0] > 0
    );
}
