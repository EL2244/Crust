//! Plays for the coordinator of key generation, each beside a twin; tests/drive says when a play ends well.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod drive;

use drive::*;
use nunatak_stateless::Abort;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::Step;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::seeds::{self, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request, Signatures};
use nunatak_stateless::keygen::{Party, Published, key};
use nunatak_stateless::keys::Keys;

#[test]
fn a_calm_run_takes_nine_rounds_and_leaves_no_repair() {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    must(d.judge(4));
    assert_eq!((d.rounds, d.delivered.len(), d.c.counts().repeats), (9, 4, 0));
    assert!((0..4).all(|i| !d.c.owes_repair(i)));
}

// Part A: items and lists.

/// Party 0 changes its dealing, signs it anew if resign holds, and is silent from then on.
fn dealer_zero(resign: bool, change: fn(&mut seeds::Dealing)) -> Drive {
    let mut d = Drive::new(&[]);
    let mut hook = changed(0, |_, r| match r {
        Reply::Hello(h) => Some(Reply::Hello(h)),
        Reply::Deal(mut x) => {
            change(&mut x);
            if resign {
                x.resign(&secret(0), &ids(), &pi()).unwrap();
            }
            Some(Reply::Deal(x))
        }
        _ => None,
    });
    must(d.settle(0, &mut hook));
    d
}

#[test]
fn items_that_the_header_does_not_name_are_not_listed() {
    dealer_zero(false, |x| x.items.iter_mut().for_each(|i| i.masked[0] ^= 1));
}

#[test]
fn items_of_another_length_are_not_handed_on() {
    let d = dealer_zero(true, |x| x.items.iter_mut().for_each(|i| i.masked.push(0)));
    assert_eq!((d.c.counts().lists, d.c.counts().complaints, d.c.named()), (1, 0, [false; 4]));
}

#[test]
fn a_dealer_with_one_item_is_not_listed() {
    dealer_zero(true, |x| x.items.truncate(1));
}

#[test]
fn a_dealing_under_a_false_signature_is_not_taken() {
    dealer_zero(false, |x| x.header.sig[9] ^= 1);
}

#[test]
fn twin_a_true_dealing_then_silence() {
    let d = dealer_zero(true, |_| {});
    assert_eq!(d.c.counts().lists, 1);
}

#[test]
fn each_holder_forwards_once_to_a_party_that_always_lacks_bytes() {
    let mut missed = 0;
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m).unwrap()) {
        (3, Request::List { .. }) => named(p, m, Reply::Missing(vec![(0, 1)])),
        (0, Request::List { .. }) if missed < 8 => {
            missed += 1;
            Err(Abort::Link)
        }
        _ => parties[p].answer(m),
    };
    let mut d = Drive::new(&[]);
    d.run(&mut hook);
    must(d.judge(3));
    for h in [1, 2] {
        assert_eq!(d.count(h, |r| matches!(r, Request::Forward { .. })), 1, "holder {h}");
    }
}

/// Party 0 flips a bit of one kind of signature and follows the protocol otherwise, beside a party that is late once.
fn false_signature(kind: u8, lies: &[(usize, Lie)]) -> Drive {
    let flip = |mut s: Vec<u8>| {
        s[9] ^= 1;
        s
    };
    let mut hook = changed(0, move |_, r| match r {
        Reply::Accept { sig, points } if kind == 1 => Some(Reply::Accept { sig: flip(sig), points }),
        Reply::Commit { sig, points } if kind == 2 => Some(Reply::Commit { sig: sig.map(flip), points }),
        Reply::Final { sig, given } if kind == 3 => Some(Reply::Final { sig: flip(sig), given }),
        r => Some(r),
    });
    let mut d = Drive::new(lies);
    must(d.settle(0, &mut hook));
    assert_eq!(d.c.named(), [false; 4]);
    d
}

/// Whether each delivery holds three final signatures that verify.
fn three_finals(d: &Drive) -> bool {
    let key = d.parties[1].published().unwrap();
    let ready = |finals: &Signatures| Published { finals: finals.clone(), ..key.clone() }.ready(&d.purpose);
    d.delivered.iter().all(|x| ready(&x.1.finals).is_some())
}

#[test]
fn a_false_accept_does_not_enter_the_certificate() {
    false_signature(1, &[]);
}

#[test]
fn a_false_commit_does_not_count() {
    false_signature(2, &[]);
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_final_signature_does_not_count() {
    assert!(three_finals(&false_signature(3, &[(3, Lie::Late(Step::Final))])));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_true_signatures() {
    assert!(three_finals(&false_signature(0, &[(3, Lie::Late(Step::Final))])));
}

#[cfg(feature = "cheat")]
#[test]
fn the_delivery_waits_for_three_final_signatures() {
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Final)), (3, Lie::Late(Step::Final))]);
    must(d.settle(0, &mut ask));
    assert!(three_finals(&d));
}

// Part B: replies of another shape accuse nobody.

#[cfg(feature = "cheat")]
fn shorter(step: Step) -> [bool; 4] {
    let mut hook = changed(0, move |q, r| match (q, r) {
        (_, Reply::Ends { mut ends, tags }) if step == Step::Ends => {
            ends.pop();
            Some(Reply::Ends { ends, tags })
        }
        (Request::Cubes { .. }, Reply::Vector { mut values, tags }) if step == Step::Cubes => {
            values.pop();
            Some(Reply::Vector { values, tags })
        }
        (Request::Key { .. }, Reply::Vector { mut values, tags }) if step == Step::Key => {
            values.pop();
            Some(Reply::Vector { values, tags })
        }
        (_, r) => Some(r),
    });
    let mut d = Drive::new(&[]);
    must(d.settle(0, &mut hook));
    d.c.named()
}

#[cfg(feature = "cheat")]
#[test]
fn vectors_of_another_length_are_late_and_name_nobody() {
    for step in [Step::Ends, Step::Cubes, Step::Key] {
        assert_eq!(shorter(step), [false; 4], "{step:?}");
    }
}

#[cfg(feature = "cheat")]
#[test]
fn twin_false_vectors_of_the_right_length_name_their_sender() {
    for lie in [Lie::FalseEnds, Lie::FalseOpening(3), Lie::FalseOpening(4)] {
        let mut d = Drive::new(&[(0, lie)]);
        must(d.settle(0, &mut ask));
        assert!(d.c.named()[0], "{lie:?}");
    }
}

#[cfg(feature = "cheat")]
#[test]
fn an_answer_to_another_request_is_dropped() {
    // The network holds back party 1's vector of the cubes in a first run, and shows it in a run on another list.
    for late in [true, false] {
        let mut first = Drive::new(&[(0, Lie::SilentAt(Step::Deal))]);
        let mut held = None;
        first.run(&mut |p, m, parties| {
            let out = parties[p].answer(m);
            if p == 1 && is_cubes(&bare(m).unwrap()) {
                held = out.clone().ok();
            }
            out
        });
        let mut d = Drive::new(&[]);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let cubes = p == 1 && late && is_cubes(&bare(m).unwrap());
            match held.take_if(|_| cubes) {
                Some(old) => Ok(old),
                None => parties[p].answer(m),
            }
        };
        must(d.settle(4, &mut hook));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn silence_at_the_signature_on_a_proof_names_nobody() {
    // Party 3 complains falsely of party 0's MAC while party 1 is late, so that party 0 is asked to sign.
    for missed in [true, false] {
        let mut complained = false;
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m).unwrap()) {
            (3, Request::Ends { .. }) if !complained => {
                complained = true;
                named(p, m, Reply::Complain(vec![0]))
            }
            (0, Request::SignProof) if missed => Err(Abort::Link),
            _ => parties[p].answer(m),
        };
        let mut d = Drive::new(&[(1, Lie::Late(Step::Ends))]);
        must(d.settle(3, &mut hook));
        assert!(d.count(0, |r| *r == Request::SignProof) > 0);
    }
}

/// Listed dealer 0 deals false bytes to party 3, whose true complaint meets two accepts. If certified holds, party 3
/// first misses the list until the coordinator holds a certificate, and the coordinator restarts from its disk.
#[cfg(feature = "cheat")]
fn true_complaint(certified: bool) -> Drive {
    let mut d = Drive::new(&[(0, Lie::FalseDeal(Some(3)))]);
    if certified {
        d.until(&mut dropping(|p, r| p == 3 && matches!(r, Request::List { .. })), is_commit);
        d.restart_coordinator();
    }
    d.parties[0].cheat(Lie::Silent(Step::Accept));
    must(d.settle(0, &mut ask));
    let complained = d.log.iter().any(|x| matches!(x.2, Some(Reply::Complaint(_))));
    assert!(complained && d.c.named()[0], "{}", d.summary());
    d
}

/// The lists that a coordinator showed, by their dealers.
fn lists(d: &Drive) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for (_, r, _) in &d.log {
        if let Request::List { list, .. } = r {
            out.push(list.iter().map(|h| h.from).collect());
        }
    }
    out.dedup();
    out
}

#[cfg(feature = "cheat")]
#[test]
fn a_true_complaint_after_the_certificate_keeps_the_list() {
    assert_eq!(lists(&true_complaint(true)), [[0, 1]]);
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_true_complaint_with_no_certificate_drops_the_list() {
    assert_eq!(lists(&true_complaint(false)), [[0, 1], [1, 2]]);
}

// Late parties, restarts and the cost in rounds.

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_restarts_in_the_run_is_shown_the_list_again() {
    for restarts in [true, false] {
        let mut d = Drive::new(&[(0, Lie::Silent(Step::Commit))]);
        d.until(&mut ask, |r| matches!(r, Request::Prove { .. }));
        if restarts {
            restart(&d.purpose, 1, &mut d.parties);
        }
        must(d.settle(0, &mut ask));
    }
}

/// Prover 1 spoils its MAC on its proof for party 0 alone, signs nothing, and is silent from the cubes on, so that the
/// check passes without party 0 and the opening needs it.
#[cfg(feature = "cheat")]
#[test]
fn after_a_passed_check_new_windows_need_no_points() {
    let mut hook = changed(1, |q, r| match (q, r) {
        (_, Reply::Proof { proof, mut tags }) => {
            tags[0] = [0; 32];
            Some(Reply::Proof { proof, tags })
        }
        (Request::SignProof, _) => None,
        (_, r) => Some(r),
    });
    let mut d = Drive::new(&[(1, Lie::Silent(Step::Cubes))]);
    d.run(&mut hook);
    must(d.judge(1));
    assert_eq!((d.count(2, is_commit), d.count(2, |r| matches!(r, Request::List { .. }))), (1, 1));
    assert!(d.rounds <= ROUNDS_AFTER_A_PASS, "{}", d.summary());
}

/// Rounds of the play above: nine in calm, one for the signature, three for the new check and three for key tags.
const ROUNDS_AFTER_A_PASS: usize = 16;

/// Prover 3 is named at the cubes. Party 0 then restarts and is shown the proofs again, with prover 3's MAC spoiled
/// if spoil holds, so that it complains of a prover that is asked nothing more.
#[cfg(feature = "cheat")]
fn restart_beside_a_named_prover(spoil: bool) -> usize {
    let mut d = Drive::new(&[(3, Lie::FalseOpening(3))]);
    d.until(&mut ask, is_cubes);
    restart(&d.purpose, 0, &mut d.parties);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, Request::decode(m)?) {
        (0, Request::Whole(mut steps)) if spoil => {
            for step in &mut steps {
                if let Request::Ends { proofs } = step {
                    proofs.iter_mut().filter(|x| x.0 == 3).for_each(|x| x.2 = [0; 32]);
                }
            }
            named(p, m, Reply::decode_named(&parties[0].answer(&Request::Whole(steps).encode())?)?.1)
        }
        _ => parties[p].answer(m),
    };
    must(d.settle(3, &mut hook));
    assert!(d.c.named()[3] && d.count(3, |r| *r == Request::SignProof) == 0);
    d.log.iter().filter(|x| x.0 == 0 && matches!(&x.2, Some(Reply::Complain(h)) if *h == [3])).count()
}

#[cfg(feature = "cheat")]
#[test]
fn nobody_waits_for_the_signature_of_a_named_prover() {
    assert!(restart_beside_a_named_prover(true) > 0);
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_restart_beside_a_named_prover_with_a_true_mac() {
    assert_eq!(restart_beside_a_named_prover(false), 0);
}

/// Party 3 deals late, so that the others make no MAC for it, and party 0 is silent from the cubes on.
#[cfg(feature = "cheat")]
#[test]
fn tags_that_were_absent_are_asked_for_again_after_a_new_part() {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Deal)), (0, Lie::Silent(Step::Cubes))]);
    d.run(&mut ask);
    must(d.judge(0));
    assert_eq!(d.count(1, |r| matches!(r, Request::Prove { .. })), 1, "{}", d.summary());
    assert_eq!(d.count(1, |r| matches!(r, Request::Ends { .. })), 2, "{}", d.summary());
}

#[cfg(feature = "cheat")]
#[test]
fn a_late_hello_beside_a_silent_party_costs_four_rounds() {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Hello)), (0, Lie::Silent(Step::Commit)), (0, Lie::NoServe)]);
    d.until(&mut ask, is_cubes);
    assert!(d.rounds <= 7 + 4, "{}", d.summary());
    must(d.settle(0, &mut ask));
}

#[cfg(feature = "cheat")]
#[test]
fn a_request_on_a_dropped_check_keeps_nobody_out() {
    for lies in [&[(0, Lie::FalseProof), (3, Lie::Late(Step::Ends))][..], &[(0, Lie::FalseProof)]] {
        let mut d = Drive::new(lies);
        d.until(&mut ask, is_cubes);
        assert_eq!(d.rounds, 11, "{}", d.summary());
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_silent_party_costs_two_rounds_from_the_commit_on() {
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Commit))]);
    d.until(&mut ask, |r| matches!(r, Request::Prove { .. }));
    assert_eq!(d.rounds, 5 + 2);
}

#[cfg(feature = "cheat")]
#[test]
fn other_squares_void_the_cubes() {
    let mut d = Drive::new(&[(0, Lie::FalsePoint(1)), (0, Lie::Silent(Step::Commit))]);
    must(d.settle(0, &mut ask));
}

#[cfg(feature = "cheat")]
#[test]
fn lateness_costs_its_own_rounds_alone() {
    let is_final = |r: &Request| matches!(r, Request::Final { .. });
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Key)), (3, Lie::Late(Step::Key))]);
    d.until(&mut ask, is_final);
    assert_eq!(d.rounds, 9 + 1, "one refusal");
    let (mut d, mut lost) = (Drive::new(&[(0, Lie::Silent(Step::Key))]), 0);
    let mut hook = dropping(|p, r| {
        lost += (p == 3 && is_key(r)) as usize;
        p == 3 && is_key(r) && lost <= 3
    });
    d.until(&mut hook, is_final);
    assert_eq!(d.rounds, 9 + 3, "three lost requests");
}

#[cfg(feature = "cheat")]
#[test]
fn two_silent_parties_end_the_run_at_the_cap() {
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Commit)), (1, Lie::Silent(Step::Prove))]);
    d.run(&mut ask);
    assert_eq!((d.c.status(), d.c.named()), (Status::Failed, [false; 4]));
}

// A coordinator that takes over.

/// A first coordinator lists dealers 1 and 2 and shows its certificate to these parties alone.
fn marked_by(parties: &[usize]) -> Drive {
    let mut d = Drive::new(&[]);
    let mut a = dropping(|p, r| match r {
        Request::Hellos(_) => p == 0,
        Request::Commit { .. } => !parties.contains(&p),
        _ => false,
    });
    d.until(&mut a, is_commit);
    d
}

#[test]
fn a_coordinator_that_takes_over_takes_the_marked_list() {
    let mut d = marked_by(&[2, 3]);
    d.take_over();
    must(d.settle(4, &mut ask));
}

#[test]
fn twin_one_that_asks_for_no_marks_stalls() {
    let mut d = marked_by(&[2, 3]);
    d.start_again();
    assert!(d.settle(4, &mut ask).is_err());
    assert_eq!(d.count(0, is_cubes), 0, "the cubes are not asked for on two commits");
}

#[cfg(feature = "cheat")]
#[test]
fn a_marked_list_stays_after_a_proof_against_its_dealer() {
    let mut d = marked_by(&[3]);
    d.take_over();
    d.parties[1].cheat(Lie::FalseDeal(None));
    must(d.settle(1, &mut ask));
    assert!(d.c.named()[1] && d.c.counts().lists == 1, "{}", d.summary());
}

#[cfg(feature = "cheat")]
#[test]
fn commits_move_the_run_from_a_marked_list() {
    let mut d = marked_by(&[1]);
    d.start_again();
    d.until(&mut ask, is_cubes);
    d.take_over();
    d.parties[0].cheat(Lie::Silent(Step::Hello));
    let mut late = true;
    let mut hook = changed(1, |_, r| match r {
        Reply::Marks { mark, .. } if late => {
            late = false;
            Some(Reply::Marks { mark, commits: None, last: None })
        }
        r => Some(r),
    });
    must(d.settle(0, &mut hook));
}

/// After a first coordinator, party 0 shows signatures of one list on another list that holds it, then is silent.
fn false_marks(commits: bool, lie: bool) {
    let mut d = Drive::new(&[]);
    d.until(&mut ask, if commits { is_key } else { is_commit });
    let h = d.headers();
    let other: Listed = vec![h[0].clone().unwrap(), h[3].clone().unwrap()];
    d.take_over();
    let mut hook = changed(0, |_, r| match r {
        Reply::Marks { mark: Some(m), commits: Some(c), .. } if commits && lie => {
            Some(Reply::Marks { mark: Some(m), commits: Some((other.clone(), c.1)), last: None })
        }
        Reply::Marks { mark: Some(m), commits: None, .. } if lie => {
            Some(Reply::Marks { mark: Some((other.clone(), m.1)), commits: None, last: None })
        }
        r @ Reply::Marks { .. } => Some(r),
        _ => None,
    });
    must(d.settle(0, &mut hook));
    assert_eq!(d.c.counts().lists, 1);
}

#[test]
fn commits_of_another_list_do_not_move_the_run() {
    false_marks(true, true);
}

#[test]
fn accepts_of_another_list_make_no_mark() {
    false_marks(false, true);
}

#[test]
fn twin_true_marks_then_silence() {
    false_marks(true, false);
    false_marks(false, false);
}

#[cfg(feature = "cheat")]
#[test]
fn commits_in_answer_to_another_list_move_the_run() {
    for shows in [true, false] {
        let mut d = Drive::new(&[]);
        d.until(&mut ask, is_key);
        d.start_again();
        d.parties[0].cheat(Lie::Silent(Step::Hello));
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let out = parties[p].answer(m)?;
            let commits = matches!(Reply::decode_named(&out)?.1, Reply::Marks { .. });
            if commits && !shows { Err(Abort::Link) } else { Ok(out) }
        };
        assert_eq!(d.settle(0, &mut hook).is_ok(), shows);
        assert!(!shows || d.count(1, |r| *r == Request::Marks) == 0);
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_liar_in_the_products_does_not_stop_a_coordinator_that_took_over() {
    for lie in [Lie::FalsePoint(1), Lie::FalseShare(2), Lie::FalseProof] {
        let mut d = Drive::new(&[]);
        d.until(&mut ask, is_key);
        d.take_over();
        d.parties[2].cheat(lie);
        must(d.settle(2, &mut ask));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn all_parties_restart_and_a_new_coordinator_finishes_the_opened_key() {
    let mut d = Drive::new(&[]);
    d.until(&mut ask, is_key);
    for i in 0..4 {
        restart(&d.purpose, i, &mut d.parties);
    }
    d.take_over();
    d.parties[0].cheat(Lie::Silent(Step::Hello));
    must(d.settle(0, &mut ask));
    let mut twin = Drive::new(&[]);
    twin.run(&mut ask);
    let pk = |x: &Drive| Keys::decode(&x.parties[1].stored().unwrap()).unwrap().pk.clone();
    assert_eq!(pk(&d), pk(&twin));
}

/// All finish, party 2 loses its writes, and a coordinator takes over. Party 0 changes the final state that it shows
/// and is silent after; parties 1 and 3 show one final signature each, or all that they hold, and some are late once.
#[cfg(feature = "cheat")]
fn finished_then_lost(lie: u8, one_each: bool, late: &[usize]) {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    lose(&d.purpose, 2, &mut d.parties);
    d.take_over();
    for &i in late {
        d.parties[i].cheat(Lie::Late(Step::Marks));
    }
    let mut hook =
        |p: usize, m: &[u8], parties: &mut [Party]| match (p, Reply::decode_named(&parties[p].answer(m)?)?.1)
        {
            (0, Reply::Marks { mark, commits, last: Some((list, mut replies, mut finals)) }) => {
                match lie {
                    1 => replies[3][0] = (replies[3][0] + 1) % 8_380_417,
                    2 => replies[3].truncate(9),
                    _ => {}
                }
                if lie > 0 {
                    let kd0 = seeds::first_digest(&pi(), &seeds::list_digest(&pi(), &list));
                    let last = replies.iter().fold(key::first_view(&kd0, 0), |v, r| key::next_view(&v, r));
                    let (kd, rho) = (key::final_digest(&kd0, &last), key::rho_of(&replies[2][key::VALUES..]));
                    let body = key::final_body(&kd, &rho, &replies[3]);
                    finals[0] = (0, seeds::sign(&secret(0), &ids(), &pi(), 0, b"final", &body).unwrap());
                }
                named(p, m, Reply::Marks { mark, commits, last: Some((list, replies, finals)) })
            }
            (0, _) => Err(Abort::Link),
            (_, Reply::Marks { mark, commits, last: Some((list, replies, mut finals)) }) if one_each => {
                finals.retain(|s| s.0 == p);
                named(p, m, Reply::Marks { mark, commits, last: Some((list, replies, finals)) })
            }
            (_, r) => named(p, m, r),
        };
    must(d.settle(0, &mut hook));
    assert_eq!(d.count(1, is_commit), 0);
    if lie == 1 && one_each {
        assert!(d.c.published().unwrap().finals.iter().all(|s| s.0 != 0), "the false signature was kept");
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_finished_key_is_taken_from_final_states_that_two_signatures_back() {
    finished_then_lost(0, false, &[1, 3]);
    finished_then_lost(1, true, &[3]);
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_final_state_under_one_signature_is_not_taken() {
    finished_then_lost(1, true, &[1, 3]);
    finished_then_lost(1, false, &[1, 3]);
    finished_then_lost(2, false, &[1, 3]);
}

// The delivery, key tags and repair.

#[cfg(feature = "cheat")]
#[test]
fn each_giver_is_asked_once_for_a_set() {
    let mut d = Drive::new(&[(0, Lie::FalseKeyTags)]);
    d.run(&mut dropping(|p, r| p == 0 && matches!(r, Request::Tags { .. })));
    must(d.judge(0));
    let mut asked: Vec<_> = d.log.iter().filter(|x| matches!(x.1, Request::Tags { .. })).collect();
    let all = asked.len();
    asked.sort_by_key(|x| (x.0, x.1.encode()));
    asked.dedup_by_key(|x| (x.0, x.1.encode()));
    assert!(all > 0 && asked.len() == all);
}

#[cfg(feature = "cheat")]
#[test]
fn a_set_that_an_honest_giver_missed_leaves_a_repair_due() {
    for missed in [true, false] {
        let mut d = Drive::new(&[(0, Lie::FalseKeyTags)]);
        d.run(&mut dropping(|p, r| missed && p == 3 && matches!(r, Request::Tags { .. })));
        assert_eq!((1..4).any(|i| d.c.owes_repair(i)), missed);
        must(d.settle(0, &mut ask));
        assert!((1..4).all(|i| !d.c.owes_repair(i)));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_missed_delivery_after_a_repair_leaves_a_repair_due() {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask);
    d.parties[3].honest();
    d.deaf = Some(1);
    assert!(d.c.repair(3));
    d.run(&mut ask);
    assert!(d.c.owes_repair(1) && !d.c.owes_repair(2));
    d.deaf = None;
    must(d.settle(4, &mut ask));
}

#[test]
fn a_delivery_that_was_missed_once_is_made_again() {
    let mut d = Drive::new(&[]);
    d.until(&mut ask, |r| matches!(r, Request::Final { .. }));
    d.c.requests();
    d.deaf = Some(2);
    assert!(d.step(&mut ask));
    d.deaf = None;
    d.run(&mut ask);
    must(d.judge(4));
}

#[cfg(feature = "cheat")]
#[test]
fn a_repair_that_the_holders_do_not_serve_returns_to_the_caller() {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask);
    d.parties[3].honest();
    d.parties[0].cheat(Lie::Silent(Step::Hello));
    let before = d.rounds;
    assert!(d.c.repair(3));
    d.run(&mut dropping(|p, r| p == 1 && matches!(r, Request::Forward { .. })));
    assert!(d.c.status() == Status::Done && d.rounds - before < 10 && d.c.owes_repair(3), "{}", d.summary());
    must(d.settle(0, &mut ask));
}

#[test]
fn a_party_that_takes_no_delivery_holds_nothing_up() {
    let mut d = Drive::new(&[]);
    d.deaf = Some(2);
    d.run(&mut ask);
    must(d.judge(2));
    assert!(d.c.owes_repair(2) && !d.c.owes_repair(1));
    d.deaf = None;
    must(d.settle(4, &mut ask));
}

#[cfg(feature = "cheat")]
#[test]
fn the_others_take_the_key_tags_of_a_repaired_giver() {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask);
    d.parties[3].honest();
    must(d.settle(4, &mut ask));
}

/// Party 3 misses the run; in its repair, party 1 misses one request, or answers it under a false signature.
#[cfg(feature = "cheat")]
fn pairing_missed(kind: u8) -> Drive {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask);
    d.parties[3].honest();
    let mut hook = changed(1, |q, r| match (q, r) {
        (Request::Hellos(_), _) if kind == 1 => None,
        (Request::PairWith { .. }, _) if kind == 2 => None,
        (Request::PairWith { .. }, Reply::Final { mut sig, given }) if kind == 3 => {
            sig[9] ^= 1;
            Some(Reply::Final { sig, given })
        }
        (_, r) => Some(r),
    });
    assert!(d.c.repair(3));
    d.run(&mut hook);
    d
}

#[cfg(feature = "cheat")]
#[test]
fn a_missed_exchange_of_parts_leaves_the_repair_due() {
    for kind in [1, 2, 3] {
        let mut d = pairing_missed(kind);
        assert!(d.c.owes_repair(3), "kind {kind}");
        must(d.settle(4, &mut ask));
        assert!(!d.c.owes_repair(3));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_held_the_part_before_takes_the_key_tags_of_a_repaired_giver() {
    let mut d = Drive::new(&[(3, Lie::Silent(Step::Cubes))]);
    d.run(&mut ask);
    d.parties[3].honest();
    assert!(d.c.repair(3));
    d.run(&mut dropping(|p, r| p == 1 && matches!(r, Request::PairWith { .. })));
    must(d.judge(4));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_whole_repair_leaves_nothing_due() {
    let d = pairing_missed(0);
    assert!((0..4).all(|i| !d.c.owes_repair(i)));
}

#[test]
fn an_old_hello_does_not_replace_a_higher_draw() {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    let old = d.log.iter().find_map(|x| x.2.clone().filter(|r| x.0 == 1 && matches!(r, Reply::Hello(_))));
    let draw = d.parties[1].disk().draw + 1;
    redraw(&d.purpose, 1, draw, 5, &mut d.parties);
    assert!(d.c.repair(1));
    must(d.settle(4, &mut ask));
    let shows =
        |r: &Request, x: u8| matches!(r, Request::Hellos(h) if h.iter().any(|h| h.from == 1 && h.draw == x));
    assert!(d.log.iter().any(|x| shows(&x.1, draw)));
    d.log = Vec::new();
    assert!(d.c.repair(1));
    d.run(&mut changed(1, |q, r| if *q == Request::Start { old.clone() } else { Some(r) }));
    assert!(!d.log.iter().any(|x| shows(&x.1, draw - 1)));
}

/// Each lie at each place beside each honest party that is late once at each step. It takes minutes, so it runs on
/// request.
#[cfg(feature = "cheat")]
#[test]
#[ignore]
fn sweep_each_lie_beside_each_late_party() {
    use Step::*;
    let steps = [Hello, Deal, Accept, Forward, Commit, Prove, Ends, Cubes, Key, Final];
    let mut plays = Vec::new();
    for c in 0..4 {
        let mut lies = vec![Lie::FalseDeal(None), Lie::FalseComplaint, Lie::FalseForward, Lie::NoServe];
        lies.extend((1..4).map(|k| Lie::FalseDeal(Some((c + k) % 4))));
        lies.extend([Lie::FalsePoint(1), Lie::FalsePoint(2), Lie::FalseShare(1), Lie::FalseShare(2)]);
        lies.extend([Lie::FalseProof, Lie::FalseProofTags, Lie::FalseEnds, Lie::FalseEndsTags]);
        lies.extend([Lie::FalseOpening(3), Lie::FalseOpening(4), Lie::FalseKeyTags]);
        lies.extend(steps.iter().flat_map(|&s| [Lie::Silent(s), Lie::SilentAt(s)]));
        for l in lies {
            for h in (0..4).filter(|&h| h != c) {
                plays.extend(steps.iter().map(|&s| [(c, l), (h, Lie::Late(s))]));
            }
        }
    }
    let part: usize = std::env::var("SWEEP_EACH").map_or(1, |x| x.parse().unwrap());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (bad, most) = (std::sync::Mutex::new(Vec::new()), std::sync::atomic::AtomicUsize::new(0));
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                loop {
                    let k = part * next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(play) = plays.get(k) else { return };
                    let mut d = Drive::new(play);
                    if let Err(e) = d.settle(play[0].0, &mut ask) {
                        bad.lock().unwrap().push(format!("{play:?}: {e}"));
                    }
                    most.fetch_max(d.rounds, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    let bad = bad.into_inner().unwrap();
    println!("plays {}, failed {}, most rounds {most:?}", plays.len().div_ceil(part), bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// A reply of the corrupt party, changed at random in a form that passes the byte form.
fn twisted(dice: &mut Dice, c: usize, r: Reply) -> Option<Reply> {
    let to = dice.below(4) as usize;
    match (dice.below(6), r) {
        (0 | 1, _) => None,
        (2, Reply::Accept { .. }) => Some(Reply::Missing(vec![(0, 1)])),
        (2, Reply::Ends { .. }) => Some(Reply::Complain(vec![to])),
        (2 | 3, Reply::Deal(mut d)) => {
            d.items.retain(|i| i.to != to);
            d.resign(&secret(c), &ids(), &pi()).unwrap();
            Some(Reply::Deal(d))
        }
        (2 | 3, Reply::Proof { proof, mut tags }) => {
            tags[to] = [0; 32];
            Some(Reply::Proof { proof, tags })
        }
        (3, Reply::Ends { ends, mut tags }) => {
            tags[to] = [0; 32];
            Some(Reply::Ends { ends, tags })
        }
        (2 | 3, Reply::Vector { values, mut tags }) => {
            tags[to] = [0; 32];
            Some(Reply::Vector { values, tags })
        }
        (_, r) => Some(r),
    }
}

/// One play: a corrupt party with a lie and random changes throughout, honest parties whose requests or replies are
/// lost and who restart, at random among the first requests, and perhaps a coordinator that takes over.
#[cfg(feature = "cheat")]
fn random_play(seed: u64) -> Result<usize, String> {
    let mut dice = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let c = dice.below(4) as usize;
    let lies = [
        Lie::FalseDeal(None),
        Lie::FalseDeal(Some((c + 1) % 4)),
        Lie::FalseDeal(Some((c + 2) % 4)),
        Lie::FalseComplaint,
        Lie::FalseForward,
        Lie::FalsePoint(1),
        Lie::FalsePoint(2),
        Lie::FalseShare(1),
        Lie::FalseProof,
        Lie::FalseEnds,
        Lie::FalseOpening(3),
        Lie::FalseOpening(4),
        Lie::FalseKeyTags,
        Lie::NoServe,
        Lie::SilentAt(Step::Repair),
        Lie::SilentAt(Step::Repair),
    ];
    let mut d = Drive::new(&[(c, lies[dice.below(16) as usize])]);
    let (purpose, takeover) = (d.purpose.clone(), dice.below(3) == 0);
    let (mut rough, mut ended) = (dice.below(90), false);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        let q = bare(m).unwrap();
        ended = ended || matches!(q, Request::Final { .. });
        if p == c {
            let r = Reply::decode_named(&parties[p].answer(m)?)?.1;
            return twisted(&mut dice, c, r).map_or(Err(Abort::Link), |r| named(p, m, r));
        }
        rough = rough.saturating_sub(1);
        match if rough > 0 { dice.below(20) } else { 19 } {
            0..=2 => Err(Abort::Link),
            3 | 4 => parties[p].answer(m).and(Err(Abort::Link)),
            5 if !ended => {
                restart(&purpose, p, parties);
                Err(Abort::Link)
            }
            _ => parties[p].answer(m),
        }
    };
    // Theorem 3: once an honest party has written the commits, a new coordinator finishes with the same key.
    while takeover && (0..4).all(|i| i == c || d.parties[i].disk().committed.is_none()) && d.step(&mut hook) {
    }
    if takeover {
        d.take_over();
    }
    d.settle(c, &mut hook).map(|_| d.rounds).map_err(|e| format!("seed {seed}, corrupt {c}: {e}"))
}

/// Runs plays on threads, and gives their failures and the most rounds.
#[cfg(feature = "cheat")]
fn random_plays(first: u64, count: u64, threads: u64) -> (Vec<String>, usize) {
    let out: Vec<Result<usize, String>> = std::thread::scope(|s| {
        let lane =
            |t: u64| (first..first + count).filter(|k| k % threads == t).map(random_play).collect::<Vec<_>>();
        let handles: Vec<_> = (0..threads).map(|t| s.spawn(move || lane(t))).collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let most = out.iter().filter_map(|r| r.as_ref().ok()).max().copied().unwrap_or(0);
    (out.into_iter().filter_map(|r| r.err()).collect(), most)
}

#[cfg(feature = "cheat")]
#[test]
fn random_plays_end_with_one_key() {
    let count = std::env::var("RANDOM_PLAYS").map_or(24, |x| x.parse().unwrap());
    let first = std::env::var("RANDOM_FIRST").map_or(1, |x| x.parse().unwrap());
    let (bad, most) = random_plays(first, count, if count > 24 { 8 } else { 2 });
    println!("plays {count}, failed {}, most rounds {most}", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
