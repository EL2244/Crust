//! Plays with late messages, new parts and losses beside a silent or lying party, each beside a twin; tests/drive says
//! when a play ends well.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod drive;

use common::{COORDINATORS, certificate};
use drive::*;
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::seeds::{self, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request, Signatures};
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::{Lie, Step};

// An open request to prove that is never sent again.

/// Honest party 1 misses one request to prove if late holds. Party 2 follows the protocol up to its proof, and then
/// crashes.
#[cfg(feature = "cheat")]
fn crash_after_the_proof(late: bool) -> Result<(), String> {
    let mut d = Drive::new(if late { &[(1, Lie::Late(Step::Prove))] } else { &[] });
    let mut proved = false;
    let mut hook = dropping(|p, r| {
        let down = p == 2 && proved;
        proved = proved || (p == 2 && matches!(r, Request::Prove { .. }));
        down
    });
    d.settle(2, &mut hook)
}

#[cfg(feature = "cheat")]
#[test]
fn one_late_proof_beside_a_crash_is_asked_for_again() {
    must(crash_after_the_proof(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_late_proof() {
    must(crash_after_the_proof(false));
}

// A complaint of a MAC in answer to ends that are asked for again.

/// Party 3 sends its hello only after the cubes were asked for. Party 0 follows the protocol up to its ends, and
/// answers the request to deal to the late hello, under a higher draw if redraw holds. It is silent otherwise.
fn new_part_then_silence(redraw: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    let (mut cubes, sigma) = (false, seeds::purpose_seed(&secret(0), &pi(), 1, &[9; 32]));
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        let q = bare(m).unwrap();
        cubes = cubes || is_cubes(&q);
        match (p, q) {
            (3, Request::Start) if !cubes => Err(Abort::Link),
            (0, Request::Hellos(h)) if cubes && redraw => {
                named(p, m, Reply::Deal(seeds::Dealing::make(0, 1, &sigma, &secret(0), &ids(), &pi(), &h)?))
            }
            (0, Request::Hellos(_)) => parties[p].answer(m),
            (0, _) if cubes => Err(Abort::Link),
            _ => parties[p].answer(m),
        }
    };
    d.settle(0, &mut hook)
}

#[test]
fn a_new_part_of_a_silent_prover_stalls_nothing() {
    must(new_part_then_silence(true));
}

#[test]
fn twin_the_same_part_again() {
    must(new_part_then_silence(false));
}

/// The same play with no new draw: party 0 refuses the cubes, says that it lacks bytes, walks its steps again, and
/// gives its proof again with spoiled MACs if spoil holds.
fn proof_again_then_silence(spoil: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    let mut proofs = 0;
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        let q = bare(m).unwrap();
        match (p, q) {
            (3, Request::Start) if proofs < 2 => Err(Abort::Link),
            (0, Request::Cubes { .. }) if proofs < 2 && common::kind(m) == 16 => {
                named(p, m, Reply::Missing(vec![(1, 2)]))
            }
            (0, Request::Cubes { .. }) if proofs < 2 => Err(Abort::Order),
            (0, Request::Prove { .. }) if proofs < 2 => {
                proofs += 1;
                match Reply::decode_named(&parties[p].answer(m)?)?.1 {
                    Reply::Proof { proof, .. } if proofs == 2 && spoil => {
                        named(p, m, Reply::Proof { proof, tags: [[0; 32]; 4] })
                    }
                    r => named(p, m, r),
                }
            }
            (0, Request::Hellos(_)) => parties[p].answer(m),
            (0, _) if proofs == 2 => Err(Abort::Link),
            _ => parties[p].answer(m),
        }
    };
    d.settle(0, &mut hook)
}

#[test]
fn spoiled_macs_on_a_second_proof_stall_nothing() {
    must(proof_again_then_silence(true));
}

#[test]
fn twin_true_macs_on_a_second_proof() {
    must(proof_again_then_silence(false));
}

// Key tags of a repaired giver.

/// Party 3 misses the request of its final signature alone, and is repaired. Party 1 misses one request to pair if
/// missed holds. Nobody is corrupt.
#[cfg(feature = "cheat")]
fn late_signer(missed: bool) -> Drive {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Final))]);
    d.run(&mut ask);
    assert!(d.c.owes_repair(3) && d.c.repair(3));
    d.run(&mut dropping(|p, r| missed && p == 1 && matches!(r, Request::PairWith { .. })));
    d
}

#[cfg(feature = "cheat")]
#[test]
fn a_missed_pairing_leaves_key_tags_whole_or_a_repair_due() {
    let d = late_signer(true);
    let due = (0..4).any(|i| d.c.owes_repair(i));
    assert!(due || d.judge(4).is_ok(), "no repair is due, but {:?}", d.judge(4));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_missed_pairing() {
    let d = late_signer(false);
    must(d.judge(4));
}

// A late reply to an earlier request on the same o2.

/// Party 3 is corrupt and reads the links. Party 0's proof on the first view is held back by the network. Party 3
/// then changes o1, and picks its points of the cubes so that o2 is the earlier one. The held reply comes in place of
/// party 0's next proof if late holds. It names the earlier request, so the coordinator must drop it.
fn same_request_on_another_view(late: bool) -> Drive {
    use mldsa::ring::{add, mul, sub};
    use nunatak_stateless::engine::{Window, lagrange};
    use nunatak_stateless::keygen::key::inverse;
    let mut d = Drive::new(&[]);
    let mut held: Option<Vec<u8>> = None;
    let mut target: Vec<u32> = Vec::new();
    let mut seen: [Vec<Vec<u32>>; 4] = Default::default();
    let (mut lists, mut lied, mut rushed, mut came) = (0, false, false, false);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        let q = bare(m).unwrap();
        let trio = |w: &[Window]| w.len() == 3 && w.iter().all(|x| !x.has(2));
        match (p, &q) {
            // Party 2 misses four requests for points on the list, so that the windows leave it out.
            (2, Request::List { windows, .. }) if !windows.is_empty() && lists < 4 => {
                lists += 1;
                Err(Abort::Link)
            }
            (0, Request::Prove { opened, .. }) if held.is_none() => {
                target = opened.clone();
                held = Some(parties[0].answer(m)?);
                Err(Abort::Link)
            }
            (0, Request::Prove { .. }) if late && rushed && !came => {
                came = true;
                parties[0].answer(m)?;
                Ok(held.clone().unwrap())
            }
            (3, Request::List { windows, .. }) if held.is_some() && !lied && trio(windows) => {
                lied = true;
                match Reply::decode_named(&parties[3].answer(m)?)?.1 {
                    Reply::Accept { sig, mut points } => {
                        points[0][0] = add(points[0][0], 1);
                        named(p, m, Reply::Accept { sig, points })
                    }
                    r => named(p, m, r),
                }
            }
            (3, Request::Commit { windows, .. }) if lied && !rushed && trio(windows) => {
                rushed = true;
                match Reply::decode_named(&parties[3].answer(m)?)?.1 {
                    Reply::Commit { sig, mut points } => {
                        for (k, w) in windows.iter().enumerate() {
                            let l = |j: usize| lagrange(&w.parties, j, 0);
                            for i in 0..w.hi - w.lo {
                                let known = add(mul(l(0), seen[0][k][i]), mul(l(1), seen[1][k][i]));
                                points[k][i] = mul(sub(target[w.lo + i], known), inverse(l(3)));
                            }
                        }
                        named(p, m, Reply::Commit { sig, points })
                    }
                    r => named(p, m, r),
                }
            }
            _ => {
                let out = parties[p].answer(m)?;
                if let Reply::Commit { points, .. } = Reply::decode_named(&out)?.1 {
                    seen[p] = points;
                }
                Ok(out)
            }
        }
    };
    let _ = d.settle(3, &mut hook);
    assert!(rushed && came == late);
    d
}

#[test]
fn a_late_proof_on_an_earlier_view_names_no_honest_party() {
    must(same_request_on_another_view(true).judge(3));
}

#[test]
fn twin_no_late_proof_on_an_earlier_view() {
    must(same_request_on_another_view(false).judge(3));
}

// Sets in full under a pair key that a new draw replaced.

/// Party 3 is silent from the final signature on. After the end, party 2 loses its disk and draws anew. In its
/// first repair it misses the request to deal if missed holds. All repairs that are due are then run.
#[cfg(feature = "cheat")]
fn new_draw_after_the_end(missed: bool) -> Result<(), String> {
    let mut d = Drive::new(&[(3, Lie::Silent(Step::Final))]);
    must(d.settle(3, &mut ask));
    redraw(&d.purpose, 2, 1, 5, &mut d.parties);
    assert!(d.c.repair(2));
    d.run(&mut dropping(|p, r| missed && p == 2 && matches!(r, Request::Hellos(_))));
    let out = d.settle(3, &mut ask);
    assert!((0..3).all(|i| !d.c.owes_repair(i)));
    out
}

#[cfg(feature = "cheat")]
#[test]
fn old_sets_do_not_hide_that_a_redrawn_party_lacks_key_tags() {
    must(new_draw_after_the_end(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_missed_dealing() {
    must(new_draw_after_the_end(false));
}

// A mark with no signature of a named coordinator.

/// The first coordinator lists dealers 0 and 1. Parties 1 and 2 accept, party 3 proves dealer 0 false, and the
/// coordinator lists dealers 1 and 2 and shows its one certificate to party 3 alone. Another coordinator takes over.
/// Party 0 read the two accepts of the first list on the links. It shows them with its own as a mark, under the
/// signature of this coordinator's key if there is one, and withholds its commit.
#[cfg(feature = "cheat")]
fn mark_of_a_list_that_fell(signer: Option<usize>) -> Result<(), String> {
    let mut d = Drive::new(&[(0, Lie::FalseDeal(Some(3)))]);
    let mut first_run =
        dropping(|p, r| (p == 0 && matches!(r, Request::List { .. })) || (p != 3 && is_commit(r)));
    d.until(&mut first_run, is_commit);
    assert!(d.c.named()[0] && d.c.counts().lists == 2);
    let (mut first, mut sigs): (Option<Listed>, Signatures) = (None, Vec::new());
    for (p, q, r) in &d.log {
        if let (Request::List { list, .. }, Some(Reply::Accept { sig, .. })) = (q, r)
            && list[0].from == 0
        {
            first = Some(list.clone());
            sigs.push((*p, sig.clone()));
        }
    }
    let first = first.unwrap();
    let lambda = seeds::list_digest(&pi(), &first);
    sigs.push((0, seeds::sign(&secret(0), &ids(), &pi(), 0, b"accept", &lambda).unwrap()));
    let mark = signer.map(|k| (first, certificate(&pi(), &lambda, sigs, k)));
    d.take_over();
    d.parties[0].honest();
    let mut hook = changed(0, |_, r| match r {
        Reply::Marks { .. } => Some(Reply::Marks { mark: mark.clone(), commits: None, last: None }),
        Reply::Commit { points, .. } => Some(Reply::Commit { sig: None, points }),
        r => Some(r),
    });
    d.settle(0, &mut hook)
}

#[cfg(feature = "cheat")]
#[test]
fn a_mark_that_no_named_coordinator_certified_is_not_taken() {
    must(mark_of_a_list_that_fell(Some(COORDINATORS)));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_second_certificate_of_a_named_coordinator_can_stall_a_takeover() {
    assert!(mark_of_a_list_that_fell(Some(0)).is_err());
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_such_mark() {
    must(mark_of_a_list_that_fell(None));
}

// The bound on rounds.

/// Party 0 is silent from the commit on, and honest party 3 sends its hello after this many requests.
#[cfg(feature = "cheat")]
fn late_for(rounds: usize) -> Drive {
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Commit))]);
    let mut missed = 0;
    let mut hook = dropping(|p, _| {
        missed += (p == 3) as usize;
        p == 3 && missed <= rounds
    });
    d.run(&mut hook);
    // The caller still waits for the late party.
    if d.c.resume() {
        d.run(&mut hook);
    }
    drop(hook);
    d
}

#[cfg(feature = "cheat")]
#[test]
fn a_run_goes_on_after_the_bound_on_rounds() {
    must(late_for(195).judge(0));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_late_for_less() {
    must(late_for(150).judge(0));
}

// A coordinator that lacks the replies, beside a party under repair.

/// All finish. Party 3 then loses its writes if lost holds, party 0 falls silent, and a coordinator takes over.
/// Parties 1 and 2, which are f + 1, hold their final state.
#[cfg(feature = "cheat")]
fn take_over_beside_a_loss(lost: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    if lost {
        lose(&d.purpose, 3, &mut d.parties);
    }
    d.parties[0].cheat(Lie::Silent(Step::Hello));
    d.take_over();
    d.settle(0, &mut ask)
}

#[cfg(feature = "cheat")]
#[test]
fn a_new_coordinator_repairs_a_party_that_lost_its_writes() {
    must(take_over_beside_a_loss(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_loss() {
    must(take_over_beside_a_loss(false));
}

// Refusals.

fn refusals_after(count: usize) -> usize {
    let mut d = Drive::new(&[]);
    d.c.requests();
    for _ in 0..count {
        d.c.take(0, Ok(vec![1, 2, 3]));
    }
    d.c.refusals().len()
}

#[test]
fn malformed_messages_are_kept_up_to_a_bound() {
    assert!((1..=1_000).contains(&refusals_after(100_000)));
}

#[test]
fn twin_one_malformed_message() {
    assert_eq!(refusals_after(1), 1);
}

// A late answer on marks.

/// Two coordinators take over in turn. The network holds back the first answers of the honest parties on
/// their marks, which show nothing. If late holds, they come after the second takeover under the names of the
/// present requests, as the answers of parties that write after they reply. By then the key was opened. Party 0,
/// a listed dealer, is silent from then on.
#[cfg(feature = "cheat")]
fn old_marks(late: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    d.take_over();
    let mut held: [Option<Vec<u8>>; 4] = [None, None, None, None];
    d.step(&mut |p, m, parties| {
        held[p] = parties[p].answer(m).ok();
        Err(Abort::Link)
    });
    d.until(&mut ask, is_key);
    d.take_over();
    d.parties[0].cheat(Lie::Silent(Step::Hello));
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match held[p].take() {
        Some(old) if late && p != 0 => renamed(p, m, &old),
        _ => parties[p].answer(m),
    };
    d.settle(0, &mut hook)
}

#[cfg(feature = "cheat")]
#[test]
fn late_answers_on_marks_do_not_stall_an_opened_key() {
    must(old_marks(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_late_answers() {
    must(old_marks(false));
}

// A giver that falls silent.

/// Party 0 signs kd, gives no key tags if silent holds, and answers nothing more. Whether a repair of an
/// honest party still waits for an honest party, itself or a peer, after twenty passes.
fn still_due(silent: bool) -> bool {
    let mut d = Drive::new(&[]);
    let mut signed = false;
    let mut hook = changed(0, |_, r| match r {
        _ if signed => None,
        Reply::Final { sig, given } => {
            signed = true;
            Some(Reply::Final { sig, given: if silent { Vec::new() } else { given } })
        }
        r => Some(r),
    });
    d.run(&mut hook);
    for _ in 0..20 {
        for i in 1..4 {
            if d.c.owes_repair(i) && d.c.repair(i) {
                d.run(&mut hook);
            }
        }
    }
    must(d.judge(0));
    // What stays due waits for the silent party alone, and the caller sees this.
    (1..4).any(|i| d.c.repair_due(i)[1..] != [false; 3])
}

#[test]
fn a_silent_giver_keeps_no_honest_repair_due() {
    assert!(!still_due(true));
}

#[test]
fn twin_a_giver_that_gave() {
    assert!(!still_due(false));
}

// A part that is handed on after the final signature.

/// All finish. Party 3 draws anew and is repaired, and party 1 misses the request to pair. A coordinator takes over.
/// Party 0 is silent from the request of the final signatures on, and party 3 is late until then if late holds, so
/// that parties 1 and 2 are handed its new part after they have signed.
fn new_part_after_the_final_signature(late: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    redraw(&d.purpose, 3, 1, 5, &mut d.parties);
    assert!(d.c.repair(3));
    d.run(&mut dropping(|p, r| p == 1 && matches!(r, Request::PairWith { .. } | Request::Tags { .. })));
    assert!(d.c.owes_repair(3));
    d.take_over();
    let mut finals = false;
    // The parties show no final state, so that part B runs again.
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        finals = finals || matches!(bare(m)?, Request::Final { .. });
        if (p == 3 && late && !finals) || (p == 0 && finals) {
            return Err(Abort::Link);
        }
        match Reply::decode_named(&parties[p].answer(m)?)?.1 {
            Reply::Marks { mark, commits, .. } => named(p, m, Reply::Marks { mark, commits, last: None }),
            r => named(p, m, r),
        }
    };
    d.run(&mut hook);
    assert_eq!([d.c.repair_due(1)[3], d.c.repair_due(2)[3]], [late; 2], "the part of party 3 stays due");
    let out = d.settle(0, &mut hook);
    assert!((1..4).all(|i| !d.c.owes_repair(i)));
    out
}

#[test]
fn a_part_handed_on_after_the_final_signature_stays_due() {
    must(new_part_after_the_final_signature(true));
}

#[test]
fn twin_no_late_party() {
    must(new_part_after_the_final_signature(false));
}

// A loss beside f + 1 final signatures.

/// Party 0 is silent from the final signature on. Parties 1 and 2 sign. Party 3 restarts (0), loses its writes (1) or
/// draws anew (2) as it is asked to sign. The coordinator holds the replies and f + 1 final signatures.
#[cfg(feature = "cheat")]
fn loss_beside_two_finals(loss: u8) -> Result<(), String> {
    let mut d = Drive::new(&[(0, Lie::Silent(Step::Final))]);
    let (purpose, mut once) = (d.purpose.clone(), true);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        if p == 3 && once && matches!(bare(m).unwrap(), Request::Final { .. }) {
            once = false;
            match loss {
                0 => restart(&purpose, 3, parties),
                1 => lose(&purpose, 3, parties),
                _ => redraw(&purpose, 3, 1, 5, parties),
            }
        }
        parties[p].answer(m)
    };
    for _ in 0..60 {
        if !d.step(&mut hook) || d.c.repair(3) {
            break;
        }
    }
    d.settle(0, &mut hook)
}

#[cfg(feature = "cheat")]
#[test]
fn a_repair_starts_on_two_final_signatures() {
    must(loss_beside_two_finals(1));
}

#[cfg(feature = "cheat")]
#[test]
fn a_new_draw_beside_two_final_signatures_is_asked_for_its_hello() {
    must(loss_beside_two_finals(2));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_restart_with_no_loss() {
    must(loss_beside_two_finals(0));
}

// A request that comes late.

/// Party 0 sends a false point of the squares and is caught. The network holds back the first request to commit to
/// party 1, which shows the false o1, and brings it just before the request to prove on the true view if late holds.
#[cfg(feature = "cheat")]
fn old_request_comes_late(late: bool) -> Result<(), String> {
    let mut d = Drive::new(&[(0, Lie::FalsePoint(1))]);
    let (mut held, mut state): (Vec<u8>, usize) = (Vec::new(), 0);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m).unwrap()) {
        (1, Request::Commit { .. }) if state == 0 => {
            (held, state) = (m.to_vec(), 1);
            Err(Abort::Link)
        }
        (1, Request::Prove { windows, .. }) if state == 1 && late && windows.iter().all(|w| !w.has(0)) => {
            state = 2;
            parties[1].answer(&held)?;
            parties[1].answer(m)
        }
        _ => parties[p].answer(m),
    };
    d.settle(0, &mut hook)
}

#[cfg(feature = "cheat")]
#[test]
fn a_late_request_of_an_earlier_view_names_no_honest_party() {
    must(old_request_comes_late(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_late_request() {
    must(old_request_comes_late(false));
}
