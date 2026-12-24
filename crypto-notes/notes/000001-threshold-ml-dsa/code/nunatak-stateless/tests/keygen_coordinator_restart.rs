//! What the coordinator does about restarts: whole requests for parties that lost their view, its one certificate,
//! its own disk, commits that another coordinator brought about, and repair on two final signatures. Each play has a
//! twin; tests/drive says when a play ends well.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod drive;

use common::{coordinator_key, restarting, taking_over};
use drive::*;
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::Party;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::Step;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::seeds::{Certificate, Dealing, Item};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::view;

/// The kinds of step that went to a party with the whole transcript and were answered.
fn whole_kinds(d: &Drive, party: usize) -> Vec<u8> {
    let sent = d.log.iter().zip(&d.whole).filter(|(x, w)| **w && x.0 == party && x.2.is_some());
    let mut kinds: Vec<u8> = sent.map(|(x, _)| x.1.encode()[0]).collect();
    kinds.sort();
    kinds.dedup();
    kinds
}

/// The listed parties restart before each request. If cut holds, only the last step of a whole request reaches them.
fn forgetful(
    d: &Drive,
    who: &'static [usize],
    cut: bool,
) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out + use<> {
    let purpose = d.purpose.clone();
    move |p, m, parties| {
        if !who.contains(&p) {
            return parties[p].answer(m);
        }
        restart(&purpose, p, parties);
        if cut && common::kind(m) == 16 {
            return named(p, m, Reply::decode_named(&parties[p].answer(&bare(m)?.encode())?)?.1);
        }
        parties[p].answer(m)
    }
}

#[cfg(feature = "cheat")]
#[test]
fn parties_that_restart_before_each_request_finish_on_whole_requests() {
    for cut in [false, true] {
        let mut d = Drive::new(&[(0, Lie::Silent(Step::Accept))]);
        let mut hook = forgetful(&d, &[1, 2, 3], cut);
        assert_eq!(d.settle(0, &mut hook).is_ok(), !cut, "{}", d.summary());
        if !cut {
            assert_eq!(whole_kinds(&d, 1), vec![4, 5, 6, 8, 9, 10]);
            assert!(d.rounds <= 16, "{}", d.summary());
        }
    }
}

#[test]
fn a_calm_run_sends_no_whole_request() {
    let mut d = Drive::new(&[]);
    d.run(&mut ask);
    assert!(d.whole.iter().all(|w| !w));
}

/// Party 3 says hello one round late, and listed dealer 0 serves it nothing and falls silent, so that
/// holders 1 and 2, who hold no mark yet and restart before each request, must forward.
#[cfg(feature = "cheat")]
#[test]
fn holders_with_no_mark_forward_on_whole_requests() {
    for cut in [false, true] {
        let lies = [(3, Lie::Late(Step::Hello)), (0, Lie::NoServe), (0, Lie::Silent(Step::Accept))];
        let mut d = Drive::new(&lies);
        let mut hook = forgetful(&d, &[1, 2], cut);
        assert_eq!(d.settle(0, &mut hook).is_ok(), !cut, "{}", d.summary());
        assert_eq!(whole_kinds(&d, 1).contains(&3), !cut);
    }
}

/// Party 0's MAC on its proof for party 2 is absent, and party 3 is silent from the ends on, so that party 0 must
/// sign its proof. It restarts before each such request.
#[cfg(feature = "cheat")]
#[test]
fn a_prover_that_restarted_signs_its_proof_on_a_whole_request() {
    for cut in [false, true] {
        let mut d = Drive::new(&[(3, Lie::Silent(Step::Ends))]);
        let mut zero = forgetful(&d, &[0], cut);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)?) {
            (0, Request::SignProof) => zero(p, m, parties),
            _ => match Reply::decode_named(&parties[p].answer(m)?)?.1 {
                Reply::Proof { proof, mut tags } if p == 0 => {
                    tags[2] = [0; 32];
                    named(p, m, Reply::Proof { proof, tags })
                }
                r => named(p, m, r),
            },
        };
        assert_eq!(d.settle(3, &mut hook).is_ok(), !cut, "{}", d.summary());
        assert_eq!(whole_kinds(&d, 0).contains(&7), !cut);
    }
}

/// Party 3 answers only while honest party 1 has a request open, and another sender drops party 1's view before each
/// request to it. If whole requests did not stay, the windows would be cut anew for ever.
#[test]
fn a_party_whose_view_is_dropped_stays_in_the_windows() {
    for drops in [true, false] {
        let mut d = Drive::new(&[]);
        let (mut list, mut open) = (None, false);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let q = bare(m)?;
            if p == 3 && list.is_some() && !open {
                return Err(Abort::Link);
            }
            if let (1, Request::List { .. }) = (p, &q) {
                list = Some(m.to_vec());
            }
            if p == 1 && drops {
                let other = Request::Commit { certificate: None, opened: vec![7; 5635], windows: Vec::new() };
                let _ = parties[1].answer(&other.encode());
            }
            let out = parties[p].answer(m);
            if p == 1 {
                open = out.is_err();
            }
            out
        };
        must(d.settle(3, &mut hook));
        assert!(d.rounds <= 24, "{}", d.summary());
    }
}

/// The certificates in a log.
fn certificates(d: &Drive, into: &mut Vec<Certificate>) {
    for (_, q, _) in &d.log {
        if let Request::Commit { certificate: Some(c), .. } = q
            && !into.contains(c)
        {
            into.push(*c.clone());
        }
    }
}

/// The coordinator restarts after each listed number of rounds, and the honest parties restart with it. The requests
/// of the round before a restart reach party 3 alone.
fn restarts_after(rounds: &[usize], lies: &[(usize, Lie)]) {
    let (mut d, mut shown) = (Drive::new(lies), Vec::new());
    for &r in rounds {
        for _ in 1..r {
            d.step(&mut ask);
        }
        d.step(&mut dropping(|p, _| p != 3));
        certificates(&d, &mut shown);
        d.restart_coordinator();
        for i in 1..4 {
            restart(&d.purpose, i, &mut d.parties);
        }
    }
    let out = d.settle(0, &mut ask);
    assert!(out.is_ok(), "{rounds:?}, {lies:?}: {out:?}");
    certificates(&d, &mut shown);
    assert!(shown.len() <= 1, "{rounds:?}, {lies:?}: {} certificates", shown.len());
}

#[test]
fn a_restart_after_any_round_shows_one_certificate_and_ends() {
    for r in 1..12 {
        restarts_after(&[r], &[]);
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_restart_after_any_round_ends_beside_a_silent_listed_dealer() {
    for r in 1..14 {
        restarts_after(&[r], &[(0, Lie::Silent(Step::Accept)), (0, Lie::NoServe)]);
    }
}

#[cfg(feature = "cheat")]
#[test]
fn two_restarts_end_beside_a_false_dealer() {
    for r in 3..8 {
        restarts_after(&[r, 3], &[(0, Lie::FalseDeal(Some(2)))]);
        restarts_after(&[r, 4], &[(0, Lie::FalseDeal(None))]);
    }
}

/// All accept the list of dealers 0 and 1, party 3 alone is shown the certificate, dealer 0 falls silent for good, and
/// the honest parties restart. Only the items on the coordinator's disk give parties 1 and 2 their bytes again.
#[test]
fn the_disk_keeps_the_items_of_a_dealer_that_fell_silent() {
    for disk in [true, false] {
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|p, r| p != 3 && is_commit(r)), is_commit);
        let quiet = |p: usize, _: &Request| p == 0;
        for i in 1..4 {
            restart(&d.purpose, i, &mut d.parties);
        }
        if disk {
            d.restart_coordinator()
        } else {
            d.take_over()
        }
        assert_eq!(d.settle(0, &mut dropping(quiet)).is_ok(), disk, "{}", d.summary());
    }
}

/// A coordinator that took a list from a mark keeps that certificate across its own restart, and signs none.
#[test]
fn a_certificate_taken_from_a_mark_is_kept_and_shown() {
    let (mut d, mut shown) = (Drive::new(&[]), Vec::new());
    d.until(
        &mut dropping(|p, r| (p == 0 && matches!(r, Request::Hellos(_))) || (p != 3 && is_commit(r))),
        is_commit,
    );
    certificates(&d, &mut shown);
    d.take_over();
    d.step(&mut ask);
    d.step(&mut ask);
    d.restart_coordinator();
    must(d.settle(3, &mut dropping(|p, _| p == 3)));
    certificates(&d, &mut shown);
    assert_eq!((shown.len(), d.c.counts().lists), (1, 1));
}

/// The first coordinator lists dealers 1 and 2 and is replaced. After all have shown the new one no mark, it has
/// parties 1, 2 and 3 mark its list and commit. The new one certifies another list, on which 1 and 2 withhold their
/// commits while party 3 is silent. Gives the play and the first coordinator.
fn marked_behind_the_new_coordinator() -> (Drive, Coordinator) {
    let mut d = Drive::new(&[]);
    let mut without_zero = dropping(|p, r| p == 0 && *r != Request::Start);
    d.until(&mut without_zero, |r| matches!(r, Request::List { .. }));
    let mut other = taking_over(&d.purpose, 1);
    std::mem::swap(&mut d.c, &mut other);
    d.step(&mut ask);
    std::mem::swap(&mut d.c, &mut other);
    d.until(&mut without_zero, |r| matches!(r, Request::Prove { .. }));
    assert!((1..4).all(|i| d.parties[i].disk().marked.is_some()));
    std::mem::swap(&mut d.c, &mut other);
    (d.key, d.log, d.whole) = (1, Vec::new(), Vec::new());
    (d, other)
}

/// Party 3 is silent, and marks are shown only if shown holds.
fn showing_marks(shown: bool) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    move |p, m, parties| match Reply::decode_named(&parties[p].answer(m)?)?.1 {
        _ if p == 3 => Err(Abort::Link),
        Reply::Marks { commits, last, .. } if !shown => {
            named(p, m, Reply::Marks { mark: None, commits, last })
        }
        r => named(p, m, r),
    }
}

/// The new coordinator fails, whether it learns of the marks or not, since party 0 has marked its list. The first one
/// then runs its check and lets one honest party write the commits and open, or none. The new one resumes, and
/// finishes that key.
#[test]
fn commits_that_came_later_are_found_after_a_resume() {
    for (opener, shown) in [(Some(0), false), (Some(1), false), (Some(0), true), (None, false), (None, true)]
    {
        let (mut d, mut first) = marked_behind_the_new_coordinator();
        d.run(&mut showing_marks(shown));
        assert!(d.c.status() == Status::Failed && d.count(1, is_cubes) == 0);
        std::mem::swap(&mut d.c, &mut first);
        for _ in 0..14 {
            d.step(&mut dropping(|p, r| is_cubes(r) && Some(p) != opener));
        }
        let bound: Vec<usize> = (0..4).filter(|&i| d.parties[i].disk().committed.is_some()).collect();
        assert_eq!(bound, Vec::from_iter(opener));
        std::mem::swap(&mut d.c, &mut first);
        assert!(d.c.resume());
        assert_eq!(d.settle(3, &mut showing_marks(shown)).is_ok(), opener.is_some(), "{}", d.summary());
    }
}

/// Prover 0 spoils its MAC for party 2, signs nothing and withholds its commit while party 3 is late, so that the run
/// stands still short of Q commits. The windows are still cut without it.
#[test]
fn asking_for_marks_again_does_not_keep_a_prover_that_does_not_sign() {
    for spoils in [true, false] {
        let mut d = Drive::new(&[]);
        let mut late = 0;
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let q = bare(m)?;
            late += (p == 3 && is_commit(&q)) as usize;
            if (p == 3 && is_commit(&q) && late < 6) || (p == 0 && q == Request::SignProof) {
                return Err(Abort::Link);
            }
            match Reply::decode_named(&parties[p].answer(m)?)?.1 {
                Reply::Commit { points, .. } if p == 0 => named(p, m, Reply::Commit { sig: None, points }),
                Reply::Proof { proof, mut tags } if p == 0 && spoils => {
                    tags[2] = [0; 32];
                    named(p, m, Reply::Proof { proof, tags })
                }
                Reply::Vector { .. } if p == 0 => Err(Abort::Link),
                r => named(p, m, r),
            }
        };
        must(d.settle(0, &mut hook));
        assert!(d.count(1, |r| *r == Request::Marks) > 0 && d.rounds < 40, "{}", d.summary());
    }
}

/// A disk with hellos, items, a list, a certificate, two commits and a forward.
#[cfg(feature = "cheat")]
fn full_disk() -> Drive {
    let mut d = Drive::new(&[(1, Lie::FalseDeal(Some(2))), (3, Lie::Late(Step::Commit))]);
    d.until(&mut ask, is_commit);
    d.step(&mut ask);
    assert!(d.log.iter().any(|x| matches!(x.2, Some(Reply::Forward(_)))));
    d
}

#[cfg(feature = "cheat")]
#[test]
fn a_damaged_or_foreign_disk_is_refused() {
    let d = full_disk();
    assert!(restarting(&d.purpose, 0, &d.disk).is_ok());
    let refused = |disk: &[u8]| restarting(&d.purpose, 0, disk).err() == Some(Abort::Key);
    for at in (0..d.disk.len()).step_by(1009).chain([d.disk.len() - 1]) {
        let mut bad = d.disk.clone();
        bad[at] ^= 4;
        assert!(refused(&bad), "place {at}");
    }
    for n in [0, 1, 131, 132, d.disk.len() - 1] {
        assert!(refused(&d.disk[..n]), "length {n}");
    }
    let mut other = d.purpose.clone();
    other.task.push(1);
    assert!(restarting(&other, 0, &d.disk).err() == Some(Abort::Key));
    assert!(restarting(&d.purpose, 1, &d.disk).err() == Some(Abort::Key), "another coordinator's disk");
}

/// The digest that ends a disk of coordinator 0.
fn sealing(body: &[u8]) -> [u8; 64] {
    let key = coordinator_key(0).0;
    view(b"coordinator-disk", &[&(key.len() as u64).to_le_bytes()[..], &key, body].concat())
}

#[cfg(feature = "cheat")]
#[test]
fn each_stored_value_is_tested_again_behind_the_digest() {
    let d = full_disk();
    let end = d.disk.len() - 64;
    let taken = |mut disk: Vec<u8>| {
        let end = disk.len() - 64;
        let digest = sealing(&disk[..end]);
        disk[end..].copy_from_slice(&digest);
        restarting(&d.purpose, 0, &disk).is_ok()
    };
    assert!(taken(d.disk.clone()));
    for at in (0..end).step_by(499).chain([0, 4, 68, end - 1]) {
        let mut bad = d.disk.clone();
        bad[at] ^= 2;
        assert!(!taken(bad), "place {at}");
    }
    let mut longer = d.disk.clone();
    longer.insert(end, 0);
    assert!(!taken(longer));
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_hello_is_refused_beside_a_stored_list_with_no_item_under_it() {
    let d = full_disk();
    let count = |at: usize| d.disk[at] as usize;
    // Past the hellos, the list, the certificate and the commits.
    let mut at = 68 + 4 * (1 + 8015) + 2;
    for _ in 0..count(at - 1) {
        at += 194 + 1 + 64 * count(at + 194) + 3309;
    }
    at += 2 + 3310 * count(at + 1) + 1952 + 3309;
    at += 1 + 3310 * count(at);
    let taken = |mut disk: Vec<u8>| {
        disk.extend([0; 4 + 16]);
        disk.extend(sealing(&disk));
        restarting(&d.purpose, 0, &disk).is_ok()
    };
    let mut bare = d.disk[..at].to_vec();
    assert!(taken(bare.clone()));
    bare[68 + 8015] ^= 1;
    assert!(!taken(bare));
}

/// Parties 0 and 3 alone sign the key, and a coordinator takes over. Party 3 shows its final state if shows holds, and
/// is silent after.
#[test]
fn two_final_signatures_repair_the_others_with_no_second_run() {
    let mut calm = Drive::new(&[]);
    calm.run(&mut ask);
    let pk = Keys::decode(&calm.parties[1].stored().unwrap()).unwrap().pk.clone();
    for shows in [true, false] {
        let mut d = Drive::new(&[]);
        let is_final = |r: &Request| matches!(r, Request::Final { .. });
        d.until(&mut dropping(|p, r| (p == 1 || p == 2) && is_final(r)), is_final);
        d.take_over();
        let mut hook = dropping(|p, r| p == 3 && !(shows && *r == Request::Marks));
        assert!(d.c.published().is_none());
        d.step(&mut hook);
        d.step(&mut hook);
        let early = d.c.published();
        assert_eq!(early.as_ref().and_then(|x| x.proved(&d.purpose)), shows.then(|| pk.clone()));
        assert!(early.and_then(|x| x.ready(&d.purpose)).is_none());
        must(d.settle(3, &mut hook));
        assert_eq!(d.count(1, is_commit) == 0, shows);
        assert_eq!(d.c.published().unwrap().ready(&d.purpose), Some(pk.clone()));
    }
}

/// Party 0 withholds its final signature, and party 3 missed the opening of t, so that only a repair or its steps
/// bring the third signature.
#[cfg(feature = "cheat")]
#[test]
fn a_party_that_fell_behind_is_repaired_once_two_have_signed() {
    for behind in [true, false] {
        let mut d = Drive::new(&[(0, Lie::Silent(Step::Final))]);
        must(d.settle(0, &mut dropping(|p, r| behind && p == 3 && is_key(r))));
        assert_eq!(d.count(3, |r| matches!(r, Request::Repair { .. })) > 0, behind);
    }
}

/// Listed dealer 0 deals false bytes to late party 2 and another table to party 3, and forwards true bytes to party 3.
/// Once the certificate is on disk, the coordinator and party 3 restart. Dealer 0 then deals to party 3 under its listed
/// table what lie makes of the true item and the item of the forward, and falls silent. Only this forward holds the
/// dealer's bytes for the set without party 1.
#[cfg(feature = "cheat")]
fn a_deal_after_a_true_forward(lie: fn(Item, Item) -> Item) -> (Result<(), String>, bool) {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Hello)), (0, Lie::FalseDeal(Some(2)))]);
    let mut forwarded = None;
    let mut before = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)?) {
        (0, Request::Hellos(h)) if h.len() == 4 => {
            named(p, m, Reply::Deal(Dealing::make(0, 0, &[9; 64], &secret(0), &ids(), &pi(), &h[3..])?))
        }
        (2, q) if !matches!(q, Request::Start | Request::Hellos(_)) => Err(Abort::Link),
        (3, q) if is_commit(&q) => Err(Abort::Link),
        _ => {
            let reply = Reply::decode_named(&parties[p].answer(m)?)?.1;
            if let (0, Reply::Forward(f)) = (p, &reply) {
                forwarded = Some(f.item.clone());
            }
            named(p, m, reply)
        }
    };
    d.until(&mut before, is_commit);
    let forwarded = forwarded.expect("a forward");
    d.restart_coordinator();
    restart(&d.purpose, 3, &mut d.parties);
    let mut after = changed(0, |_, r| match r {
        Reply::Deal(mut deal) => {
            let at = deal.item_for(3)?;
            deal.items[at] = lie(deal.items[at].clone(), forwarded.clone());
            deal.resign(&secret(0), &ids(), &pi()).ok()?;
            Some(Reply::Deal(deal))
        }
        Reply::Marks { .. } | Reply::Hello(_) => Some(r),
        _ => None,
    });
    let out = d.settle(0, &mut after);
    (out, d.log.iter().any(|x| x.0 == 3 && matches!(x.2, Some(Reply::Complaint(_)))))
}

#[cfg(feature = "cheat")]
#[test]
fn a_complaint_on_a_deal_keeps_a_true_forward() {
    let (out, complained) = a_deal_after_a_true_forward(|mut dealt, _| {
        dealt.masked[0] ^= 1;
        dealt
    });
    must(out);
    assert!(complained);
}

/// A deal and this forward both have 96 bytes, so the dealer can sign one item as both.
#[cfg(feature = "cheat")]
#[test]
fn a_complaint_on_a_deal_keeps_a_true_forward_with_the_same_item() {
    let (out, complained) = a_deal_after_a_true_forward(|_, forwarded| forwarded);
    must(out);
    assert!(complained);
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_true_deal_after_a_true_forward() {
    let (out, complained) = a_deal_after_a_true_forward(|dealt, _| dealt);
    must(out);
    assert!(!complained);
}

/// Listed dealer 0 deals another table to late party 3. As its forward it signs the masked bytes of the forward of
/// party 1 (copy 1), also its ciphertext (copy 2), or its own bytes (copy 0). Only the hash of the key then tells the
/// two items apart, and party 3 needs that of party 1.
#[cfg(feature = "cheat")]
#[test]
fn a_complaint_on_a_copied_forward_keeps_the_forward_of_the_honest_holder() {
    for copy in 0..3 {
        let mut d = Drive::new(&[(3, Lie::Late(Step::Hello))]);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)?) {
            (0, Request::Hellos(h)) if h.len() == 4 => {
                named(p, m, Reply::Deal(Dealing::make(0, 0, &[9; 64], &secret(0), &ids(), &pi(), &h[3..])?))
            }
            (0, Request::Forward { .. }) if copy > 0 => {
                let mut forward = |i: usize| match Reply::decode_named(&parties[i].answer(m)?)?.1 {
                    Reply::Forward(f) => Ok(f),
                    _ => Err(Abort::Link),
                };
                let (mut own, other) = (forward(0)?, forward(1)?);
                own.item.masked = other.item.masked;
                if copy == 2 {
                    own.item.ct = other.item.ct;
                }
                own.resign(&secret(0), &ids(), &pi())?;
                named(p, m, Reply::Forward(own))
            }
            _ => parties[p].answer(m),
        };
        must(d.settle(0, &mut hook));
        assert_eq!(d.c.named()[0], copy > 0, "copy {copy}");
    }
}
