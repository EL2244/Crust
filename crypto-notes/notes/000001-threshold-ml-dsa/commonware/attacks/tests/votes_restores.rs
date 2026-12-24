//! A restored disk, a lost journal and a second process under one vote key, on Commonware's Simplex with lists.
//!
//! These events break duty 2 of specs/simplex-lists.md, section 3. The control is the same schedule with a restart on
//! the true disk, or with no second process. Corrupt members run the honest code, from older copies of their own disks
//! or twice. The schedule follows world 2 in proofs/chain-bounds.md, section 4, for one restored member, with two
//! changes. The second copies of the corrupt members start when the network turns, and until then the network keeps
//! finality from the member, so that its newest finalization is old.

#[path = "common-votes/machine.rs"]
mod machine;
#[path = "common-votes/net.rs"]
mod net;
#[path = "common-votes/recover.rs"]
mod recover;

use chain_attacks::played;
use chain_core::{committee::faults, vote::Subject};
use chain_scheme::{Backend, Plain, simplex};
use commonware_consensus::simplex::types::{self, Activity};
use machine::{Fault, Machine, Strike, strike};
use net::{Cast, Net, run};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Start {
    /// The member starts again on its disk as it stands.
    TrueDisk,
    /// It starts on an older copy of its whole disk.
    OlderCopy,
    /// It keeps its newest finalization and has lost its journal.
    NoJournal,
}
use Start::*;

/// What the votes of one member show: whether a pair is evidence, and whether a pair shares a nonce and shows a part of s1.
fn shown<B: Backend>(net: &Net<B>, votes: &[Cast]) -> String {
    let accused = !net.accused(votes, votes).is_empty();
    let mut pairs = votes.iter().enumerate().flat_map(|(i, x)| votes[..i].iter().map(move |y| (x, y)));
    let shared = pairs.any(|(x, y)| recover::parts(&x.signature, &y.signature).iter().any(Option::is_some));
    let evidence = if accused { "evidence against the member" } else { "no evidence" };
    format!("{evidence}, {} shares a nonce", if shared { "a pair" } else { "no pair" })
}

/// Four honest members. The network keeps finality from member 0 for a second, the member starts again, and the
/// network drops all messages to it. The judge reads the votes of member 0 that have reached member 1.
fn second_vote(start: Start, fault: Option<Fault>) -> String {
    run(|context| async move {
        let mut net = Net::<Machine>::new(context, 4, 1).await;
        let rho = net.voters.committee().members()[0].key[..32].try_into().unwrap();
        strike(fault.map(|fault| Strike { rho, fault, attempt: None, runs: u64::MAX }));
        let disks: Vec<_> = (0..4).map(|_| net.disk()).collect();
        for i in 0..4 {
            net.start(0, i, &disks[i]).await;
        }
        net.reach(0, 0, 5).await;
        let copy = net.image(&disks[0]).await;
        net.hold_finality(0, true);
        net.sleep(1000).await;
        net.stop(0, 0).await;
        net.link(0, |_, to| to == 0, false).await;
        net.sleep(200).await;
        let disk = match start {
            TrueDisk => disks[0].clone(),
            OlderCopy => net.restore(&copy).await,
            NoJournal => net.lose_journal(&disks[0]),
        };
        net.start(0, 0, &disk).await;
        net.sleep(2000).await;
        shown(&net, &net.heard(0, 1, 0))
    })
}

/// Four honest members on side 0. On side 1 a second process of member 0 starts on an empty disk, and its votes
/// reach member 1 too.
fn second_vote_by_a_second_process(twice: bool) -> String {
    run(|context| async move {
        let mut net = Net::<Plain>::new(context, 4, 2).await;
        for i in 0..4 {
            let disk = net.disk();
            net.start(0, i, &disk).await;
        }
        net.listen(1, 1).await;
        if twice {
            let disk = net.disk();
            net.start(1, 0, &disk).await;
        }
        net.sleep(2000).await;
        shown(&net, &[net.heard(0, 1, 0), net.heard(1, 1, 0)].concat())
    })
}

#[test]
fn a_member_votes_twice_with_no_cheater() {
    let (once, twice) =
        ("no evidence, no pair shares a nonce", "evidence against the member, no pair shares a nonce");
    played("no cheater, restart on the true disk", &second_vote(TrueDisk, None), once);
    played("no cheater, older copy of the disk", &second_vote(OlderCopy, None), twice);
    played("no cheater, lost journal", &second_vote(NoJournal, None), twice);
    played("no cheater, one process", &second_vote_by_a_second_process(false), once);
    played("no cheater, second process", &second_vote_by_a_second_process(true), twice);
    // The search for a shared nonce finds one where there is one.
    let unbound = second_vote(TrueDisk, Some(Fault::Unbound));
    played("nonces that ignore the message", &unbound, "no evidence, a pair shares a nonce");
}

/// Member 0 is honest, members 1 to f are corrupt, and the last f are cut off while the others go on. Then the
/// network turns: the middle group is cut off, the corrupt members start from copies, and member 0 starts again.
fn fork_after(start: Start, n: usize) -> String {
    run(|context| async move {
        let f = faults(n);
        let (middle, last) = (move |i: usize| f < i && i < n - f, move |i: usize| i >= n - f);
        let mut net = Net::<Plain>::new(context, n, 1).await;
        let disks: Vec<_> = (0..n).map(|_| net.disk()).collect();
        for i in 0..n {
            net.start(0, i, &disks[i]).await;
        }
        net.reach(0, n - 1, 5).await;
        net.hold_finality(0, true);
        net.link(0, |i, j| last(i) != last(j), false).await;
        let mut copies = Vec::new();
        for i in 0..=f {
            copies.push(net.image(&disks[i]).await);
        }
        let above = net.top(0, f + 1) + 5;
        net.reach(0, f + 1, above).await;
        for i in 0..=f {
            net.stop(0, i).await;
        }
        net.link(0, |i, j| middle(i) != middle(j), false).await;
        net.sleep(200).await;
        net.link(0, |i, j| !middle(i) && !middle(j) && last(i) != last(j), true).await;
        net.hold_finality(0, false);
        for i in 0..=f {
            let disk = match (i, start) {
                (0, TrueDisk) => disks[0].clone(),
                (0, NoJournal) => net.lose_journal(&disks[0]),
                _ => net.restore(&copies[i]).await,
            };
            net.start(0, i, &disk).await;
        }
        let before = net.top(0, n - 1);
        net.sleep(15_000).await;
        let (a, b) = (net.finals(0, f + 1), net.finals(0, n - 1));
        match net.fork(&a, &b) {
            Some(_) => "two clients take headers on no common chain",
            None if b.keys().last() > a.keys().last() => "one chain, which goes on",
            None if net.top(0, n - 1) == before => "one chain, which stands still on the second side",
            None => "one chain, and the second side lags",
        }
        .to_string()
    })
}

#[test]
fn one_such_member_beside_f_corrupt_ones_forks_the_chain() {
    let fork = "two clients take headers on no common chain";
    for n in [4, 7] {
        played(&format!("{n} members, true disk"), &fork_after(TrueDisk, n), "one chain, which goes on");
        played(&format!("{n} members, older copy"), &fork_after(OlderCopy, n), fork);
        played(&format!("{n} members, lost journal"), &fork_after(NoJournal, n), fork);
    }
    let still = "one chain, which stands still on the second side";
    played("5 members, older copy", &fork_after(OlderCopy, 5), still);
}

/// The network is split from the launch. The corrupt members run on both sides, and so does member 0 if "twice" is
/// set. Member 1 leads view 1. It is corrupt, or honest and on side 0 alone. The judge counts the members against
/// which the lists of the lowest fork are evidence.
fn split(n: usize, twice: bool, corrupt_leader: bool) -> String {
    run(|context| async move {
        let f = faults(n);
        let corrupt: Vec<usize> = if corrupt_leader { (1..=f).collect() } else { (f + 1..=2 * f).collect() };
        let honest: Vec<usize> = (1..n).filter(|i| !corrupt.contains(i)).collect();
        let (left, right) = honest.split_at(honest.len() - f);
        let mut net = Net::<Plain>::new(context, n, 2).await;
        for (side, group) in [(0, left), (1, right)] {
            let zero = (side == 0 || twice).then_some(0);
            for i in zero.into_iter().chain(corrupt.iter().chain(group).copied()) {
                let disk = net.disk();
                net.start(side, i, &disk).await;
            }
        }
        net.sleep(6000).await;
        let Some((x, y)) = net.fork(&net.finals(0, left[0]), &net.finals(1, right[0])) else {
            let grows = |side, i| if net.top(side, i) > 0 { "grows" } else { "stands still" };
            return format!("no fork, side 0 {} and side 1 {}", grows(0, left[0]), grows(1, right[0]));
        };
        let votes = |x: &net::Final| net.casts(&Subject::Finalize(x.proposal.clone()), &x.list);
        let skips = net.reports(1, right[0]).into_iter().filter_map(|report| match report {
            Activity::Nullification(skip) => Some(net.casts(
                &simplex::subject(&types::Subject::Nullify::<chain_scheme::Digest48> { round: skip.round }),
                skip.certificate.bytes(),
            )),
            _ => None,
        });
        format!(
            "a fork at height {}, views {} and {}; the two lists name {}, the first beside nullifications {}",
            x.header.height.max(y.header.height),
            x.proposal.view,
            y.proposal.view,
            net.accused(&votes(&x), &votes(&y)).len(),
            net.accused(&votes(&x), &skips.flatten().collect::<Vec<_>>()).len()
        )
    })
}

#[test]
fn a_second_process_forks_the_chain_and_two_finalizations_need_not_be_evidence() {
    let none = "no fork, side 0 grows and side 1 stands still";
    let fork = |views: &str, lists: usize, skips: usize| {
        format!(
            "a fork at height 1, views {views}; the two lists name {lists}, the first beside nullifications {skips}"
        )
    };
    played("4 members, one process", &split(4, false, true), none);
    played("4 members, second process, corrupt leader", &split(4, true, true), &fork("1 and 1", 2, 0));
    played("4 members, second process, honest leader", &split(4, true, false), &fork("1 and 2", 0, 2));
    played("7 members, one process", &split(7, false, true), none);
    played("7 members, second process, corrupt leader", &split(7, true, true), &fork("1 and 1", 3, 0));
    played("7 members, second process, honest leader", &split(7, true, false), &fork("1 and 3", 0, 3));
    played("5 members, second process", &split(5, true, true), none);
}
