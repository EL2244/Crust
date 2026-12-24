//! The all-live signer: repeated bytes, masks, approvals, heads, links and counts in sessions (specs/all-live.md,
//! sections 6 and 7). Honest parties and the honest coordinator run the crate, inside the small hosts of the driver.
#[allow(dead_code)]
#[path = "common/side_all_live.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;

use all_live::{Abort, Group, Pieces, Session};
use attacks_earned::algebra::from_responses;
use attacks_earned::{report, source};
use common::*;
use mldsa::ring;
use std::{cell::Cell, collections::HashMap, rc::Rc};

fn check(case: &str, outcome: String, expected: &str) {
    report(format!("{case}: {outcome}"), &format!("{case}: {expected}"));
}

/// Four cheaters lead up to ten sessions under one request of Commit, and solve each pair of released sums on one
/// attempt. In the controls one honest party draws fresh bytes.
#[test]
fn bytes_that_all_honest_parties_repeat() {
    let d = Dealt::new(Pieces::Narrow, 5, 9, "repeat");
    let (p, cheats) = (Public::read(&d.record), (6..=9).map(|j| (j, d.share(j))).collect::<Vec<_>>());
    let own = sum(&cheats.iter().map(|x| x.1.one()).collect::<Vec<_>>());
    for (name, bytes, count, expected) in [
        ("repeated", Bytes::Repeated, 5, "forgery in session Some(4), pairs of sums tried 1"),
        ("repeated", Bytes::Repeated, 4, "forgery in session None, pairs of sums tried 21"),
        (
            "derived from the request",
            Bytes::FromRequest,
            5,
            "forgery in session Some(3), pairs of sums tried 1",
        ),
        (
            "derived from the request",
            Bytes::FromRequest,
            4,
            "forgery in session None, pairs of sums tried 21",
        ),
    ] {
        let mut hosts = d.hosts(1..=5, b"m");
        hosts[..count].iter_mut().for_each(|x| x.bytes = bytes);
        let (mut seen, mut pairs, mut found): (Vec<Release>, _, _) = (vec![], 0, None);
        for number in 1..=10 {
            // The cheaters change their own cells, so that the same nonces meet other challenges.
            let run = Run::flagged(&p, &mut hosts, b"m", [7; 32], number, None).unwrap();
            let list: Vec<usize> = run.accepted().into_iter().take(2).collect();
            for new in released(&p, &run, &mut hosts, &list, &cheats) {
                for old in seen.iter().filter(|x| x.k == new.k) {
                    pairs += 1;
                    let honest = from_responses(&new.z, &new.c, &old.z, &old.c).unwrap();
                    if found.is_none() && judge::forges(d.public_key(), &sum([&honest, &own])) {
                        found = Some(number);
                    }
                }
                seen.push(new);
            }
            if found.is_some() {
                break;
            }
        }
        let case = format!("bytes {name} at {count} of 5 honest parties, narrow 5 of 9");
        check(&case, format!("forgery in session {found:?}, pairs of sums tried {pairs}"), expected);
    }
}

/// A coordinator with no key asks party 1 alone for two attempts. variants/side-all-live-one-mask.toml takes the
/// number of the attempt out of the masks.
#[test]
fn two_responses_of_one_party() {
    let d = Dealt::new(Pieces::Narrow, 5, 9, "mask");
    let (p, mut hosts) = (Public::read(&d.record), d.hosts([1], b"m"));
    let run = Run::flagged(&p, &mut hosts, b"m", [7; 32], 1, None).unwrap();
    let z = run.respond(&mut hosts, &run.accepted()[..2]).unwrap();
    check(
        "two responses of one party, narrow 5 of 9",
        format!("their difference is short {}", ring::vector_norm(&less(&z[0][0], &z[1][0]), 5) < 400_000),
        "their difference is short false",
    );
}

#[test]
fn empty_strings_approve_the_empty_message() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "empty");
    for (passes, expected) in [(false, 0), (true, 7)] {
        let mut hosts = d.hosts(1..=5, b"");
        for i in 1..=3 {
            hosts[i - 1] = Host::new(d.load(i).unwrap(), Book::new(Filing::Group));
            hosts[i - 1].passes_empty = passes;
        }
        let case = format!(
            "no approval at 3 honest hosts, stock 3 of 5, they call reveal on empty strings {passes}"
        );
        let line = |count| format!("{count} of 12 sessions sign the empty message");
        check(&case, line(signs(&d.record, &mut hosts, b"").0), &line(expected));
    }
}

/// Under all rules. The coordinator combines both attempts that it asks for. In further sessions it asks for three.
#[test]
fn one_session_gives_two_signatures() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "two");
    let (p, mut hosts) = (Public::read(&d.record), d.hosts(1..=5, b"m"));
    let (mut counts, mut three) = ([0; 3], [0; 2]);
    for number in 0..80 {
        let run = Run::flagged(&p, &mut hosts, b"m", source("call", 0, number), number, None).unwrap();
        let all = run.accepted();
        if number < 40 {
            let list = &all[..all.len().min(2)];
            let sums = run.respond(&mut hosts, list).unwrap_or_default();
            let sigs = list.iter().zip(&sums).filter_map(|(&k, z)| run.combine(&p, k, z));
            counts[sigs.filter(|s| harness::stock::verifies(d.public_key(), b"", b"m", s)).count()] += 1;
        } else if all.len() > 2 {
            three[usize::from(run.respond(&mut hosts, &all[..3]).is_some())] += 1;
        }
        hosts.iter_mut().for_each(Host::drop_states);
    }
    let line = |c: [usize; 3], t: [usize; 2]| {
        format!(
            "none in {}, one in {}, two in {} of 40 sessions; lists of three refused {}, answered {}",
            c[0], c[1], c[2], t[0], t[1]
        )
    };
    check(
        "signatures of one approved session, stock 3 of 5",
        line(counts, three),
        &line([17, 15, 8], [6, 0]),
    );
}

/// The crate's session after its Reveal request, with the replies to Commit.
fn revealing(g: &Group, hosts: &mut [Host], number: u64) -> (Session, Vec<u8>, Vec<Vec<u8>>) {
    let call = source("call", 0, number);
    let values = ask(hosts, Host::commit, &call);
    let mut s = Session::committed(g, &call, &values).unwrap();
    let request = s.reveal(g, b"", b"m").unwrap();
    (s, request, values)
}

/// Cheater 2 writes the head of place 3 before false bytes and is first. A listener tests guesses on the same request.
#[test]
fn heads_carry_no_key() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "heads");
    let (g, p, mut hosts) = (Group::read(&d.record).unwrap(), Public::read(&d.record), d.hosts(1..=5, b"m"));
    for (by_link, expected) in [(true, "None"), (false, "Some(Party(3))")] {
        let (mut s, request, _) = revealing(&g, &mut hosts, u64::from(by_link));
        let head = h("reply", &[&p.ssid(&request[32..], b"m"), &le(3), &[1]], 64);
        let replies = ask(&mut hosts, Host::reveal, &request);
        let inbox: Vec<(u16, Vec<u8>)> =
            [(2, [head, vec![0; 48]].concat())].into_iter().chain((1..).zip(replies)).collect();
        let slot = |j| inbox.iter().find(|m| (!by_link || m.0 == j) && s.answers(j, &m.1)).unwrap().1.clone();
        let filed: Vec<Vec<u8>> = (1..=5).map(slot).collect();
        let case = format!(
            "a head written by cheater 2, stock 3 of 5, the place of a reply comes from its link {by_link}"
        );
        check(&case, format!("refusal {:?}", s.revealed(&g, &filed).err()), &format!("refusal {expected}"));
    }
    let request = revealing(&g, &mut hosts, 2).1;
    let fits = |guess: &[u8]| p.ssid(&request[32..], guess)[..32] == request[..32];
    check(
        "a listener tests guesses on a Reveal request",
        format!("the message fits {}, another fits {}", fits(b"m"), fits(b"n")),
        "the message fits true, another fits false",
    );
}

/// variants/side-all-live-short-heads.toml gives the coordinator the form with heads of 32 bytes.
#[test]
fn one_form_of_the_heads() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "forms");
    let (count, refusal) = signs(&d.record, &mut d.hosts(1..=5, b"m"), b"m");
    check(
        "honest sessions, stock 3 of 5",
        format!("signatures {}, refusal {refusal:?}", count > 0),
        "signatures true, refusal None",
    );
}

/// The rest of an honest session, from its Reveal request on.
fn finish(g: &Group, hosts: &mut [Host], mut s: Session, request: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
    let request = s.revealed(g, &ask(hosts, Host::reveal, request))?;
    let Some(request) = s.flagged(g, &ask(hosts, Host::flag, &request))? else { return Ok(None) };
    s.responded(g, &ask(hosts, Host::respond, &request))
}

/// Between Commit and Reveal of each honest session, another coordinator runs the session on the replies that it has
/// seen, or an old Reveal request comes again on the honest link.
#[test]
fn states_that_another_request_uses_up() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "states");
    let (g, p) = (Group::read(&d.record).unwrap(), Public::read(&d.record));
    for (case, other, slip, expected) in [
        ("another coordinator, states found by their link", true, false, (9, 0, vec![])),
        ("another coordinator, states found on any link", true, true, (0, 8, vec![Abort::Nobody])),
        ("an old request, states found by their digest", false, false, (9, 0, vec![])),
        ("an old request, handed to the newest state", false, true, (0, 0, vec![Abort::Nobody])),
    ] {
        let mut hosts = d.hosts(1..=5, b"m");
        let old = revealing(&g, &mut hosts, 99).1;
        hosts
            .iter_mut()
            .for_each(|x| (x.drop_states(), (x.any_link, x.newest) = (other && slip, !other && slip)).0);
        let (mut honest, mut taken, mut refusals) = (0, 0, vec![]);
        for number in 0..12 {
            let (s, request, values) = revealing(&g, &mut hosts, number);
            if other {
                let mut steal = || {
                    let run = Run::flagged(&p, &mut hosts, b"m", [0; 32], 0, Some(&values))?;
                    let k = *run.accepted().first()?;
                    run.combine(&p, k, &run.respond(&mut hosts, &[k])?[0])
                };
                taken +=
                    steal().filter(|s| harness::stock::verifies(d.public_key(), b"", b"m", s)).iter().count();
            } else {
                ask(&mut hosts, Host::reveal, &old);
            }
            match finish(&g, &mut hosts, s, &request) {
                Ok(sig) => honest += sig.iter().count(),
                Err(e) => refusals.push(e),
            }
        }
        refusals.dedup();
        let line = |(honest, taken, refusals): (usize, usize, Vec<Abort>)| {
            format!(
                "the honest coordinator signs in {honest} of 12 sessions, the other in {taken}, refusals {refusals:?}"
            )
        };
        check(&format!("{case}, stock 3 of 5"), line((honest, taken, refusals)), &line(expected));
    }
}

/// The signer under a count (security/attacks.md, one count for each seed), on the deal and the load of this crate.
/// Honest places 1 to 3 count releases under a cap of 4. Cheater 5 wraps its own share again, five times, and hands each
/// changed record to the honest hosts, which load it with their stored parcels and approve under each gid that loads.
/// A host that files by seed refuses a second gid. variants/side-all-live-no-seal.toml drops the other guard, (V8).
#[test]
fn a_changed_digest_and_the_count() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "count");
    let cheats: Vec<_> = (4..=5).map(|j| (j, d.share(j))).collect();
    for by_seed in [true, false] {
        let mut disks: Vec<HashMap<[u8; 64], Rc<Cell<usize>>>> = vec![HashMap::new(); 3];
        let (mut loads, mut releases) = (0, 0);
        for turn in 0..6 {
            let again = d.share(5).wrap(
                &all_live::enrol(&d.seeds[4]),
                &source("coins", 5, turn),
                5,
                &d.record[..HEAD],
            );
            let record = if turn == 0 { d.record.clone() } else { listing(&d.record, 5, &again) };
            let (p, handed) = (Public::read(&record), Dealt { record, ..d.clone() });
            let load = |(i, disk): (usize, &mut HashMap<_, Rc<Cell<usize>>>)| {
                if by_seed && disk.keys().any(|gid| *gid != p.gid) {
                    return None;
                }
                let mut host = Host::new(handed.load(i).ok()?, Book::new(Filing::Group));
                host.left = Some(disk.entry(p.gid).or_insert_with(|| Rc::new(Cell::new(4))).clone());
                host.draw = 100 * turn;
                host.approve(b"m");
                Some(host)
            };
            let Some(mut hosts) = (1..).zip(&mut disks).map(load).collect::<Option<Vec<Host>>>() else {
                continue;
            };
            loads += 1;
            for number in 0..10 {
                let run =
                    Run::flagged(&p, &mut hosts, b"m", source("call", 0, number), number, None).unwrap();
                let list: Vec<usize> = run.accepted().into_iter().take(1).collect();
                let sums = released(&p, &run, &mut hosts, &list, &cheats);
                releases += sums.iter().filter(|x| ring::vector_norm(&x.z, 5) < 600_000).count();
            }
        }
        let case =
            format!("a cap of 4 releases, stock 3 of 5, filed by {}", if by_seed { "seed" } else { "gid" });
        check(
            &case,
            format!("{loads} of 6 records load, {releases} sums released"),
            "1 of 6 records load, 4 sums released",
        );
    }
}
