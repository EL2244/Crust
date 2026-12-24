//! Progress of key generation under an honest coordinator (proofs/stateless-keygen.md, sections 2, 6 and 7). A run of
//! the coordinator stops after 200 rounds, and a play may resume it. The count of 201 includes the call at which the
//! run stops, which sends nothing. A stall is shown with the writes on honest disks.
//! Two marks on one list and one on another last while the corrupt party withholds its commit, since a mark stays and
//! a list needs three commits.
use attacks_stateless::committee::{Answer, Committee, Honest, Insider, reply, step};
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::key::VALUES;
use nunatak_stateless::keygen::seeds::{Certificate, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request, Signatures};

fn is_list(r: &Request) -> bool {
    matches!(r, Request::List { .. })
}

fn is_commit(r: &Request) -> bool {
    matches!(r, Request::Commit { .. })
}

/// The network beside a silent party.
fn without(silent: usize) -> impl FnMut(&mut Committee, usize, &[u8]) -> Answer {
    move |c, p, m| if p == silent { Err(Abort::Link) } else { c.carry(p, m) }
}

/// The corrupt party takes all steps, but gives no commit and shows no mark.
fn withheld(me: &Insider, c: &mut Committee, p: usize, m: &[u8]) -> Answer {
    let answer = c.carry(p, m);
    match reply(&answer) {
        Some(Reply::Commit { points, .. }) if p == me.me => me.says(m, Reply::Commit { sig: None, points }),
        Some(Reply::Marks { .. }) if p == me.me => {
            me.says(m, Reply::Marks { mark: None, commits: None, last: None })
        }
        _ => answer,
    }
}

/// The request for a commit alone.
fn commit(certificate: Option<Box<Certificate>>) -> Request {
    Request::Commit { certificate, opened: vec![0; VALUES], windows: Vec::new() }
}

/// The accepts of two honest parties on a list, with that of the corrupt party.
fn accepts(c: &mut Committee, a: &PartA, list: &Listed, honest: [usize; 2]) -> Signatures {
    let w = window(c, 0, [0, 1, 2]);
    let mut sigs = vec![c.insider().sign_list(b"accept", list)];
    sigs.extend(honest.map(|j| accept(c, j, list, a.items(j), w).expect("an accept").0));
    sigs
}

/// The outcome of a run in which the parties end, with this many rounds.
fn ends(rounds: usize) -> String {
    format!("ends in {rounds} rounds, one key at all honest parties true")
}

/// The outcome of a stall with these marks and no commits written.
fn stalls(marks: &[usize]) -> String {
    format!("no end in 201 rounds, honest marks {marks:?}, commits 0, final states 0")
}

/// The coordinator lies: party 2 marks one list, and parties 0 and 1 open rho and t of another with party 3. The honest
/// parties restart if restart is true. An honest coordinator takes over, and party 3 is silent.
fn after_the_key_was_seen(restart: bool) -> String {
    let mut c = Committee::new("commits on disk", Some(3), true);
    let a = PartA::of(&mut c);
    let other = a.list(&[1, 2]);
    let sigs = accepts(&mut c, &a, &other, [1, 2]);
    assert!(matches!(c.ask(2, &commit(c.certify(&other, &sigs))), Ok(Reply::Commit { sig: Some(_), .. })));
    let run = to_cubes(&mut c, &a, &a.list(&[0, 1]), [0, 1, 3]).expect("the cubes");
    let t = at_zero(&each(&mut c, &[0, 1], |c, p| open_t(c, p, &run.cubes)).expect("t"));
    (0..3).filter(|_| restart).for_each(|i| c.restart(i));
    let mut next = c.taking_over(1);
    let end = next.outcome(&mut c, &mut without(3), 0);
    format!("{end}, on the t that was seen {}", next.coordinator.published().is_some_and(|key| key.t == t))
}

#[test]
fn commits_outlast_a_restart() {
    roomy(|| {
        let end = |rounds| format!("{}, on the t that was seen true", ends(rounds));
        report("a takeover after restarts", &after_the_key_was_seen(true), &end(15));
        report("a takeover with no restart", &after_the_key_was_seen(false), &end(15));
    })
}

/// Party 0 answers each request for marks with this mark, and nothing else.
fn false_mark(c: &mut Committee, next: &mut Honest, mark: Option<(Listed, Box<Certificate>)>) -> String {
    let me = c.insider();
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| match step(m) {
        _ if p != 0 => c.carry(p, m),
        Request::Marks => me.says(m, Reply::Marks { mark: mark.clone(), commits: None, last: None }),
        _ => Err(Abort::Link),
    };
    next.outcome(c, &mut net, 0)
}

/// An honest coordinator lists the corrupt dealer 0, gathers accepts and stops before it shows a certificate. The
/// honest parties restart, and another coordinator takes over. Party 0 read the accepts, and signs them itself.
fn false_mark_after_a_takeover(shown: bool) -> String {
    let mut c = Committee::new("a false mark after a takeover", Some(0), false);
    let mut wire = Wire::default();
    c.first(0).until(&mut c, &mut |c, p, m| wire.carry(c, p, m), is_list);
    (1..4).for_each(|i| c.restart(i));
    let list = wire.list();
    let mark = c.insider().certify(&list, &wire.accepts(&list)).filter(|_| shown).map(|x| (list, x));
    let mut next = c.taking_over(1);
    false_mark(&mut c, &mut next, mark)
}

/// Party 0 gathers accepts by requests of its own, on a list with a second table whose items the coordinator never
/// sees, and then moves these parties to another list. The one coordinator restarts from its disk after the deals.
fn false_mark_after_a_restart(shown: bool) -> String {
    let mut c = Committee::new("a false mark after a restart", Some(0), false);
    let (me, mut a) = (c.insider(), PartA::of(&mut c));
    let mut first = c.first(0);
    first.until(&mut c, &mut Committee::carry, is_list);
    a.dealings[0] = me.deal(&[7; 64], &a.hellos);
    let list = a.list(&[0, 1]);
    let sigs = accepts(&mut c, &a, &list, [1, 2]);
    accepts(&mut c, &a, &a.list(&[1, 2]), [1, 2]);
    let mark = me.certify(&list, &sigs).filter(|_| shown).map(|x| (list, x));
    let mut again = c.restarted(first);
    false_mark(&mut c, &mut again, mark)
}

/// Honest coordinator 1 has shown its list. Party 3 gathers accepts on another list and sends party 0 one request for
/// a commit, under its own key or under that of coordinator 0, which was replaced and lies. It withholds its commit.
/// If the run stalls, coordinator 2 takes over.
fn one_request(named: bool) -> String {
    let mut c = Committee::new("one request for a commit", Some(3), named);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let mut present = c.taking_over(1);
    present.until(&mut c, &mut Committee::carry, is_list);
    let list = a.list(&[2, 3]);
    let sigs = accepts(&mut c, &a, &list, [0, 1]);
    let certificate = if named { c.certify(&list, &sigs) } else { me.certify(&list, &sigs) };
    let _ = c.ask(0, &commit(certificate));
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| withheld(&me, c, p, m);
    let end = present.outcome(&mut c, &mut net, 0);
    match c.judge_one_key() {
        Some(_) => end,
        None => format!("{end}; after a takeover {}", c.taking_over(2).outcome(&mut c, &mut net, 0)),
    }
}

#[test]
fn a_member_makes_a_mark() {
    roomy(|| {
        report("a false mark after a takeover", &false_mark_after_a_takeover(true), &ends(15));
        report("no mark after a takeover", &false_mark_after_a_takeover(false), &ends(15));
        report("a false mark after a restart", &false_mark_after_a_restart(true), &ends(15));
        report("no mark after a restart", &false_mark_after_a_restart(false), &ends(15));
        report("one request under the key of a member", &one_request(false), &ends(12));
    })
}

/// The certificate of an honest coordinator reaches party 0 alone. The coordinator then restarts from its disk, or
/// another one takes over. If late is true, nothing of party 0 arrives until a certificate has gone out again. Party 3
/// withholds its commit.
fn late_mark(restart: bool, late: bool) -> String {
    let mut c = Committee::new("a late mark", Some(3), false);
    let me = c.insider();
    let mut first = c.first(0);
    let mut net = |c: &mut Committee, p, m: &[u8]| {
        if p > 0 && is_commit(&step(m)) { Err(Abort::Link) } else { c.carry(p, m) }
    };
    first.until(&mut c, &mut net, is_commit);
    let mut next = if restart { c.restarted(first) } else { c.taking_over(1) };
    if late {
        let mut net =
            |c: &mut Committee, p, m: &[u8]| if p == 0 { Err(Abort::Link) } else { withheld(&me, c, p, m) };
        next.until(&mut c, &mut net, is_commit);
    }
    next.outcome(&mut c, &mut |c, p, m| withheld(&me, c, p, m), 0)
}

#[test]
fn a_coordinator_writes_its_certificate() {
    roomy(|| {
        report("a restart beside a late mark", &late_mark(true, true), &ends(18));
        report("a restart beside a prompt mark", &late_mark(true, false), &ends(11));
    })
}

/// Coordinator 0 lies and shows parties 0 and 1 certificates on two lists, or on one. An honest coordinator takes over,
/// and party 3 withholds its commit.
fn marks_on(lists: [[usize; 2]; 2]) -> String {
    let mut c = Committee::new("marks on two lists", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    for j in [0, 1] {
        let list = a.list(&lists[j]);
        let sigs = accepts(&mut c, &a, &list, [0, 1]);
        assert!(matches!(c.ask(j, &commit(c.certify(&list, &sigs))), Ok(Reply::Commit { sig: Some(_), .. })));
    }
    c.taking_over(1).outcome(&mut c, &mut |c, p, m| withheld(&me, c, p, m), 0)
}

/// An honest coordinator lists the corrupt dealer 0, and its certificate reaches party 1 alone. The honest parties
/// restart, and party 0 falls silent. The coordinator restarts from its disk, or another one takes over.
fn items_of_a_silent_dealer(restart: bool) -> String {
    let mut c = Committee::new("items of a silent dealer", Some(0), false);
    let mut first = c.first(0);
    let mut net = |c: &mut Committee, p, m: &[u8]| {
        if p != 1 && is_commit(&step(m)) { Err(Abort::Link) } else { c.carry(p, m) }
    };
    first.until(&mut c, &mut net, is_commit);
    (1..4).for_each(|i| c.restart(i));
    let mut next = if restart { c.restarted(first) } else { c.taking_over(1) };
    next.outcome(&mut c, &mut without(0), 0)
}

/// With all rules kept, outside the premises of Theorems 2 and 3.
#[test]
fn stalls_that_the_rules_allow() {
    roomy(|| {
        let twice = format!("{}; after a takeover {}", stalls(&[2, 1]), stalls(&[2, 1]));
        report("one request under the key of a replaced coordinator", &one_request(true), &twice);
        report("a takeover on marks on two lists", &marks_on([[0, 1], [1, 2]]), &stalls(&[2, 1]));
        report("a takeover on marks on one list", &marks_on([[0, 1], [0, 1]]), &ends(11));
        report("a takeover beside a late mark", &late_mark(false, true), &stalls(&[2, 1]));
        report("a takeover beside a prompt mark", &late_mark(false, false), &ends(11));
        report(
            "a takeover with no items of a silent dealer",
            &items_of_a_silent_dealer(false),
            &stalls(&[1]),
        );
        report("a restart with these items", &items_of_a_silent_dealer(true), &ends(15));
    })
}

/// Coordinator 0 reads rho and t with parties 0, 1 and 3, and is replaced. Party 3 falls silent. Before each n-th
/// request to party 1, coordinator 0 sends it another o1.
fn dropped_views(n: usize) -> String {
    let mut c = Committee::new("dropped views", Some(3), true);
    let a = PartA::of(&mut c);
    let run = to_cubes(&mut c, &a, &a.list(&[0, 1]), [0, 1, 3]).expect("the cubes");
    each(&mut c, &[0, 1], |c, p| open_t(c, p, &run.cubes)).expect("t");
    let mut count = 0;
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| {
        count += usize::from(p == 1);
        if p == 1 && count % n == 0 {
            let _ = c.ask(1, &commit(None));
        }
        without(3)(c, p, m)
    };
    c.taking_over(1).outcome(&mut c, &mut net, 3)
}

/// Party 3 falls silent at the proof, so the honest coordinator cuts new windows. If repeat is true, the network
/// hands party 1 the first request for a proof again before each later request.
fn repeated_request(repeat: bool) -> String {
    let mut c = Committee::new("a repeated request", Some(3), false);
    let (mut old, mut quiet): (Option<Vec<u8>>, bool) = (None, false);
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| {
        let prove = matches!(step(m), Request::Prove { .. });
        quiet = quiet || prove;
        if let (1, Some(again)) = (p, &old) {
            let _ = c.answer(1, again);
        }
        if p == 1 && prove && repeat && old.is_none() {
            old = Some(m.to_vec());
        }
        if p == 3 && quiet { Err(Abort::Link) } else { c.carry(p, m) }
    };
    c.first(0).outcome(&mut c, &mut net, 3)
}

/// Party 2 deals late, and party 3 is silent from the list on. The first requests for the list, the commit and the
/// proof to party 1 are late. It restarts once after its proof, and then these requests arrive if arrive is true.
fn late_requests(arrive: bool) -> String {
    let mut c = Committee::new("late requests", Some(3), false);
    let (mut held, mut seen): (Vec<Vec<u8>>, _) = (Vec::new(), [false; 3]);
    let (mut missed, mut proved, mut restarted) = (false, false, false);
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| {
        let kind = match step(m) {
            Request::Start => 4,
            Request::Hellos(_) => 3,
            Request::List { deals, .. } if deals.iter().all(|d| d.0.from != 2) => 0,
            Request::Commit { .. } => 1,
            Request::Prove { .. } => 2,
            _ => 5,
        };
        if (p == 3 && kind != 3 && kind != 4)
            || (p == 2 && kind == 3 && !std::mem::replace(&mut missed, true))
        {
            return Err(Abort::Link);
        }
        if p == 1 && kind < 3 && !std::mem::replace(&mut seen[kind], true) {
            held.push(m.to_vec());
            return Err(Abort::Link);
        }
        if p == 1 && proved && !std::mem::replace(&mut restarted, true) {
            c.restart(1);
            held.iter().filter(|_| arrive).for_each(|late| drop(c.answer(1, late)));
        }
        proved = proved || (p == 1 && kind == 2);
        c.carry(p, m)
    };
    let end = c.first(0).outcome(&mut c, &mut net, 3);
    assert!(restarted && seen == [true; 3]);
    format!("{end}, party 1 holds the part of party 2 {}", c.judge_disk(1).parts[2].is_some())
}

#[test]
fn views_that_drop() {
    roomy(|| {
        report("another o1 before each request", &dropped_views(1), &ends(16));
        report("another o1 before each seventh request", &dropped_views(7), &ends(16));
        report("an old request before each later one", &repeated_request(true), &ends(18));
        report("no old request", &repeated_request(false), &ends(17));
    })
}

#[test]
fn late_requests_hide_a_restart() {
    roomy(|| {
        let paired = format!("{}, party 1 holds the part of party 2 true", ends(18));
        report("late requests after a restart", &late_requests(true), &paired);
        report("the late requests are lost", &late_requests(false), &paired);
    })
}

/// Party 3 sends party 1 another o1 once, just before the request of the honest coordinator for its proof, if moved is
/// true. Party 3 is silent from then on.
fn moved_view(moved: bool) -> String {
    let mut c = Committee::new("a moved view", Some(3), false);
    let (mut coordinator, mut quiet) = (c.first(0), false);
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| {
        if p == 1 && matches!(step(m), Request::Prove { .. }) && !std::mem::replace(&mut quiet, true) && moved
        {
            let _ = c.ask(1, &commit(None));
        }
        if p == 3 && quiet { Err(Abort::Link) } else { c.carry(p, m) }
    };
    let end = coordinator.outcome(&mut c, &mut net, 0);
    let named: Vec<usize> = (0..4).filter(|&i| coordinator.coordinator.named()[i]).collect();
    format!("named {named:?}, {end}")
}

#[test]
fn a_request_names_its_view() {
    roomy(|| {
        report("another o1 before the proof", &moved_view(true), &format!("named [], {}", ends(18)));
        report("no other o1", &moved_view(false), &format!("named [], {}", ends(17)));
    })
}
