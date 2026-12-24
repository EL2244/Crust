//! Two lists for one purpose (proofs/stateless-keygen.md, sections 6 and 7): marks, commits, restarts, copies and draws.
use attacks_stateless::committee::Committee;
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use nunatak_stateless::engine::interpolate;
use nunatak_stateless::keygen::key::{self, VALUES};
use nunatak_stateless::keygen::seeds::{self, Bytes, Certificate, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request};

/// How the two requests for a commit reach party 1.
#[derive(Clone, Copy)]
enum Commits {
    InTurn,
    AroundARestart,
    InARace,
}

/// A list up to the ends of its check, with the commits that come beside an earlier one of party 1, and the proofs.
fn to_ends(
    c: &mut Committee,
    a: &PartA,
    list: &Listed,
    certificate: &Option<Box<Certificate>>,
    who: [usize; 3],
    earlier: Option<Vec<u8>>,
) -> Result<(Opened, Vec<Proved>), Refused> {
    let (_, o1) = squares(c, a, list, who)?;
    let (mut commits, o2) = cubes(c, certificate, &o1, who)?;
    if let Some(sig) = earlier.filter(|_| commits.iter().all(|x| x.0 != 1)) {
        commits.push((1, sig));
    }
    let proved = proofs(c, &o2, who)?;
    let ends = ends(c, &proved, who)?;
    Ok((Opened { list: list.clone(), replies: [o1, o2], commits, ends, cubes: Vec::new() }, proved))
}

/// Two lists up to step 9, with the processes that took each.
struct Both {
    c: Committee,
    a: PartA,
    who: [[usize; 3]; 2],
    runs: [(Opened, Vec<Proved>); 2],
    commits_of_one: usize,
}

/// Party 3 is corrupt and the coordinator certifies two lists. Party 1 is asked to commit to both. All proofs and ends
/// of both lists are in before any party is bound.
fn both(how: Commits) -> Result<Both, Refused> {
    let mut c = Committee::new("two lists at once", Some(3), true);
    let a = PartA::of(&mut c);
    let (lists, who) = ([a.list(&[0, 1]), a.list(&[1, 2])], [[0, 1, 3], [1, 2, c.another_insider()]]);
    let (mut certificates, mut requests) = (Vec::new(), Vec::new());
    for k in [0, 1] {
        let (accepts, opened) = squares(&mut c, &a, &lists[k], who[k])?;
        certificates.push(c.certify(&lists[k], &accepts));
        let commit = Request::Commit { certificate: certificates[k].clone(), opened, windows: Vec::new() };
        requests.push(Request::Whole(vec![listing(&lists[k], a.items(1), Vec::new()), commit]));
    }
    let replies = match how {
        Commits::InTurn => [c.ask(1, &requests[0]), c.ask(1, &requests[1])],
        Commits::AroundARestart => c.two_requests(1, [&requests[0], &requests[1]], false),
        Commits::InARace => c.two_requests(1, [&requests[0], &requests[1]], true),
    };
    let [one, two] = replies.map(|r| if let Ok(Reply::Commit { sig, .. }) = r { sig } else { None });
    let commits_of_one = usize::from(one.is_some()) + usize::from(two.is_some());
    let second = to_ends(&mut c, &a, &lists[1], &certificates[1], who[1], two)?;
    let first = to_ends(&mut c, &a, &lists[0], &certificates[0], who[0], one)?;
    Ok(Both { c, a, who, runs: [first, second], commits_of_one })
}

/// Parties 0 and 1 open rho and t of the first list, and party 0 signs. Party 2 is asked for step 9 on the second
/// list. If it opens, party 1 is led through this list too, since t needs the MACs of two other parties.
fn split(how: Commits) -> Result<String, Refused> {
    let Both { mut c, a, who, runs: [(mut first, _), (second, _)], commits_of_one } = both(how)?;
    first.cubes = each(&mut c, &who[0], |c, p| open_cubes(c, p, &first.commits, &first.ends))?;
    let end = to_finals(&mut c, &first, &who[0], &[0, 3])?;
    let other =
        each(&mut c, &who[1][1..], |c, p| open_cubes(c, p, &second.commits, &second.ends)).map(|cubes| {
            assert!(key::rho_of(&at_zero(&cubes)[VALUES..]) != end.published(&c).rho);
            let t = to_ends(&mut c, &a, &second.list, &None, who[1], None).and_then(|(again, _)| {
                let cubes = each(&mut c, &who[1], |c, p| open_cubes(c, p, &second.commits, &again.ends))?;
                each(&mut c, &who[1], |c, p| open_t(c, p, &cubes)).map(|_| "a second t".to_string())
            });
            format!("a second rho, then {}", outcome(t))
        });
    let repaired = matches!(c.ask(2, &end.repair(a.items(2), Vec::new())), Ok(Reply::Final { .. }));
    Ok(format!(
        "commits of party 1: {commits_of_one}; {}; party 2 takes its repair {repaired}",
        outcome(other)
    ))
}

/// The t of a list, from the purpose seeds of its dealers.
fn judge_t(c: &Committee, list: &Listed) -> Vec<u32> {
    let mut bytes = Bytes::default();
    for (i, l) in list.iter().flat_map(|h| (0..4).map(|l| (h.from, l))) {
        bytes.put(i, l, &seeds::contribution(&c.judge_disk(i).sigma, l));
    }
    let (first, zero) = (kd0(c, list), vec![0; VALUES]);
    let all = all_seeds(&first, list, &bytes);
    let v = all.iter().fold(zero, |sum, seed| plus(&sum, &stream(seed, &first, b"rho")));
    key::t_of(&key::rho_of(&v[..20]), &key_of_seeds(&first, &all).expect("a key")).expect("a matrix")
}

/// After a race on the mark, two whole requests up to step 10, one on each list, meet the disk of party 1. Each point
/// of t that it sends gives a t beside the point of party 3.
fn race_on_step_nine(race: bool) -> Result<String, Refused> {
    let Both { mut c, a, who, runs, .. } = both(Commits::InARace)?;
    let (mut requests, mut own) = (Vec::new(), Vec::new());
    for (who, (run, proved)) in who.iter().zip(&runs) {
        let others: Vec<usize> = who.iter().copied().filter(|&p| p != 1).collect();
        let cubes = each(&mut c, &others, |c, p| open_cubes(c, p, &run.commits, &run.ends))?;
        let ([o1, o2], o3, (vector, tags)) = (run.replies.clone(), at_zero(&cubes), shown(1, &cubes));
        let first = kd0(&c, &run.list);
        let held = seeds::set_seeds(&first, &run.list, 3, &c.insider().bytes(&run.list, &a.items(3), &[]));
        let share = key::squares(&held, 3, &key::first_view(&first, 0));
        let s =
            key::key_from(&key::factors(&o3[..VALUES]).expect("factors"), &share.x, &plus(&share.mask, &o1));
        own.push(key::t_of(&key::rho_of(&o3[VALUES..]), &s).expect("a matrix"));
        requests.push(Request::Whole(vec![
            listing(&run.list, a.items(1), Vec::new()),
            Request::Commit { certificate: None, opened: o1, windows: Vec::new() },
            Request::Prove { opened: o2, windows: vec![window(&c, 0, *who), window(&c, 1, *who)] },
            ends_of(1, proved),
            step_nine(1, &run.commits, &run.ends),
            Request::Key { vector, tags },
        ]));
    }
    let replies = c.two_requests(1, [&requests[0], &requests[1]], race);
    let read = |k: &usize| match &replies[*k] {
        Ok(Reply::Vector { values, .. }) => {
            interpolate(&[1, 3], &[values, &own[*k]], 0) == judge_t(&c, &runs[*k].0.list)
        }
        _ => false,
    };
    Ok(format!("true values of t {}", (0..2).filter(read).count()))
}

/// Party 3 is corrupt and the coordinator lies. Parties 0 and 1 end on one list, and party 1 then loses its writes and
/// notes the loss, as the rule on repair allows once final signatures exist. Parties 1 and 2 are led through another
/// list. If early is true, parties 1 and 2 committed to this list at the start, and party 1 restarted.
fn after_a_loss(early: bool) -> Result<String, Refused> {
    let mut c = Committee::new("two lists and a loss", Some(3), true);
    let a = PartA::of(&mut c);
    let (image, list, who) = (c.image(1), a.list(&[1, 2]), [1, 2, c.another_insider()]);
    let (accepts, o1) = squares(&mut c, &a, &list, who)?;
    let (certificate, mut commits) = (c.certify(&list, &accepts), Vec::new());
    if early {
        commits = cubes(&mut c, &certificate, &o1, who)?.0;
        c.restart(1);
    }
    let first = run(&mut c, &a, &a.list(&[0, 1]), [0, 1, 3])?;
    c.put_back(1, &image, true);
    let (mut second, _) = to_ends(&mut c, &a, &list, &certificate, who, None)?;
    if early {
        second.commits = commits;
    }
    second.cubes = each(&mut c, &who, |c, p| open_cubes(c, p, &second.commits, &second.ends))?;
    let second = to_end(&mut c, &second, &who)?;
    Ok(two_keys(&c, &first, &second))
}

/// The final signatures on two keys.
fn two_keys(c: &Committee, first: &Ended, second: &Ended) -> String {
    assert!(first.replies[3] != second.replies[3]);
    let signers = |e: &Ended| e.finals.iter().map(|x| x.0).collect::<Vec<usize>>();
    let proved = [first, second].iter().filter(|e| e.published(c).proved(&c.purpose).is_some()).count();
    let ready = [first, second].iter().filter(|e| e.ready(c).is_some()).count();
    let (one, two) = (signers(first), signers(second));
    format!(
        "two values of t, final signatures of {one:?} and of {two:?}, keys proved {proved}, ready {ready}"
    )
}

/// What happens to party 1 between the two lists. With no final state, it sends its point of t on the first list and
/// is not asked to sign.
#[derive(Clone, Copy, PartialEq)]
enum Between {
    Nothing,
    NoFinalState,
    Restart,
    Copy,
    OlderImage { reported: bool },
}

/// Party 3 is corrupt and the coordinator lies. Parties 0 and 1 end on one list. Place 1 and party 2 are then led
/// through another list. The image of the disk of party 1 dates from before its mark.
fn in_turn(event: Between) -> Result<String, Refused> {
    let mut c = Committee::new("two lists in turn", Some(3), true);
    let a = PartA::of(&mut c);
    let image = c.image(1);
    let first = match event {
        Between::NoFinalState => {
            let opened = to_cubes(&mut c, &a, &a.list(&[0, 1]), [0, 1, 3])?;
            to_finals(&mut c, &opened, &[0, 1, 3], &[0, 3])?
        }
        _ => run(&mut c, &a, &a.list(&[0, 1]), [0, 1, 3])?,
    };
    let mut who = [1, 2, c.another_insider()];
    match event {
        Between::Nothing | Between::NoFinalState => {}
        Between::Restart => c.restart(1),
        Between::Copy => who[0] = c.copy(&image),
        Between::OlderImage { reported } => c.put_back(1, &image, reported),
    }
    let second = run(&mut c, &a, &a.list(&[1, 2]), who)?;
    let mut out = two_keys(&c, &first, &second);
    if event == Between::Copy {
        let sign = |group| c.sign(group, b"one message").is_some();
        out +=
            &format!(", both groups sign one message, each under its key {}", sign([0, 1, 3]) && sign(who));
    }
    Ok(out)
}

const ONE_LIST: &str =
    "commits of party 1: 1; party 2 answers Cubes with Order; party 2 takes its repair true";
const BOUND: &str = "party 1 answers List with Marks";

#[test]
fn two_lists() {
    roomy(|| {
        report("two lists at once", &outcome(split(Commits::InTurn)), ONE_LIST);
        report("two lists in turn", &outcome(in_turn(Between::NoFinalState)), BOUND);
    })
}

#[test]
fn two_lists_and_a_restart() {
    roomy(|| {
        report("at once, a restart between the commits", &outcome(split(Commits::AroundARestart)), ONE_LIST);
        report("at once, no restart", &outcome(split(Commits::InTurn)), ONE_LIST);
        report("in turn, a restart between the lists", &outcome(in_turn(Between::Restart)), BOUND);
        report("in turn, no restart", &outcome(in_turn(Between::Nothing)), BOUND);
    })
}

/// The crate bars a party that noted a loss from part B. Two variants let it take steps 7, 9 and 10 in both runs, as
/// the design does.
#[test]
fn two_lists_and_a_loss() {
    roomy(|| {
        report(
            "a noted loss between the lists",
            &outcome(after_a_loss(false)),
            "party 1 answers List with Order",
        );
        report(
            "the same after early commits",
            &outcome(after_a_loss(true)),
            "party 0 answers Cubes with Order",
        );
    })
}

/// With all rules kept, outside the model: a test and its write that are not one step.
#[test]
fn a_race_on_the_mark() {
    roomy(|| {
        let two = "commits of party 1: 2; a second rho, then party 1 answers List with Marks; \
                   party 2 takes its repair false";
        report("both requests read the disk before a write", &outcome(split(Commits::InARace)), two);
        report("the second reads the write of the first", &outcome(split(Commits::AroundARestart)), ONE_LIST);
        report("a second race, on step 9", &outcome(race_on_step_nine(true)), "true values of t 2");
        report("step 9 in turn", &outcome(race_on_step_nine(false)), "true values of t 1");
    })
}

/// With all rules kept, outside the premise on disks.
#[test]
fn copies_of_a_disk() {
    roomy(|| {
        let older = "two values of t, final signatures of [0, 1, 3] and of [1, 2, 3], keys proved 2, ready 2";
        let copy = format!("{older}, both groups sign one message, each under its key true");
        report("a copy from before the mark", &outcome(in_turn(Between::Copy)), &copy);
        let image = |reported| outcome(in_turn(Between::OlderImage { reported }));
        report("an older image, not reported", &image(false), older);
        report("an older image, reported", &image(true), "party 1 answers List with Order");
    })
}

/// All parties and both coordinators are honest. After the end all parties draw anew under this number.
fn used_twice(number: u8) -> String {
    let mut c = Committee::new("a purpose used twice", None, false);
    c.first(0).settle(&mut c, &mut Committee::carry, 0);
    let first = c.judge_one_key().expect("a key");
    (0..4).for_each(|i| c.draw(i, number));
    let end = c.first(1).outcome(&mut c, &mut Committee::carry, 0);
    format!("{end}, a second key {}", c.judge_one_key().is_some_and(|key| key != first))
}

#[test]
fn a_purpose_used_twice() {
    roomy(|| {
        let two = "ends in 10 rounds, one key at all honest parties true, a second key true";
        let none = "no end in 201 rounds, honest marks [], commits 0, final states 0, a second key false";
        report("draw numbers start again", &used_twice(0), two);
        report("draw numbers rise", &used_twice(1), none);
    })
}

/// After the end a copy of party 1 takes its link, draws anew if draws is true, and is repaired. The running party
/// then takes the link back and draws under the number 1, then under 2, and each time a new coordinator repairs it.
/// After each repair both processes try to sign with parties 0 and 2.
fn copy_on_the_link(draws: bool) -> String {
    let mut c = Committee::new("a copy draws anew", None, false);
    let mut coordinator = c.first(0);
    coordinator.settle(&mut c, &mut Committee::carry, 0);
    let copy = c.copy(&c.image(1));
    if draws {
        c.draw(copy, 1);
    }
    let signers = |c: &Committee| {
        assert!(c.judge_keys(1).is_some() && c.judge_keys(copy).is_some());
        let signs = |p: usize| c.sign([0, p, 2], b"a message").is_some();
        format!("running {} copy {}", signs(1), signs(copy))
    };
    c.links[1] = copy;
    coordinator.repair(&mut c, &mut Committee::carry, 1);
    c.links[1] = 1;
    let mut out = vec![signers(&c)];
    for number in [1, 2] {
        c.draw(1, number);
        c.taking_over(number.into()).settle(&mut c, &mut Committee::carry, 0);
        out.push(format!("draw {number}: {}", signers(&c)));
    }
    out.join(", ")
}

#[test]
fn a_copy_takes_the_pair_keys() {
    roomy(|| {
        let taken =
            "running false copy true, draw 1: running false copy true, draw 2: running true copy false";
        let kept = "running true copy true, draw 1: running true copy false, draw 2: running true copy false";
        report("the copy draws anew", &copy_on_the_link(true), taken);
        report("the copy keeps its seed", &copy_on_the_link(false), kept);
    })
}
