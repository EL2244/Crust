//! Set-ups under the watch on all freed blocks, for this crate and glaze-lasting-samples. The root of a test names what
//! differs: form, labels, a count and what else a party shows. The plain engine sends fresh shares in the clear.
use crate::public::{ALL, by, findings, open};
use glaze::draw::Draw;
use glaze_lasting::error::Abort::{self, Engine};
use glaze_lasting::lanes::Prefix;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::setup::shape::Shape;
use glaze_lasting::setup::{Allowed, Coordinator, DESIGN, Party, Request, Step, links};
use glaze_lasting::trees::Names;
use glaze_lasting::zq::Zq;
use harness::seed::fixed;
use moulin_mpc::channel::Channel;
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort::{Claim, Echo, JointKey, MacCheck, Openings, OwnEntry};
use moulin_mpc::task::Task;
use moulin_mpc::toss::Tosses;
use moulin_mpc::wire::read_long;
use std::ops::Range;

type End = (usize, Option<Abort>);

/// The public values that party 0 shares with one partner or none: names, and the weights of its drawn sharings.
fn named(shape: &Shape, sid: &[u8; 64]) {
    for [a, b] in (1..shape.parties).flat_map(|j| [[0, j], [j, 0]]) {
        let name = links::pair_name(sid, a, b);
        open(&[Prefix::new("glaze-lasting/base", &[&name])]);
        for run in [1, 2] {
            let fields: [&[u8]; 2] = [&name, &[a as u8, b as u8, run]];
            open(&["leaf", "bits", "out"].map(|x| Prefix::new(&format!("glaze-lasting/run-{x}"), &fields)));
            open(&[Names::new(&name, a, b, run)]);
            open(&[fields.concat(), vec![0; 16]].concat());
        }
        crate::names(sid, a, b);
    }
    let (near, far): (Vec<_>, Vec<_>) = (0..shape.parties).partition(|&j| j > 0 && shape.near(0, j));
    let points =
        Vec::from_iter([0].into_iter().chain(near.iter().map(|j| j + 1)).map(|x| Zq::from_u64(x as u64)));
    let weight = |x: Zq, k: Zq| {
        points.iter().filter(|&&m| m != k).fold(Zq::ONE, |w, &m| w * (x - m) * (k - m).inverse())
    };
    let at = |&j: &usize| Vec::from_iter(points.iter().map(|&k| weight(Zq::from_u64(j as u64 + 1), k)));
    open(&Vec::from_iter(far.iter().flat_map(at).chain([Zq::ZERO])));
}

/// The commitments of party 0 to its last two pieces, which it forms in round 1 and lists in round 10.
fn committed(own: &[u8; 32], task: &[u8], sid: &[u8; 64]) -> Vec<u8> {
    let (mut parts, read) = ([0; 128], Task::read(DESIGN, task).expect("a task"));
    Draw::new(crate::START, &[own, &[0], task, &[0; 8], &fixed::<64>("fresh", 0)]).fill(&mut parts);
    let mut coins = Coins::new(&parts[..64], parts[64..].try_into().expect("64 bytes"));
    let mut channel = Channel::coordinator(read, 0, None);
    channel.sid = *sid;
    coins.derive(sid);
    Tosses::new(4, 2).draw(&channel, &coins).expect("commitments")
}

/// Changes a bit of the first message on a link to party 0, and seals it again. A length may stand before it.
fn reseal(
    members: &[Member],
    names: [&[u8; 64]; 2],
    round: usize,
    size: [usize; 2],
    eighths: usize,
    reply: &mut [u8],
) {
    let ([from, size], all) = (size, Vec::from_iter(0..members.len()));
    let [own, far] = [0, from].map(|i| Pairs::new(&members[i], &all));
    let more = u16::from_le_bytes([reply[0], reply[1]]) as usize;
    let opened = |span: Range<usize>| {
        Some((links::open(&own, names[0], names[1], from, round as u8, reply.get(span.clone())?)?, span))
    };
    let (mut inner, span) = opened(0..size).or(opened(2..2 + size + more)).expect("a message");
    let at = (inner.len() - 1) * eighths / 8;
    inner[at] ^= 1;
    reply[span].copy_from_slice(&links::seal(&far, names[0], names[1], 0, round as u8, &inner));
}

/// A run up to its first refusal, where all parties end. In one round, so many replies may change in a bit, at so many
/// eighths of the reply to party 0, or grow at nine. With no reply, a partner changes its message. Nothing
/// that would be sent later counts as public, but for the commitments of round 10. Party 0 steps last, so
/// others form shared tables. It gives the last round, the refusal of party 0 and the findings.
fn play<E: Allowed>(t: usize, n: usize, [changed, eighths, reached]: [usize; 3]) -> (End, Vec<[usize; 2]>) {
    let shape = Shape { form: crate::FORM, threshold: t, parties: n };
    let key = |i: usize, j: usize| core::array::from_fn(|x| (37 * x + 16 * i.min(j) + i.max(j) + 1) as u8);
    let member = |i| Member::made([7; 64], i, t, &Vec::from_iter((0..n).map(|j| key(i, j))));
    let members = Vec::from_iter((0..n).map(|i| member(i).expect("a member")));
    let (request, mut crs) =
        (Request::new(members[0].key(), t, n, shape.form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let (mut hub, task) = Coordinator::<E>::new(&request);
    let start =
        |i: usize| Party::<E>::start(&crs, &members[i], &request, &task, 0, &fixed("fresh", i as u64));
    let started = Vec::from_iter((0..n).rev().map(|i| by(Some(i), || start(i).expect("a start"))));
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = started.into_iter().rev().unzip();
    parties.iter_mut().for_each(|x| crate::shown(x, &shape));
    let (mut messages, mut round, mut sid, mut why) = (vec![task.clone()], 0, [0; 64], None);
    loop {
        let (mut replies, _) = by(Some(ALL), || {
            sent.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
            hub.close().expect("replies")
        });
        open(&hub.digest());
        if round == 0 {
            sid = Task::read(DESIGN, &task).expect("a task").sid(&replies[0]);
            by(Some(ALL), || named(&shape, &sid));
            open(&committed(&key(0, 0), &task, &sid));
        }
        // The projections of the lattice engine end their message, and show as numbers too.
        let mut end = sent[0].len();
        for field in shape.fields::<E>(3, &shape.layout())[1..].iter().rev().filter(|_| round == 3) {
            end -= field.entry[0].len();
            open(&read_long(field.entry[0], &sent[0][end..end + field.entry[0].len()]));
        }
        if round == changed && reached == 0 {
            let first = (1..n).map(|j| [j, shape.linked(round, j, 0)]).find(|x| x[1] > 0).expect("a link");
            reseal(&members, [&sid, &hub.digest()], round, first, eighths, &mut replies[0]);
        } else if round == changed {
            let at = replies[0].len().saturating_sub(1) * eighths / 8;
            for reply in &mut replies[..reached] {
                if eighths > 8 { reply.push(0) } else { reply[at] ^= 1 }
            }
        }
        let steps = Vec::from_iter((0..n).rev().map(|i| by(Some(i), || parties[i].round(&crs, &replies[i]))));
        messages.extend(sent.drain(..).chain(replies));
        for (i, step) in steps.into_iter().rev().enumerate() {
            match step {
                Ok(Step::Send(message)) => sent.push(message),
                Err(abort) => why = why.or((i == 0).then_some(abort)),
                store => by(Some(i), || drop(store)),
            }
        }
        if sent.len() < n {
            break;
        }
        round += 1;
    }
    messages.append(&mut sent);
    parties.into_iter().enumerate().rev().for_each(|(i, party)| by(Some(i), || drop(party)));
    by(Some(ALL), || drop(hub));
    ((round, why), findings(&messages))
}

/// Runs that end in these rounds, on these refusals of party 0.
fn refused<E: Allowed>(cases: &[([usize; 3], usize, Abort)]) {
    for &(change, round, why) in cases {
        assert_eq!(play::<E>(3, 4, change), ((round, Some(why)), vec![]), "{change:?}");
    }
}

#[test]
fn whole_runs_free_public_bytes_alone() {
    for (t, n) in [(3, 4), (6, 7)] {
        assert_eq!(play::<Plain>(t, n, [99, 0, 0]), ((23, None), vec![]));
    }
}

#[test]
fn runs_that_end_on_a_length_free_public_bytes_alone() {
    refused::<Plain>(&[0, 1, 3, 4, 6, 8, 10].map(|round| ([round, 9, 1], round, Abort::Form)));
}

#[test]
fn so_do_those_that_end_on_a_tag() {
    refused::<Plain>(&[2, 5, 7, 9, 19, 21, 23].map(|round| ([round, 8, 1], round, Engine(Echo))));
    refused::<Plain>(&[20, 22].map(|round| ([round, 8, 1], round, Abort::Tag)));
}

#[test]
fn so_do_those_that_end_on_a_link() {
    refused::<Plain>(&Vec::from_iter((11..19).map(|round| ([round, 8, 1], round, Abort::Tag))));
}

#[test]
fn so_do_those_that_end_under_a_true_tag() {
    refused::<Plain>(&[14, 15, 17, 18].map(|round| ([round, 1, 0], round, Abort::Transfer)));
    refused::<Plain>(&[([18, 4, 0], 20, Abort::Column), ([10, 2, 1], 12, Abort::Transfer)]);
    // A partner refuses. Then a message for the first partner is sealed when the turn of the last one fails.
    assert_eq!(play::<Plain>(3, 4, [10, 5, 1]), ((12, None), vec![]));
    assert_eq!(play::<Plain>(3, 4, [10, 8, 1]), ((12, Some(Abort::Transfer)), vec![[64, 0]; crate::SEALED]));
}

#[test]
fn so_do_those_that_end_on_a_later_test() {
    refused::<Plain>(&[
        ([3, 0, 4], 3, Abort::Square),
        ([4, 0, 4], 8, Engine(Openings)),
        ([11, 2, 1], 20, Abort::LaneBound),
        ([20, 2, 4], 20, Abort::Column),
        ([11, 0, 1], 22, Abort::Tie),
        ([22, 4, 4], 22, Abort::Column),
        ([10, 0, 4], 23, Engine(MacCheck)),
    ]);
}

#[test]
fn a_run_on_the_lattice_engine_frees_public_bytes_alone() {
    assert_eq!(play::<Lattice>(3, 4, [99, 0, 0]), ((23, None), vec![]));
}

#[test]
fn so_do_runs_that_it_ends_early() {
    let cases = [([1, 0, 1], 1, OwnEntry), ([2, 1, 4], 2, JointKey), ([5, 8, 1], 5, Echo)];
    refused::<Lattice>(&cases.map(|(change, round, why)| (change, round, Engine(why))));
}

#[test]
fn so_does_a_run_that_fails_its_last_check() {
    refused::<Lattice>(&[([1, 1, 4], 8, Engine(Claim))]);
}
