//! Majority Moulin as it is built, at T = 3 and N = 4 with the sealed layer on: messages that come twice or late, and
//! an approved string that a host passes with no frame. `Online` and `Batch::sign` test neither, and the README gives
//! both duties to the caller. The module host adds the frame itself. The controls keep the duty.
#![allow(clippy::result_large_err)]
#[path = "../../../moulin/majority/support/run.rs"]
mod run;

use attacks_general::report;
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::Online;
use moulin_majority::select::Selector;
use moulin_majority::sign::Batch;
use run::{Node, World, framed};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn keyed() -> (World, Shared) {
    let mut world = World::new(4, Seeds::Fixed("arguments"));
    let committee = world.committee(3, 0, 4);
    let on = world.keygen(&mut Meter::new(4), &committee, 0).ok().unwrap();
    (world, on)
}

/// The link from party 2 to the coordinator, which keeps what it has carried in online phases.
#[derive(Default)]
struct Link {
    /// The messages of the last phase that gave a signature, and those of the running phase.
    before: Vec<Vec<u8>>,
    now: Vec<Vec<u8>>,
    /// The round in which old bytes come ahead of the due message, and whether they are of the phase before.
    old: Option<(usize, bool)>,
    came: bool,
}

impl Link {
    /// The first bytes that the transport lets pass. If it binds messages, it reads phase and round on each.
    fn carry(&mut self, message: Vec<u8>, bound: bool) -> Vec<u8> {
        self.now.push(message.clone());
        let round = self.now.len();
        let mut came = vec![((true, round), message)];
        if let Some((_, late)) = self.old.filter(|old| old.0 == round && !self.before.is_empty()) {
            let (from, at) = if late { (&self.before, round) } else { (&self.now, round - 1) };
            came.insert(0, ((!late, at), from[at - 1].clone()));
            self.came = true;
        }
        came.into_iter().find(|bytes| !bound || bytes.0 == (true, round)).unwrap().1
    }
}

/// All parties and the coordinator are honest. It gives the parties that the coordinator names.
fn named(world: &mut World, on: &Shared, set: &[u8], old: (usize, bool), bound: bool) -> Vec<u8> {
    let link = Rc::new(RefCell::new(Link { old: Some(old), ..Link::default() }));
    let (mut meter, seen, mut selector) = (Meter::new(4), link.clone(), Selector::new(4, 3, 8));
    meter.tamper(move |hop, message| match hop.phase == Phase::Online && hop.from_party && hop.party == 1 {
        true => Some(seen.borrow_mut().carry(message, bound)),
        false => Some(message),
    });
    let task = Task::batch(on, set, 8, 0, 0).unwrap();
    loop {
        let mut batch = world.prepare(&mut meter, on, 0, task.clone()).ok().unwrap();
        for number in batch.left() {
            let signed = world.sign(&mut meter, &mut batch, 0, &task, &[number], &framed(b"", b"approved"));
            let mut link = link.borrow_mut();
            if link.came {
                assert!(signed.is_ok() == bound);
                signed.err().inspect(|found| selector.note(found));
                return selector.named().to_vec();
            }
            let now = std::mem::take(&mut link.now);
            if !signed.ok().unwrap().is_empty() {
                link.before = now;
            }
        }
    }
}

#[test]
fn old_messages_reach_the_coordinator() {
    let kinds =
        [(false, 2, "the message before comes again"), (true, 1, "a message of an earlier phase comes")];
    let links = [(false, "passes it on"), (true, "binds messages to phase and round")];
    let play = |set: &[u8], late: bool, first: usize, bound: bool| {
        let (mut world, on) = keyed();
        let mut names = |round| {
            let names = named(&mut world, &on, set, (round, late), bound);
            assert!(names.is_empty() || names == [2]);
            names == [2]
        };
        Vec::from_iter((first..=6).filter(|&round| names(round)).map(|round| round.to_string()))
    };
    std::thread::scope(|scope| {
        let mut runs = Vec::new();
        for set in [&[1, 2, 3][..], &[1, 2, 3, 4]] {
            for ((late, first, kind), (bound, link)) in kinds.into_iter().flat_map(|k| links.map(|l| (k, l)))
            {
                let name =
                    format!("majority Moulin, {} signers, {kind}, and the transport {link}", set.len());
                runs.push((name, first, bound, scope.spawn(move || play(set, late, first, bound))));
            }
        }
        for (name, first, bound, run) in runs {
            let rounds = run.join().unwrap();
            let figures = match rounds.is_empty() {
                true => format!("nobody is named in the rounds {first} to 6"),
                false => {
                    format!("of the rounds {first} to 6, honest party 2 is named in {}", rounds.join(", "))
                }
            };
            report(&name, !rounds.is_empty(), !bound, &figures);
        }
    });
}

/// Party 1 and the coordinator are corrupt. The applications of parties 2 and 3 approve, under the empty context, a
/// string that the adversary brought. Its bytes are the frame of another context and message.
#[test]
fn an_approved_string_with_no_frame() {
    let (mut world, on) = keyed();
    let (approved, task) = (framed(b"bob", b"pay 9"), Task::batch(&on, &[1, 2, 3], 8, 0, 0).unwrap());
    for (frames, name) in [(false, "pass the approved string as M'"), (true, "frame the approved string")] {
        let meter = &mut Meter::new(4);
        let mut batch = world.prepare(meter, &on, 0, task.clone()).ok().unwrap();
        let (numbers, given) = (batch.left(), if frames { framed(b"", &approved) } else { approved.clone() });
        let refused = AtomicUsize::new(0);
        let desk = |batch: &mut Batch| Online::start(batch, &[1, 2, 3], &numbers, &approved);
        let party = |node: &mut Node, request: &[u8]| {
            let honest = node.share.as_ref().unwrap().index > 1;
            let started = node.batch.as_mut().unwrap().sign(request, if honest { &given } else { &approved });
            started.inspect_err(|_| _ = refused.fetch_add(usize::from(honest), Ordering::Relaxed))
        };
        let made = world.online(meter, &mut batch, 0, &task, &numbers, desk, party).unwrap_or_default();
        let forged = made.iter().any(|sig| stock::verifies(on.key.bytes(), b"bob", b"pay 9", sig));
        let figures = match forged {
            true => "stock verifiers take a signature on a context and message that no honest party approved"
                .into(),
            false => format!("{} of 2 honest signers refuse the request", refused.into_inner()),
        };
        report(&format!("majority Moulin, the hosts {name}"), forged, !frames, &figures);
    }
}
