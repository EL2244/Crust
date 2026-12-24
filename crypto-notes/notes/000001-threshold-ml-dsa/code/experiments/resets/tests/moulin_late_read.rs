//! Majority Moulin under the sealed layer: copies inside a batch, and stores that are read after it.
//! The play of "The budget is tight" in proofs/resets-moulin-majority.md, on the calls of the crate. No party is
//! corrupt during the batch. The coordinator is the adversary: it changes no reply, and sends End to the copies, which
//! must come within the lifetime of the batch. A copy is a process that starts on the same draw and takes the recorded
//! replies, which gives the state of a copy taken at that step. No clock runs here. That a read may come at any later
//! time shows in what it takes: the bytes of a stored share, as its host opens them, and no state of the batch.
#[path = "../../../moulin/majority/support/run.rs"]
mod hm_run;
#[allow(dead_code)]
#[path = "moulin_majority/world.rs"]
mod world;

use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_core::dist::COORDINATES;
use moulin_core::field::Fp;
use moulin_core::hash::prf;
use moulin_majority::Abort;
use moulin_majority::channel::Message;
use moulin_majority::committee::{KEY, Share, Shared, Task};
use moulin_majority::group::span;
use moulin_majority::prepare::{self, Early, Either, Outputs, Program, placed};
use moulin_majority::sealed::{MARK, Prepare};
use moulin_majority::suite::{FAILED_STREAM, FAILED_TAG};
use moulin_majority::wire::Landed;
use resets::NEVER;
use std::cell::RefCell;
use world::{Record, World, each, open};

/// The first and the last count of replies after which End counts. After one more the party has sent the echo that
/// commits.
const EARLY: [usize; 2] = [1, 15];

thread_local! {
    static MASK: RefCell<Vec<Fp>> = const { RefCell::new(Vec::new()) };
}

/// The program of a batch, which leaves the points of the key's mask where the caller can read them.
struct Spy(Either);

impl Program for Spy {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }
    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        self.0.step(e, landed)
    }
    fn outputs(self) -> Outputs {
        let outputs = self.0.outputs();
        MASK.set(outputs.mask.to_vec());
        outputs
    }
}

/// A key and a ready batch on T parties, both under the layer, with the record of the coordinator.
fn ready(t: usize) -> (World, Record) {
    let mut run = hm_run::World::new(t, Seeds::Fixed("late read"));
    run.sealed = true;
    let on = run.keygen(&mut Meter::new(t), &run.committee(t, 0, t), 0).ok().unwrap();
    let task = Task::batch(&on, &Vec::from_iter(1..=t as u8), 4, 0, t).unwrap();
    let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
    let w = World { on, shares, sealed: true, old_list: false };
    let record = w.honest::<Prepare>(&task, &[]).record;
    (w, record)
}

/// What the copies at these places send on End, if they were taken after so many replies.
fn ended(w: &World, record: &Record, copied: &[usize], replies: usize) -> Vec<(usize, Vec<u8>)> {
    let running = Vec::from_iter(copied.iter().map(|&i| (i, 0)));
    let copies = w.branch::<Prepare>(record, &running, replies, |_, _| {}).unwrap().all;
    copies.into_iter().filter_map(|(i, copy)| Some((i, copy.disclose()?))).collect()
}

/// The copies' points of the key. The pairwise keys in the stores give the tags that the copies did not send, a
/// disclosure that opens gives the run keys of its sender, a replay on them gives its point of the mask, and the record
/// holds its point of the key less the mask. Where a tag is missing, the tags of that place in each recorded round are
/// tried.
fn points(
    record: &Record,
    sent: &[(usize, Vec<u8>)],
    stores: &[Vec<u8>],
    on: &Shared,
) -> Vec<(usize, Vec<Fp>)> {
    let (group, session) = (&record.task.group, record.task.session(&record.rounds[0].reply.common));
    let tags = |store: &Vec<u8>| {
        let share = Share::read(store).unwrap();
        let (j, keys) = (prepare::place_of(group, share.index), placed(&share, group));
        let tag = |i: usize| {
            prf(&keys[KEY * i..KEY * (i + 1)], FAILED_TAG, &[&group.number(j), &group.number(i), &session])
                .bytes::<MARK>()
        };
        (j, Vec::from_iter((0..group.size()).filter(|&i| i != j).flat_map(tag)))
    };
    let known = Vec::from_iter(stores.iter().map(tags).chain(sent.iter().cloned()));
    let point = |&(me, _): &(usize, Vec<u8>)| {
        let shown = record.sealed(group.size()).find_map(|round| {
            let mut wire = round.wire.clone();
            known.iter().for_each(|(i, message)| wire[*i] = message.clone());
            open(FAILED_STREAM, &session, group, &wire, me, true)
        })?;
        let (seeds, keys) = shown.split_at(shown.len() - KEY * group.partners(me).len());
        let nonce = &record.rounds[0].sent[me][..KEY];
        let mut spy = prepare::Prepare::<Spy>::replay(&record.task, &on.key, me, nonce, seeds, keys);
        for round in &record.rounds {
            if spy.is_early() {
                spy.round(&round.reply.to(me)).ok()?;
            }
        }
        Some((me, record.loaded(me).iter().zip(MASK.take()).map(|(&a, b)| a + b).collect()))
    };
    sent.iter().filter_map(point).collect()
}

fn without(places: &[usize], these: &[usize]) -> Vec<usize> {
    places.iter().copied().filter(|i| !these.contains(i)).collect()
}

/// The count of points that the copies give, and whether a forgery follows, which stock verifiers must then accept.
/// The forger takes f + 1 points, and turns to the points in the stores only if the copies give too few.
fn play(w: &World, record: &Record, copied: &[usize], replies: usize, read: &[usize]) -> (usize, bool) {
    let sent = ended(w, record, copied, replies);
    let stores = Vec::from_iter(read.iter().map(|&j| w.shares[j].write().to_vec()));
    let mut got = points(record, &sent, &stores, &w.on);
    let count = got.len();
    assert!(got.iter().all(|(i, point)| point[..] == w.shares[*i].mod_p[..COORDINATES]), "true points");
    got.extend(read.iter().zip(&stores).map(|(&j, store)| (j, Share::read(store).unwrap().mod_p.to_vec())));
    got.truncate(w.on.committee.f() + 1);
    let forgery = if got.is_empty() { None } else { w.forge(&got, &[]) };
    forgery.iter().for_each(|x| stock::assert_verifies(&x.pk, b"", NEVER, &x.sig));
    (count, forgery.is_some())
}

/// For each listed set of f places that are read, all other places are copied. In the controls one read or one copy is
/// left out, each in turn, or the copies are taken after the echo that commits.
fn budget(t: usize, sets: &[&[usize]]) {
    let (w, record) = ready(t);
    let (f, last) = (w.on.committee.f(), EARLY[1]);
    each(sets, |&read| {
        assert_eq!(read.len(), f);
        let copied = without(&span(0, t), read);
        let all = EARLY.map(|replies| play(&w, &record, &copied, replies, read));
        let unread = read.iter().map(|&j| play(&w, &record, &copied, last, &without(read, &[j])));
        let fewer = copied.iter().map(|&i| play(&w, &record, &without(&copied, &[i]), last, read));
        let controls =
            Vec::from_iter(unread.chain(fewer).chain([play(&w, &record, &copied, last + 1, read)]));
        println!("T = {t}, read {read:?}: points and forgery {all:?}, controls {controls:?}");
        assert_eq!(all, [(t - f, true); 2], "f + e = T gives the key");
        assert_eq!(controls, vec![(0, false); t + 1]);
    });
}

#[test]
fn three_parties() {
    budget(3, &[&[0], &[1], &[2]]);
}

#[test]
fn four_parties() {
    budget(4, &[&[0], &[3]]);
}

#[test]
fn five_parties() {
    budget(5, &[&[0, 1], &[2, 4]]);
}
