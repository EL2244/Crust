//! A repeated seed. The coordinator and one holder are corrupt. After an honest batch the coordinator starts a second
//! process of an honest party on the same task, shows it the first reply again and asks it to disclose. It replays the
//! party on the disclosure, which gives a second share of the mask that hides the key.
#[path = "../support/run.rs"]
mod run;

use std::sync::Mutex;

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::dist::COORDINATES;
use moulin_core::field::Fp;
use moulin_core::ntt::inverse_each;
use moulin_core::shamir::Fit;
use moulin_lines::batch::{self, Lines};
use moulin_lines::packed::{self, Packed};
use moulin_lines::sealed::Preparing;
use moulin_majority::channel::Message;
use moulin_majority::committee::{KEY, Shared, Task};
use moulin_majority::coordinator::Turn;
use moulin_majority::prepare::{Early, Outputs, Prepare, Program};
use moulin_majority::sealed::{Chain, HASH, MARK, sealed_task};
use moulin_majority::wire::Landed;
use moulin_majority::{Abort, Step};
use run::{SMALL, Small, Starts};

static TURN: Mutex<()> = Mutex::new(());
static MASK: Mutex<Vec<Fp>> = Mutex::new(Vec::new());

/// The program in the attacker's hands, which notes its share of the mask.
struct Keep<P>(P);

impl<P: Program> Program for Keep<P> {
    fn new(task: &Task) -> Self {
        Self(P::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        self.0.step(e, landed)
    }

    fn outputs(self) -> Outputs {
        let outputs = self.0.outputs();
        *MASK.lock().unwrap() = outputs.mask.to_vec();
        outputs
    }
}

impl<P: Starts> Starts for Keep<P> {}

fn sent<T>(step: Result<Step<T>, Abort>) -> Option<Vec<u8>> {
    let (Step::Send(message) | Step::Done(_, message)) = step.ok().unwrap();
    Some(message)
}

/// The coefficients of the key that the attacker finds from place 1. Place 0 is corrupt. Second processes start on the
/// old seeds, or on fresh ones. If the holder at place 2 is sound it has none, and the attacker can only guess its tags.
fn stolen<P: Starts>(task: fn(&Shared) -> Task, sealed: bool, sound: bool, fresh: bool) -> usize {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let mut world = run::majority::World::new(5, Seeds::Run(11));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let task = task(&shared);
    let (set, share) = (task.group.old.clone(), |j: u8| world.nodes[j as usize - 1].share.as_ref().unwrap());
    let (mut desk, bytes) = Preparing::<P>::start(&shared, task.clone(), &SMALL, [[1; 64], [2; 64]], sealed);
    let hedge = sealed.then_some(&[9; 64]);
    let start = |j: u8, seed: u8| P::start(share(j), &bytes, &SMALL, &[seed; 64], hedge, 5).unwrap();
    let (mut own, first) = Keep::<P>::start(share(set[0]), &bytes, &SMALL, &[0; 64], hedge, 5).unwrap();
    let (mut honest, mut messages) = (Vec::new(), vec![Some(first)]);
    for &j in &set[1..] {
        let (party, message) = start(j, j);
        honest.push(party);
        messages.push(Some(message));
    }
    let (nonce, mut replies, mut keys) =
        (messages[1].clone().unwrap()[..KEY].to_vec(), Vec::new(), Vec::new());
    let mut batch = loop {
        match desk.round(&messages).ok().unwrap() {
            Turn::Reply(reply) => {
                messages = vec![sent(own.round(&reply.to(0)))];
                messages.extend((1..desk.group().size()).map(|p| sent(honest[p - 1].round(&reply.to(p)))));
                if replies.is_empty() {
                    keys = honest[0].early().ch.session_keys().to_vec();
                }
                replies.push(reply);
            }
            Turn::Done(batch, _) => break batch,
        }
    };
    let own = std::mem::take(&mut *MASK.lock().unwrap());

    let disclose = |p: usize| {
        let (mut copy, message) = start(set[p], [set[p], 99][fresh as usize] * (p > 0) as u8);
        let mut reply = replies[0].clone();
        reply.common[KEY * p..KEY * (p + 1)].copy_from_slice(&message[..KEY]);
        sent(copy.round(&reply.to(p)));
        assert!(
            p != 1 || (copy.early().ch.session_keys()[..] == keys) != fresh,
            "the repeat brings the keys back"
        );
        copy.disclose().unwrap()
    };
    let mut shown = Vec::from_iter((0..set.len()).map(|p| Some(disclose(p))));
    let in_clear = shown[1].as_ref().unwrap().windows(KEY).any(|w| *w == keys[..KEY]);
    assert_eq!(in_clear, !sealed && !fresh);
    if sound {
        shown[2].as_mut().unwrap().fill(7);
    }
    let shown = match Chain::new(sealed).open_failed(&task.group, &desk.channel().session, &shown) {
        Ok(shown) => shown,
        Err(found) => {
            assert!(
                found.disputes.contains(&(set[1], set[2])),
                "the disclosure stays shut for want of one tag"
            );
            return 0;
        }
    };
    let shown = shown[1].as_ref().unwrap();
    let (seeds, keys) = shown.split_at(shown.len() - keys.len());

    let task = if sealed { sealed_task(task) } else { task };
    let mut replay = Prepare::<Keep<P>>::replay(&task, &shared.key, 1, &nonce, seeds, keys);
    for (n, reply) in replies.iter().enumerate() {
        let outer = if sealed { HASH * set.len() + if n >= 2 { MARK } else { 0 } } else { 0 };
        let bytes = reply.to(1);
        if !replay.is_early() || replay.round(&bytes[..bytes.len() - outer]).is_err() {
            break;
        }
    }
    let theirs = std::mem::take(&mut *MASK.lock().unwrap());
    if theirs.is_empty() {
        return 0;
    }
    let mask = Fit::at_zero(&set[..2], 1).open(&[own, theirs].concat()).unwrap();
    inverse_each(&mut batch.difference);
    let rows = [&share(2).mod_p[..COORDINATES], &share(4).mod_p[..COORDINATES]].concat();
    let key = Fit::at_zero(&[2, 4], 1).open(&rows).unwrap();
    (0..COORDINATES).filter(|&k| batch.difference[k] + mask[k] == key[k]).count()
}

fn plain(on: &Shared) -> Task {
    batch::task(on, &[1, 3, 5], &SMALL).unwrap()
}

fn in_slots(on: &Shared) -> Task {
    packed::task(on, &[1, 2, 3, 4, 5], &SMALL, 2, 3).unwrap()
}

#[test]
fn without_the_layer_one_repeat_gives_the_key() {
    assert_eq!(stolen::<Lines<Small>>(plain, false, true, false), COORDINATES);
    assert_eq!(stolen::<Packed<Small>>(in_slots, false, true, false), COORDINATES);
    // Control: a fresh seed gives nothing.
    assert_eq!(stolen::<Lines<Small>>(plain, false, true, true), 0);
    assert_eq!(stolen::<Packed<Small>>(in_slots, false, true, true), 0);
}

#[test]
fn the_layer_bears_repeats_while_one_holder_is_sound() {
    assert_eq!(stolen::<Lines<Small>>(plain, true, true, false), 0);
    assert_eq!(stolen::<Packed<Small>>(in_slots, true, true, false), 0);
    // Control: repeats at all honest parties open the disclosures, and the same attack gives the key.
    assert_eq!(stolen::<Lines<Small>>(plain, true, false, false), COORDINATES);
    assert_eq!(stolen::<Packed<Small>>(in_slots, true, false, false), COORDINATES);
}
