//! A batch of lines among all parties in one process, over the meter. Key generation and signing are majority Moulin's runs.
#![allow(dead_code, clippy::result_large_err, clippy::too_many_arguments)]
#[path = "../../majority/support/run.rs"]
pub mod majority;

use harness::meter::{Replies, Silence};
use harness::{Meter, Phase, To, stock};
use moulin_core::params::Params;
use moulin_lines::batch::{self, Lines, task};
use moulin_lines::packed::{self, MOST_SLOTS, Packed};
use moulin_lines::profile::Profile;
use moulin_lines::sealed::{self, Preparing};
use moulin_lines::suite::{Accepted, SUITE_35, Suite};
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Turn, complaints};
use moulin_majority::group::Group;
use moulin_majority::prepare::{self, Program};
use moulin_majority::sealed::{Prepare, Source, Stop, handed, inner_task};
use moulin_majority::select::Findings;
use moulin_majority::sign::Batch;
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step};

/// A block of four attempts, for tests that need many runs. It hides nothing, but its signatures verify.
pub const SMALL: Suite = Suite {
    profile: Profile {
        prime: 31,
        levels: 12,
        directions: 12,
        mixed: 5,
        counts: [300, 200, 209],
        weights: [[100, 0, 0, 0, 0, 0], [90, 110, 0, 0, 0, 0], [120, 80, 100, 0, 0, 0]],
        lengths: [[8, 0, 0, 0, 0, 0], [4, 4, 0, 0, 0, 0], [2, 2, 4, 0, 0, 0]],
        own_short: 40,
        own_long: 100,
        attempts: 4,
        variance: 101_773_800_000,
        noise: 24,
    },
    params: Params { id: 4, ..SUITE_35.params },
    thresholds: SUITE_35.thresholds,
};

/// The small suite as a type, which the library does not hold.
pub struct Small;

impl moulin_lines::suite::Testing for Small {}

impl Accepted for Small {
    const SUITE: Suite = SMALL;
}

/// A party's first step, and its message.
pub type Started<P> = Result<(Prepare<P>, Vec<u8>), Abort>;

fn off<P: Program>((inner, message): (prepare::Prepare<P>, Vec<u8>)) -> (Prepare<P>, Vec<u8>) {
    (Prepare::unsealed(inner), message)
}

/// How a program starts on a set of at most this many parties: sealed under a hedge, and else on the bare seed. The
/// library's programs go through its calls. Tests wrap these programs in others, which take the same steps here.
pub trait Starts: Program + Send + Sized {
    fn start(
        share: &Share,
        task: &[u8],
        suite: &Suite,
        seed: &[u8; 64],
        hedge: Option<&[u8; 64]>,
        most: usize,
    ) -> Started<Self> {
        let admit = |bytes| {
            batch::admit(share, bytes, suite, most)
                .or_else(|_| packed::admit(share, bytes, suite, [most, MOST_SLOTS]))
        };
        match hedge {
            Some(hedge) => Prepare::start_on(share, admit(inner_task(task)?)?, &Source::new(seed, hedge, 0)),
            None => prepare::Prepare::start_on(share, admit(task)?, seed).map(off),
        }
    }
}

impl<A: Accepted + Send> Starts for Lines<A> {
    fn start(
        share: &Share,
        task: &[u8],
        _: &Suite,
        seed: &[u8; 64],
        hedge: Option<&[u8; 64]>,
        most: usize,
    ) -> Started<Self> {
        match hedge {
            Some(hedge) => sealed::start(share, task, &Source::new(seed, hedge, 0), most),
            None => batch::start_unsealed(share, task, seed, most).map(off),
        }
    }
}

impl<A: Accepted + Send> Starts for Packed<A> {
    fn start(
        share: &Share,
        task: &[u8],
        _: &Suite,
        seed: &[u8; 64],
        hedge: Option<&[u8; 64]>,
        most: usize,
    ) -> Started<Self> {
        match hedge {
            Some(hedge) => {
                sealed::start_packed(share, task, &Source::new(seed, hedge, 0), [most, MOST_SLOTS])
            }
            None => packed::start_unsealed(share, task, seed, [most, MOST_SLOTS]).map(off),
        }
    }
}

/// One machine during a batch.
struct Party<P> {
    share: Option<Share>,
    prepare: Option<Prepare<P>>,
    batch: Option<Batch>,
    aborted: Option<Abort>,
}

/// Flips these bits of the byte that follows a string, for tests.
pub fn flip_after(message: &mut [u8], string: &[u8], bits: u8) {
    let at = message.windows(string.len()).position(|w| w == string).expect("the string is in the message");
    message[at + string.len()] ^= bits;
}

/// What the coordinator hears: a message, silence, or the byte of a complaint.
fn heard(replies: Replies<Abort>) -> Vec<Option<Vec<u8>>> {
    let one = |reply| match reply {
        Ok(message) => Some(message),
        Err(Silence::Aborted(Abort::Complaint(j))) => Some(vec![j]),
        Err(_) => None,
    };
    replies.into_iter().map(one).collect()
}

fn step<P: Program>(_: usize, party: &mut Party<P>, bytes: &[u8]) -> Result<Vec<u8>, Abort> {
    let step = party.prepare.as_mut().ok_or(Abort::OutOfTurn)?.round(bytes);
    match step.inspect_err(|&abort| party.aborted = party.aborted.or(Some(abort)))? {
        Step::Send(message) => Ok(message),
        Step::Done(batch, message) => {
            party.batch = batch;
            Ok(message)
        }
    }
}

fn rounds<P: Starts>(
    world: &majority::World,
    meter: &mut Meter,
    parties: &mut [Party<P>],
    on: &Shared,
    suite: &Suite,
    task: Task,
    number: u64,
) -> Result<Batch, Findings> {
    let (seeds, set, sealed) = (world.seeds, task.group.old.clone(), world.sealed);
    let at = |group: &Group| Vec::from_iter(group.old.iter().map(|&i| i as usize - 1));
    let each = |reply: Reply, count: usize| Vec::from_iter((0..count).map(|p| reply.to(p)));
    let mut places = at(&task.group);
    let strings = [0, 1].map(|k| seeds.get("lines strings", 0, 2 * number + k));
    let (mut coordinator, bytes) =
        meter.coordinator(|| Preparing::<P>::start(on, task, suite, strings, sealed));
    let draws = Vec::from_iter((0..parties.len()).map(|i| seeds.get("lines batch", i, number)));
    let hedges =
        Vec::from_iter(world.nodes.iter().map(|node| node.hedge[..].try_into().ok().filter(|_| sealed)));
    let mut messages = heard(meter.round(&places, parties, To::All(&bytes), |i, party, bytes| {
        let share = party.share.as_ref().ok_or(Abort::Task)?;
        let (prepare, message) = P::start(share, bytes, suite, &draws[i], hedges[i], set.len())?;
        party.prepare = Some(prepare);
        Ok(message)
    }));
    loop {
        match meter.coordinator(|| coordinator.round(&std::mem::take(&mut messages))) {
            Ok(Turn::Reply(reply)) => {
                // Helpers leave at the commit point, where the group narrows to the holders.
                places = at(coordinator.group());
                let replies = meter.coordinator(|| each(reply, places.len()));
                messages = heard(meter.round(&places, parties, To::Each(&replies), step))
            }
            Ok(Turn::Done(batch, reply)) => {
                let replies = meter.coordinator(|| each(reply, places.len()));
                let late = heard(meter.deliver(&places, parties, To::Each(&replies), step));
                let found = complaints(coordinator.group(), &set, &late);
                return if found.disputes.is_empty() { Ok(batch) } else { Err(found) };
            }
            Err(Stop::Hand(hand)) => {
                let shut = Vec::from_iter((0..hand.len()).filter(|&p| !hand[p].is_empty()));
                let (ids, tags): (Vec<_>, Vec<_>) =
                    shut.iter().map(|&p| (places[p], hand[p].clone())).unzip();
                let got = meter.round(&ids, parties, To::Each(&tags), |_, party, tags| {
                    Err(party.prepare.take().ok_or(Abort::OutOfTurn)?.handed(tags))
                });
                let mut answers = vec![None; hand.len()];
                shut.iter().zip(heard(got)).for_each(|(&p, answer)| answers[p] = answer);
                return Err(handed(coordinator.group(), &set, &hand, &answers));
            }
            Err(Stop::Failed(Failure::Disclose)) => {
                let got = meter.round(&places, parties, To::All(&[]), |_, party, _| {
                    party.prepare.take().and_then(Prepare::disclose).ok_or(Abort::OutOfTurn)
                });
                return Err(meter.coordinator(|| coordinator.identify(&heard(got))));
            }
            Err(Stop::Failed(Failure::Found(found))) => return Err(found),
            Err(Stop::Failed(Failure::Abort(_))) => return Err(Findings::default()),
        }
    }
}

/// Batch number "number" on this set, where party i is machine i - 1, under the sealed layer if the world has it on. It
/// gives the task and the coordinator's batch, or the findings of a failure.
pub fn prepare<P: Starts>(
    world: &mut majority::World,
    meter: &mut Meter,
    on: &Shared,
    suite: &Suite,
    set: &[u8],
    number: u64,
) -> Result<(Task, Batch), Findings> {
    prepare_on::<P>(
        world,
        meter,
        on,
        suite,
        task(on, set, suite).expect("the committee admits the set"),
        number,
    )
}

/// The same on a task of either form.
pub fn prepare_on<P: Starts>(
    world: &mut majority::World,
    meter: &mut Meter,
    on: &Shared,
    suite: &Suite,
    task: Task,
    number: u64,
) -> Result<(Task, Batch), Findings> {
    meter.begin(Phase::Offline);
    let take = |node: &mut majority::Node| Party {
        share: node.share.take(),
        prepare: None,
        batch: None,
        aborted: None,
    };
    let mut parties: Vec<Party<P>> = world.nodes.iter_mut().map(take).collect();
    let made = rounds(world, meter, &mut parties, on, suite, task.clone(), number);
    for (node, party) in world.nodes.iter_mut().zip(parties) {
        (node.share, node.batch, node.aborted) = (party.share, party.batch, party.aborted);
    }
    made.map(|batch| (task, batch))
}

/// Spends attempts one at a time until the batch is empty or this many signatures are made, and checks each signature
/// with the stock verifiers. It gives the counts of spent attempts and of signatures, or the findings of a failure.
pub fn spend(
    world: &mut majority::World,
    meter: &mut Meter,
    on: &Shared,
    task: &Task,
    batch: &mut Batch,
    most: usize,
) -> Result<(usize, usize), Findings> {
    let (mut spent, mut signed) = (task.attempts - batch.left().len(), 0);
    meter.attempts(spent as u64, 0);
    for number in batch.left() {
        if signed == most {
            break;
        }
        let message = (signed as u64).to_le_bytes();
        let got = world.sign(meter, batch, 0, task, &[number], &majority::framed(b"", &message))?;
        spent += 1;
        if let Some(signature) = got.first() {
            stock::assert_verifies(on.key.bytes(), b"", &message, signature);
            meter.signed();
            signed += 1;
        }
    }
    Ok((spent, signed))
}

/// The same on a packed batch, block by block, with at most this many signatures in each block.
pub fn spend_packed(
    world: &mut majority::World,
    meter: &mut Meter,
    on: &Shared,
    suite: &Suite,
    task: &Task,
    batch: &mut Batch,
    most: usize,
) -> Result<(usize, usize), Findings> {
    let void = batch.attempts.iter().filter(|a| a.is_none()).count();
    let (mut spent, mut signed) = (void, 0);
    meter.attempts(void as u64, 0);
    for s in 0..task.group.k as u8 {
        let before = signed;
        for number in packed::left(batch, suite, s) {
            if signed - before == most {
                break;
            }
            let message = (signed as u64).to_le_bytes();
            let framed = majority::framed(b"", &message);
            let desk = |batch: &mut Batch| packed::ask(batch, suite, &task.group.old, s, &[number], &framed);
            let party = |node: &mut majority::Node, request: &[u8]| {
                packed::sign(node.batch.as_mut().ok_or(Abort::Task)?, suite, s, request, &framed)
            };
            let got = world.online(meter, batch, 0, task, &[number], desk, party)?;
            spent += 1;
            if let Some(signature) = got.first() {
                stock::assert_verifies(on.key.bytes(), b"", &message, signature);
                meter.signed();
                signed += 1;
            }
        }
    }
    Ok((spent, signed))
}
