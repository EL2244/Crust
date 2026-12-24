//! The sealed layer. Each attack drives a party again on the seed of a recorded run. Without the layer it gives up a
//! secret, and with the layer it gives nothing. Then cheats on the layer itself, which never blame an honest party.
#![allow(clippy::result_large_err)]
mod common;
use common::run::{World, framed};
use common::*;
use harness::{Meter, Phase};
use moulin_core::field::{Fp, Fq, weigh};
use moulin_core::hash::g;
use moulin_core::ntt::inverse;
use moulin_core::pack::{read_values, write_values};
use moulin_majority::channel::{Channel, Message, chained};
use moulin_majority::committee::{Committee, Shared, Task};
use moulin_majority::extension::{Ext, Kq};
use moulin_majority::prepare::{self, Early, Either, Outputs, Program, placed};
use moulin_majority::sealed::{
    Chain, HASH, KeyGen, Layer, MARK, Prepare, Reshare, Source, Stop, ZEROS, sealed_task, tag_hash,
};
use moulin_majority::select::Selector;
use moulin_majority::sign::Batch;
use moulin_majority::suite::{PARAMS, PRIVATE};
use moulin_majority::wire::{Landed, parts};
use moulin_majority::{Abort, Step, reshare};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

/// All bytes of a session, by step, machine and direction.
type Log = BTreeMap<(usize, usize, bool), Vec<u8>>;

fn recorded<T>(run: impl FnOnce(&mut Meter) -> T) -> (T, Log) {
    let (mut meter, log) = (Meter::new(16), Rc::new(RefCell::new(Log::new())));
    let keep = log.clone();
    meter.tamper(move |hop, message| {
        keep.borrow_mut().insert((hop.step, hop.party, hop.from_party), message.clone());
        Some(message)
    });
    (run(&mut meter), log.take())
}

/// A recorded batch on a fresh key. Machine i holds index i + 1.
struct Run {
    world: World,
    on: Shared,
    task: Task,
    batch: Batch,
    log: Log,
    count: u64,
}

fn record(sealed: bool, t: usize, n: usize, [k, w]: [usize; 2]) -> Run {
    let (mut world, on) = keyed("sealed", t, n);
    world.sealed = sealed;
    let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), 4, k, w).unwrap();
    let (batch, log) = recorded(|meter| world.prepare(meter, &on, 0, task.clone()).ok().unwrap());
    Run { count: world.count, world, on, task, batch, log }
}

fn sent<T>(step: Result<Step<T>, Abort>) -> Vec<u8> {
    match step.expect("the party answers") {
        Step::Send(message) | Step::Done(_, message) => message,
    }
}

impl Run {
    fn reply(&self, round: usize, h: usize) -> Vec<u8> {
        self.log[&(round, h, false)].clone()
    }

    fn message(&self, round: usize, h: usize) -> &[u8] {
        &self.log[&(round - 1, h, true)]
    }

    /// Machine h on its old seed, after the recorded replies up to this round. It repeats each message.
    fn again(&self, h: usize, upto: usize) -> Prepare {
        let (node, seed, task) =
            (&self.world.nodes[h], self.world.seeds.get("prepare", h, self.count), self.reply(0, h));
        let share = node.share.as_ref().unwrap();
        let (mut party, first) = if self.world.sealed {
            Prepare::start(share, &task, &Source::new(&seed, node.hedge[..].try_into().unwrap(), 0)).unwrap()
        } else {
            let (party, first) = prepare::Prepare::start(share, &task, &seed).unwrap();
            (Prepare::unsealed(party), first)
        };
        assert_eq!(first, self.message(1, h));
        (1..=upto).for_each(|r| assert_eq!(sent(party.round(&self.reply(r, h))), self.message(r + 1, h)));
        party
    }

    /// The messages of a round with another one for h, opened on the transcript hash of this channel.
    fn open(&self, ch: &Channel, h: usize, message: &[u8]) -> Result<Vec<u8>, Stop> {
        let mut all = Vec::from_iter((0..ch.group.size()).map(|i| Some(self.message(ch.round, i).to_vec())));
        all[h] = Some(message.to_vec());
        let mut chain = Chain::new(true);
        (chain.view, chain.round) = (ch.view, ch.round);
        chain.open(&ch.group, &[], &[], &all).map(|mut opened| opened.messages[h].take().unwrap())
    }

    /// The recorded message of a round as the coordinator read it.
    fn inner(&self, round: usize, h: usize) -> Vec<u8> {
        if !self.world.sealed {
            return self.message(round, h).to_vec();
        }
        self.open(&self.again(h, round - 1).early().ch, h, self.message(round, h)).ok().unwrap()
    }

    /// What the coordinator reads of the answer of h to a changed reply. Under the layer the recorded tags do not open
    /// it, and the best that is left is the stream of the recorded message.
    fn changed(&self, round: usize, h: usize, change: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
        let (mut party, mut reply) = (self.again(h, round - 1), self.reply(round, h));
        change(&mut reply);
        let new = sent(party.round(&reply));
        if !self.world.sealed {
            return new;
        }
        assert!(
            matches!(self.open(&party.early().ch, h, &new), Err(Stop::Hand(hand)) if !hand[h].is_empty())
        );
        let (old, inner) = (self.message(round + 1, h), self.inner(round + 1, h));
        let head = old.len() - inner.len();
        Vec::from_iter((0..inner.len()).map(|k| new[head + k] ^ old[head + k] ^ inner[k]))
    }

    fn share(&self, h: usize) -> &[Fp] {
        &self.world.nodes[h].share.as_ref().unwrap().mod_p
    }
}

fn holds(bytes: &[u8], part: &[u8]) -> bool {
    bytes.windows(part.len()).any(|window| window == part)
}

/// Values with no test of range, as a reader of garbage takes them.
fn values(bytes: &[u8], first: usize, count: usize) -> Vec<Fp> {
    read_values::<Fp>(&bytes[11 * first / 2..11 * (first + count) / 2])
}

/// Gives a sealed reply the hash that fits its changed private part.
fn rehash(reply: &mut [u8], size: usize, h: usize) {
    let end = reply.len() - HASH * size;
    let hash = g(PRIVATE, &[&reply[parts(reply)[1]..end]]).bytes::<HASH>();
    reply[end + HASH * h..end + HASH * (h + 1)].copy_from_slice(&hash);
}

thread_local! {
    static MASK: RefCell<Vec<Fp>> = RefCell::default();
}

/// A program that shows its points of the key's mask.
struct Showing(Either);

impl Program for Showing {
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

#[test]
fn a_disclosure_on_a_replayed_batch_gives_the_share_only_without_the_layer() {
    let run = record(false, 3, 3, [0, 0]);
    let shown = run.again(0, 1).disclose().unwrap();
    let (nonce, (seeds, keys)) = (&run.message(1, 0)[..64], shown.split_at(512));
    let mut replay = prepare::Prepare::<Showing>::replay(&run.task, &run.on.key, 0, nonce, seeds, keys);
    (1..17).for_each(|r| drop(sent(replay.round(&run.reply(r, 0)))));
    let found = values(run.message(18, 0), 0, 2_816).into_iter().zip(MASK.take()).map(|(a, b)| a + b);
    assert!(found.eq(run.share(0)[..2_816].iter().copied()));

    let run = record(true, 3, 3, [0, 0]);
    let keys = run.again(0, 1).early().ch.session_keys();
    assert!(!holds(&run.again(0, 1).disclose().unwrap(), &keys[..32]));
    assert!(run.again(1, 16).disclose().is_none(), "a party that has committed tags no failure");
}

#[test]
fn a_replayed_helper_shows_its_keys_only_without_the_layer() {
    for sealed in [false, true] {
        let run = record(sealed, 3, 5, [2, 3]);
        let keys = run.again(4, 1).early().ch.session_keys();
        assert_eq!(holds(&run.again(4, 1).disclose().unwrap(), &keys[..32]), !sealed);
    }
}

#[test]
fn a_shifted_sum_shows_the_mask_only_without_the_layer() {
    for sealed in [false, true] {
        let run = record(sealed, 3, 3, [0, 0]);
        // One more in the first value of a nonce adds the slots of the mask's first polynomial to round 6.
        let new = run.changed(5, 0, |reply| {
            let mut first = values(&reply[4..], 0, 2);
            first[0] = first[0] + Fp::ONE;
            reply[4..15].copy_from_slice(&write_values(&first));
        });
        let (new, old) = (values(&new, 0, 256), values(&run.inner(6, 0), 0, 256));
        let over = Fp::from_i64(3 * PARAMS.scale(0)).inv();
        let mut mask = Vec::from_iter((0..256).map(|k| (new[255 - k] - old[255 - k]) * over));
        inverse(&mut mask);
        let found = values(&run.inner(18, 0), 0, 256).into_iter().zip(mask).map(|(a, b)| a + b);
        assert_eq!(found.eq(run.share(0)[..256].iter().copied()), !sealed);
    }
}

#[test]
fn dither_seeds_return_only_without_the_layer() {
    for sealed in [false, true] {
        let run = record(sealed, 3, 3, [0, 0]);
        let (seeds, live) =
            (run.again(0, 1).early().seeds.to_vec(), run.again(0, 3).early().audit.live.clone());
        // Another string for the audit opens seeds of candidates that served attempts.
        let shown = run.changed(3, 0, |reply| {
            let last = parts(reply)[1] - 1;
            reply[last] ^= 1;
        });
        assert_eq!(live.iter().any(|&c| holds(&shown, &seeds[64 * c..64 * (c + 1)])), !sealed);
        // A new batch, in which the nonce of another party differs.
        let (mut party, mut reply) = (run.again(0, 0), run.reply(1, 0));
        reply[4 + 64] ^= 1;
        party.round(&reply).ok().unwrap();
        assert_eq!(party.early().seeds[..] == seeds, !sealed);
    }
}

/// The coefficients of a polynomial over F_q of degree 16 that has x as a root.
fn relation(x: Kq) -> Vec<Fq> {
    let powers = Vec::from_iter((0..17).map(|e| x.pow(e)));
    let mut rows = Vec::from_iter((0..16).map(|c| Vec::from_iter(powers.iter().map(|p| p.0[c]))));
    for c in 0..16 {
        let pivot = (c..16).find(|&r| rows[r][c] != Fq::ZERO).unwrap();
        rows.swap(c, pivot);
        let over = rows[c][c].inv();
        rows[c].iter_mut().for_each(|v| *v = *v * over);
        for r in (0..16).filter(|&r| r != c) {
            let (factor, row) = (rows[r][c], rows[c].clone());
            rows[r].iter_mut().zip(row).for_each(|(v, w)| *v = *v - factor * w);
        }
    }
    Vec::from_iter(rows.iter().map(|row| -row[16]).chain([Fq::ONE]))
}

#[test]
fn a_copy_with_moved_shares_reaches_the_online_phase_only_without_the_layer() {
    for sealed in [false, true] {
        let mut run = record(sealed, 3, 4, [0, 0]);
        // The recorded coin tells which shifts of dealt masks cancel in the test of degrees.
        let list = run.reply(11, 3);
        let point = |i: usize| read_values::<Fq>(&list[4 + 90 * i + 44..4 + 90 * (i + 1)]);
        let coin = Kq::at(&opened(&[1, 2, 3], 1, &[&point(0), &point(1), &point(2)]), 0);
        let (live, mut deal) = (run.again(3, 3).early().audit.live[0], run.reply(2, 3));
        let start = parts(&deal)[1] + (44 * (6_130 * 4 + 2_816 + 8) / 2usize).div_ceil(8);
        let end = start + (23 * (5_632 * 4 + 16) / 2usize).div_ceil(8);
        let mut dealt = read_values::<Fq>(&deal[start..end]);
        relation(coin * coin)
            .iter()
            .enumerate()
            .for_each(|(g, &d)| dealt[1_408 * live + g] = dealt[1_408 * live + g] + d);
        deal[start..end].copy_from_slice(&write_values(&dealt));
        let mut copy = run.again(3, 1);
        if sealed {
            assert_eq!(run.again(3, 1).round(&deal).err(), Some(Abort::OwnEntryChanged));
            rehash(&mut deal, 4, 3);
            sent(copy.round(&deal));
            assert_eq!(copy.round(&run.reply(3, 3)).err(), Some(Abort::FalseTag));
            assert!(copy.early().seeds.is_empty() && copy.early().ch.session_keys().is_empty());
            assert_eq!(copy.round(&run.reply(3, 3)).err(), Some(Abort::OutOfTurn));
            assert!(copy.disclose().is_none() && run.again(3, 2).disclose().is_some());
            continue;
        }
        sent(copy.round(&deal));
        (3..19).for_each(|r| drop(sent(copy.round(&run.reply(r, 3)))));
        let Ok(Step::Done(Some(mut batch), _)) = copy.round(&run.reply(19, 3)) else {
            panic!("the copy is ready")
        };
        let message = framed(b"", b"m");
        let online =
            recorded(|meter| run.world.sign(meter, &mut run.batch, 0, &run.task, &[0], &message).is_ok()).1;
        let (mut phase, first) = batch.sign(&online[&(0, 3, false)], &message).ok().unwrap();
        assert_eq!(first, online[&(0, 3, true)]);
        assert_ne!(sent(phase.round(&batch, &online[&(1, 3, false)])), online[&(1, 3, true)]);
    }
}

/// The values at x of the polynomials of degree 2 through three rows at 1, 2 and 3.
fn through(rows: [&[Fp]; 3], x: i64) -> Vec<Fp> {
    let weight = |a: i64| {
        (1..4).filter(|&b| b != a).fold(Fp::ONE, |w, b| w * Fp::from_i64(x - b) * Fp::from_i64(a - b).inv())
    };
    Vec::from_iter(
        (0..rows[0].len()).map(|k| weight(1) * rows[0][k] + weight(2) * rows[1][k] + weight(3) * rows[2][k]),
    )
}

#[test]
fn a_shifted_entry_in_resharing_shows_equations_on_the_share_only_without_the_layer() {
    for sealed in [false, true] {
        let (mut world, on) = keyed("sealed", 5, 5);
        world.sealed = sealed;
        let to = world.committee(3, 5, 3);
        let log = recorded(|meter| world.reshare(meter, &on, 0, &[1, 2, 3, 4, 5], &to, 5).ok().unwrap()).1;
        let (node, seeds) =
            (&world.nodes[0], [0, 1].map(|k| world.seeds.get("reshare", 0, 2 * world.count + k)));
        let (share, kem, task) =
            (node.share.as_ref().unwrap(), node.kem[..].try_into().unwrap(), &log[&(0, 0, false)]);
        let again = || match sealed {
            true => {
                Reshare::give(
                    share,
                    &to,
                    kem,
                    task,
                    &Source::new(&seeds[0], node.hedge[..].try_into().unwrap(), 0),
                )
                .unwrap()
                .0
            }
            false => Reshare::unsealed(reshare::Reshare::give(share, &to, kem, task, &seeds).unwrap().0),
        };
        let (mut party, mut deal, reply) =
            (again(), log[&(2, 0, false)].clone(), |r| log[&(r, 0, false)].clone());
        sent(party.round(&reply(1)));
        deal[4] ^= 1;
        if sealed {
            rehash(&mut deal, 8, 0);
            sent(party.round(&deal));
            assert_eq!(party.round(&reply(3)).err(), Some(Abort::FalseTag));
            continue;
        }
        sent(party.round(&deal));
        sent(party.round(&reply(3)));
        let own = sent(party.round(&reply(4)));
        // The two corrupt parties fit their points of the coin to the shifted point, and tag them.
        let task = Task::reshare(&on, &[1, 2, 3, 4, 5], &to).unwrap();
        let common = |r| reply(r)[4..parts(&reply(r))[1]].to_vec();
        let view = (1..5).fold(task.session(&common(1)), |view, r| chained(&view, &common(r), &[]));
        let (mut list, entry) = (reply(5), 88 + 92);
        let row = |list: &[u8], i: usize| values(&list[4 + entry * i..], 0, 16);
        let old = through([&row(&list, 0), &row(&list, 1), &row(&list, 2)], 0);
        list[4..4 + entry].copy_from_slice(&own[..entry]);
        let rows = [row(&list, 0), row(&list, 1), row(&list, 2)];
        for c in [3, 4] {
            let at = 4 + entry * c;
            list[at..at + 88]
                .copy_from_slice(&write_values(&through([&rows[0], &rows[1], &rows[2]], c as i64 + 1)));
            let mut ch = Channel::new(
                task.group.clone(),
                c,
                placed(world.nodes[c].share.as_ref().unwrap(), &task.group),
            );
            ch.view = view;
            let (tag, place) = (ch.tag(b"coin", c, 0, &list[at..at + entry]), 4 + 5 * entry + 32 * (c - 1));
            list[place..place + 32].copy_from_slice(&tag);
        }
        let (new, coin) =
            (values(&sent(party.round(&list)), 0, 16), through([&rows[0], &rows[1], &rows[2]], 0));
        let sum = |r: &[Fp]| weigh(Ext::<Fp, 16>::at(r, 0), &share.mod_p, &[]);
        assert!(coin != old);
        assert!(Ext::at(&new, 0) - Ext::at(&values(&log[&(5, 0, true)], 0, 16), 0) == sum(&coin) - sum(&old));
    }
}

#[test]
fn the_draw_reads_purpose_and_hedge_and_the_task_names_the_layer() {
    use moulin_majority::group::Kind::{KeyGen, Plain};
    let draw = |seed, hedge, period, kind, joins| {
        Source::new(&[seed; 64], &[hedge; 64], period).draw(kind, joins, b"key")
    };
    let base = draw(1, 2, 0, Plain, false);
    let others = [
        (3, 2, 0, Plain, false),
        (1, 3, 0, Plain, false),
        (1, 2, 3, Plain, false),
        (1, 2, 0, KeyGen, false),
        (1, 2, 0, Plain, true),
    ];
    for other in others.map(|(a, b, c, d, e)| draw(a, b, c, d, e)) {
        assert!(base[..64] != other[..64] && base[64..] != other[64..] && base[..64] != other[64..]);
    }
    let elsewhere = Source::new(&[1; 64], &[2; 64], 0).draw(Plain, false, b"other key");
    assert!(base[..64] != elsewhere[..64] && base[64..] != elsewhere[64..]);
    let (world, on) = keyed("sealed", 3, 3);
    let (share, task) = (world.nodes[0].share.as_ref().unwrap(), plain(&on, &[1, 2, 3]));
    let (open, sealed) = (task.write(), sealed_task(task).write());
    assert!(Prepare::start(share, &sealed, &Source::new(&[0; 64], &[0; 64], 0)).is_ok());
    assert_eq!(Prepare::start(share, &open, &Source::new(&[0; 64], &[0; 64], 0)).err(), Some(Abort::Task));
    assert_eq!(prepare::Prepare::start(share, &sealed, &[0; 64]).err(), Some(Abort::Task));
}

#[test]
fn wide_masks_and_coins_read_transcript_and_task() {
    let world = World::new(3, harness::seed::Seeds::Fixed("sealed"));
    let start = |context: usize| {
        let committee = Committee::new(
            3,
            &Vec::from_iter((1..4).map(|i| world.committee(3, 0, 3).key(i).to_vec())),
            &[context as u8; 96],
        )
        .unwrap();
        let (task, kem) =
            (sealed_task(Task::keygen(&committee)).write(), world.nodes[0].kem[..].try_into().unwrap());
        Layer::keygen(&committee, kem, &task, &Source::new(&[1; 64], &[2; 64], 0)).unwrap()
    };
    let (first, other) = (start(0).2, start(1).2);
    assert!(first == start(0).2 && first[..64] == other[..64] && first[64..128] != other[64..128]);
    let seeds = |view: u8| {
        let (mut party, mut layer, _) = start(0);
        (party.ch.round, party.ch.view) = (23, [view; 64]);
        [0, 1].map(|_| *layer.wide_seed(&party.ch, &[0; 4]))
    };
    assert!(seeds(1) == seeds(1) && seeds(1)[0] != seeds(2)[0]);
    assert!(seeds(1)[0] != [0; 64] && seeds(1)[1] == [0; 64], "the secret goes after one use");
}

/// The findings of a sealed batch in which messages from parties pass through change, which gets the step (or None in
/// a disclosure) and the machine.
fn findings(
    n: usize,
    [k, w]: [usize; 2],
    change: impl Fn(Option<usize>, usize, &mut Vec<u8>) -> bool + 'static,
) -> String {
    let (mut world, on) = keyed("sealed", 3, n);
    world.sealed = true;
    let (mut meter, mut ended) = (Meter::new(16), false);
    meter.tamper(move |hop, mut message| {
        ended |= !hop.from_party && message.is_empty();
        (!hop.from_party || change((!ended).then_some(hop.step), hop.party, &mut message)).then_some(message)
    });
    let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), 4, k, w).unwrap();
    world.prepare(&mut meter, &on, 0, task).err().map_or("ready".into(), |found| told(&found))
}

/// Flips one bit in the message of a machine at a step.
fn flip(at: [(Option<usize>, usize, usize); 2]) -> impl Fn(Option<usize>, usize, &mut Vec<u8>) -> bool {
    move |step, machine, message| {
        at.iter().filter(|x| (x.0, x.1) == (step, machine)).for_each(|x| message[x.2] ^= 1);
        true
    }
}

const NONE: (Option<usize>, usize, usize) = (Some(99), 0, 0);
/// The first byte of the inner message among four parties.
const BODY: usize = 3 * MARK + ZEROS;

#[test]
fn cheats_on_tags_give_true_findings() {
    let plain = |at| findings(4, [0, 0], flip(at));
    assert_eq!(plain([NONE, NONE]), "ready");
    assert_eq!(plain([(Some(5), 1, 0), NONE]), "named [] disputes [(1, 2)] silent []");
    assert_eq!(plain([(Some(5), 1, 0), (Some(5), 2, 0)]), "ready", "two false tags cancel");
    assert_eq!(plain([(Some(5), 1, BODY), NONE]), "named [2] disputes [] silent []");
    assert_eq!(plain([(Some(5), 1, BODY), (None, 1, 0)]), "named [] disputes [(1, 2)] silent []");
    assert_eq!(plain([(Some(5), 1, BODY), (None, 1, 3 * (MARK + HASH))]), "named [2] disputes [] silent []");
    assert_eq!(plain([(Some(5), 1, BODY - 1), NONE]), "named [] disputes [] silent [2]");
    // A false tag to a helper, in the middle of the batch and on its last message.
    let packed = |at| findings(5, [2, 3], flip(at));
    assert_eq!(packed([NONE, NONE]), "ready");
    for step in [6, 17] {
        assert_eq!(packed([(Some(step), 1, 3 * MARK), NONE]), "named [] disputes [(5, 2)] silent []");
    }
    assert_eq!(packed([(Some(17), 4, 4 * (MARK + HASH)), NONE]), "named [5] disputes [] silent []");
}

#[test]
fn a_round_that_lacks_tags_opens_nothing() {
    let at = |step: Option<usize>, with: Option<Vec<u8>>| {
        findings(4, [0, 0], move |s, machine, message| {
            if (s, machine) == (Some(5), 2) && step.is_none() {
                message[BODY] ^= 1;
            }
            match (&with, (s, machine) == (step, 1)) {
                (Some(bytes), true) => *message = bytes.clone(),
                (None, true) => return false,
                _ => {}
            }
            true
        })
    };
    for step in [Some(7), None] {
        assert_eq!(at(step, None), "named [] disputes [] silent [2]");
        assert_eq!(at(step, Some(vec![3])), "named [] disputes [(2, 3)] silent []");
        assert_eq!(at(step, Some(vec![0; 100])), "named [2] disputes [] silent []");
    }
}

/// An answer to handed tags that is no complaint names its sender, and true tags draw no complaint.
#[test]
fn handed_tags_are_judged() {
    use moulin_majority::sealed::handed;
    let run = record(true, 3, 3, [0, 0]);
    let (group, hand) = (&run.task.group, [vec![], vec![0; 96], vec![]]);
    let answer = |bytes: Option<Vec<u8>>| told(&handed(group, &group.old, &hand, &[None, bytes, None]));
    assert_eq!(answer(Some(vec![3])), "named [] disputes [(2, 3)] silent []");
    assert_eq!(answer(Some(vec![2])), "named [2] disputes [] silent []");
    assert_eq!(answer(Some(vec![])), "named [2] disputes [] silent []");
    let mut tags = [&run.message(5, 1)[..MARK], &run.message(5, 2)[..MARK]].concat();
    assert_eq!(run.again(0, 4).handed(&tags), Abort::OutOfTurn);
    tags[MARK] ^= 1;
    assert_eq!(run.again(0, 4).handed(&tags), Abort::Complaint(3));
}

/// No reply follows a last message, so no tags come in its place.
#[test]
fn a_party_answers_no_tags_after_its_last_message() {
    let run = record(true, 3, 5, [2, 3]);
    assert_eq!(run.again(4, 16).handed(&[0; 4 * MARK]), Abort::Complaint(1));
    assert_eq!(run.again(4, 17).handed(&[0; 4 * MARK]), Abort::OutOfTurn);
    assert_eq!(run.again(4, 17).round(&[]).err(), Some(Abort::OutOfTurn));
    // The further message of a crate above is a last message too.
    let mut holder = run.again(0, 19);
    let Ok(Step::Done(Some(batch), _)) = holder.round(&run.reply(20, 0)) else {
        panic!("the batch is ready")
    };
    assert!(!holder.last(&batch.ch, vec![1]).is_empty());
    assert_eq!(run.again(0, 19).handed(&[0; 2 * MARK]), Abort::Complaint(2));
    assert_eq!(holder.handed(&[0; 2 * MARK]), Abort::OutOfTurn);
}

#[test]
fn one_changed_byte_in_any_round_blames_its_sender_alone() {
    for (n, shape, steps, machine) in [(4, [0, 0], 19, 1), (5, [2, 3], 18, 4)] {
        let (mut world, on) = keyed("sealed", 3, n);
        world.sealed = true;
        let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), 4, shape[0], shape[1]).unwrap();
        for (step, place) in (0..steps).map(|step| (step, if step % 2 == 0 { 50 } else { -1 })) {
            let mut meter = flipping(16, Phase::Offline, step, machine, true, place).0;
            if let Err(found) = world.prepare(&mut meter, &on, 0, task.clone()) {
                assert_sound(&found, &[machine as u8 + 1]);
            } else {
                assert!(step < 3, "step {step}, place {place}");
            }
        }
    }
}

#[test]
fn key_runs_end_on_a_false_tag_and_sign_otherwise() {
    let mut world = World::new(8, harness::seed::Seeds::Fixed("sealed keys"));
    let (old, new) = (world.committee(3, 0, 4), world.committee(3, 4, 4));
    for step in [2, 23, 26] {
        assert!(world.keygen_once(&mut flipping(8, Phase::Keygen, step, 1, true, 0).0, &old, 0).is_err());
    }
    let on = world.keygen(&mut Meter::new(8), &old, 0).ok().unwrap();
    for (step, machine) in [(2, 0), (5, 0), (5, 5)] {
        let mut meter = flipping(8, Phase::Reshare, step, machine, true, 0).0;
        assert!(world.reshare(&mut meter, &on, 0, &[1, 2, 4], &new, 4).is_err());
    }
    let moved = world.reshare(&mut Meter::new(8), &on, 0, &[1, 2, 4], &new, 4).ok().unwrap();
    assert!(world.serve(&mut Meter::new(8), &moved, 4, &mut Selector::new(4, 3, 8), false, 1).unwrap().0 > 0);
}

/// At a length of two bytes, a table of false tags meets most hashes of its own context, and few of another.
#[test]
fn a_table_of_false_tags_serves_one_context() {
    let short = |on: u8, to: u8, tag: &[u8]| tag_hash(&[on; 64], [2, 0], [to, 0], tag)[..2].to_vec();
    let table =
        BTreeMap::from_iter((0..1u32 << 17).map(|x| (short(1, 1, &x.to_le_bytes()), x.to_le_bytes())));
    let met = |on, to| {
        let dues = (0..100u64).map(|x| short(on, to, &x.to_le_bytes()));
        dues.filter(|due| table.get(due).is_some_and(|tag| short(on, to, tag) == *due)).count()
    };
    assert!(met(1, 1) > 70 && met(2, 1) < 3 && met(1, 3) < 3);
}

#[test]
fn a_retired_batch_leaves_nobody_late() {
    let (mut world, on) = keyed("sealed", 3, 3);
    (world.sealed, world.lifetime) = (true, 2);
    let (mut selector, mut meter, task) = (Selector::new(3, 3, 4), Meter::new(6), plain(&on, &[1, 2, 3]));
    assert_eq!(world.serve(&mut meter, &on, 0, &mut selector, false, 1).unwrap().1, 0);
    assert!(meter.of(Phase::Online).begun == 2 && selector.queue().is_empty());
    // A third phase on one batch finds all holders silent.
    let mut batch = world.prepare(&mut meter, &on, 0, task.clone()).ok().unwrap();
    let mut sign =
        |n| world.sign(&mut meter, &mut batch, 0, &task, &[n], b"\0\0m").err().map(|found| told(&found));
    assert_eq!(
        [sign(0), sign(1), sign(2)],
        [None, None, Some("named [] disputes [] silent [1, 2, 3]".into())]
    );
}

/// A reply with a false sum of tags, and the same reply with no sum at all, each with a fitting hash.
fn without_tags(reply: &[u8], size: usize, h: usize) -> [Vec<u8>; 2] {
    let end = reply.len() - HASH * size;
    let (mut wrong, mut bare) = (reply.to_vec(), [&reply[..end - MARK], &reply[end..]].concat());
    wrong[end - 1] ^= 1;
    rehash(&mut wrong, size, h);
    rehash(&mut bare, size, h);
    [wrong, bare]
}

#[test]
fn after_a_false_sum_of_tags_a_key_run_takes_no_reply() {
    let mut world = World::new(6, harness::seed::Seeds::Fixed("sealed key runs"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let (on, made) = recorded(|meter| world.keygen_once(meter, &old, 0).ok().unwrap());
    let source =
        |world: &World, seed, i: usize| Source::new(&seed, world.nodes[i].hedge[..].try_into().unwrap(), 0);
    let kem = |world: &World, i: usize| -> [u8; 64] { world.nodes[i].kem[..].try_into().unwrap() };
    let own = source(&world, world.seeds.get("keygen", 0, 3 * world.count), 0);
    let mut party = KeyGen::start(&old, &kem(&world, 0), &made[&(0, 0, false)], &own).unwrap().0;
    (1..5).for_each(|r| assert_eq!(sent(party.round(&made[&(r, 0, false)])), made[&(r, 0, true)]));
    let [wrong, bare] = without_tags(&made[&(5, 0, false)], 3, 0);
    assert_eq!(
        [party.round(&wrong).err(), party.round(&bare).err()],
        [Some(Abort::FalseTag), Some(Abort::OutOfTurn)]
    );
    let moved = recorded(|meter| world.reshare(meter, &on, 0, &[1, 2, 3], &new, 3).ok().unwrap()).1;
    let own = source(&world, world.seeds.get("reshare", 0, 2 * world.count), 0);
    let share = world.nodes[0].share.as_ref().unwrap();
    let mut party = Reshare::give(share, &new, &kem(&world, 0), &moved[&(0, 0, false)], &own).unwrap().0;
    (1..3).for_each(|r| assert_eq!(sent(party.round(&moved[&(r, 0, false)])), moved[&(r, 0, true)]));
    let [wrong, bare] = without_tags(&moved[&(3, 0, false)], 6, 0);
    assert_eq!(
        [party.round(&wrong).err(), party.round(&bare).err()],
        [Some(Abort::FalseTag), Some(Abort::OutOfTurn)]
    );
}

#[test]
fn a_failed_batch_takes_no_reply() {
    let run = record(true, 3, 3, [0, 0]);
    let (mut party, [wrong, bare]) = (run.again(0, 3), without_tags(&run.reply(4, 0), 3, 0));
    assert_eq!(
        [party.round(&wrong).err(), party.round(&[]).err(), party.round(&bare).err()],
        [Some(Abort::FalseTag), Some(Abort::OutOfTurn), Some(Abort::OutOfTurn)]
    );
}
