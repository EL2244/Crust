//! Whole batches at 3 of 5: honest runs against the nonce in the clear, false values, and refused tasks. Batches run
//! under the sealed layer unless a test says otherwise.
#[path = "../support/run.rs"]
mod run;

use std::sync::Mutex;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::dist::{COORDINATES, THRESHOLDS};
use moulin_core::field::{Fp, P};
use moulin_core::ntt::inverse_each;
use moulin_core::params::{FIPS_LARGE, KeyDist, Params};
use moulin_core::secret::Secret;
use moulin_core::shamir::Fit;
use moulin_lines::batch::{Lines, read_task, sizes, start_unsealed, task};
use moulin_lines::clear::{Signs, nonces};
use moulin_lines::hash::bind;
use moulin_lines::paley::Paley;
use moulin_lines::sealed::{Preparing, start};
use moulin_lines::signs::expand;
use moulin_lines::suite::{Accepted, Of18, Of35, SUITE_18, SUITE_35, Suite};
use moulin_majority::channel::Message;
use moulin_majority::coins::COIN_BITS;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Turn};
use moulin_majority::prepare::{Early, Outputs, Prepare, Program};
use moulin_majority::sealed::{self, MARK, Source, Stop, ZEROS, sealed_task};
use moulin_majority::select::Findings;
use moulin_majority::wire::Landed;
use moulin_majority::{Abort, Step};

use run::{SMALL, Small, Starts};

/// A batch at full size takes about 2 GB, and the wrappers below share their notes, so tests run one after another.
static TURN: Mutex<()> = Mutex::new(());
/// What the spy saw: the dealers' points of all signs by place, the session and the pieces of the coin by dealer.
type Seen = (Vec<(usize, Vec<Fp>)>, Vec<u8>, Vec<Vec<u8>>);
static SEEN: Mutex<Seen> = Mutex::new((Vec::new(), Vec::new(), Vec::new()));
const SET: [u8; 3] = [1, 3, 5];

/// The program, with a note of its signs and its coin.
struct Spy<A>(Lines<A>);

impl<A: Accepted> Program for Spy<A> {
    fn new(task: &Task) -> Self {
        Self(Lines::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (out, group) = (self.0.step(e, landed), &e.ch.group);
        if e.ch.round == 4 && e.ch.is_party() {
            SEEN.lock().unwrap().0.push((e.ch.me, self.0.signs().to_vec()));
        } else if e.ch.round == 5 {
            let mut seen = SEEN.lock().unwrap();
            let pieces = Vec::from_iter(group.dealers().iter().map(|&d| landed.entry(4, d).to_vec()));
            (seen.1, seen.2) = (e.ch.session.to_vec(), pieces);
        } else if e.ch.round == 10 && e.ch.is_party() {
            // Each sign and each mask has had a place of its own.
            let due = sizes(&A::SUITE, &e.task);
            assert_eq!(self.0.next_mask(), due.signs + due.masks);
        }
        out
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl<A: Accepted + Send> Starts for Spy<A> {}

fn keyed() -> (run::majority::World, Shared) {
    let mut world = run::majority::World::new(5, Seeds::Run(11));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    (world, shared)
}

fn share(world: &run::majority::World, j: u8) -> &Share {
    world.nodes[j as usize - 1].share.as_ref().unwrap()
}

/// The values at 0 of three rows of points.
fn open(rows: [&[Fp]; 3]) -> Vec<Fp> {
    Fit::at_zero(&SET, 1).open(&rows.concat()).expect("the points fit degree 1")
}

/// E + r from the signs of one hidden coin, or none if both candidates miss the range.
fn noise_and_mask(signs: &[i8], thresholds: &[u64; 13]) -> Option<u64> {
    let number =
        |from: usize, count: usize| (0..count).map(|j| ((1 + signs[from + j]) as u64 / 2) << j).sum::<u64>();
    let high =
        (0..13).filter(|&u| number(46 * THRESHOLDS[u].0, 46) < thresholds[u]).map(|u| 1 << THRESHOLDS[u].2);
    let noise = high.sum::<u64>() + (0..4).map(|j| number(552 + 31 * j, 31)).sum::<u64>();
    [number(676, 44), number(720, 44)].into_iter().find(|&r| r < P).map(|r| (noise + r) % P)
}

/// An honest batch gives the nonces and coins of the definition, and signatures that stock verifiers accept.
fn honest<A: Accepted + Send>(other_suite: &Suite) {
    let suite = &A::SUITE;
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter, profile) = (keyed(), Meter::new(5), &suite.profile);
    *SEEN.lock().unwrap() = Default::default();
    let (task, mut batch) =
        run::prepare::<Spy<A>>(&mut world, &mut meter, &shared, suite, &SET, 0).ok().unwrap();
    assert_eq!(meter.of(Phase::Offline).rounds, 19);
    let (mut points, session, pieces) = std::mem::take(&mut *SEEN.lock().unwrap());
    assert!(pieces.len() == 3 && pieces.iter().all(|piece| piece.len() == 64));
    points.sort_by_key(|row| row.0);
    let signs =
        Vec::from_iter(open([&points[0].1, &points[1].1, &points[2].1]).iter().map(|s| s.centred() as i8));
    assert!(signs.len() == profile.signs() + COIN_BITS * task.attempts && signs.iter().all(|s| s * s == 1));
    let (paley, secret) = (Paley::new(profile.lines()), signs[..profile.signs()].to_vec());
    let mut clear = Signs { secret, public: expand(profile, &session, &pieces.concat()) };
    let due = nonces(profile, &paley, &clear);
    clear.public = expand(profile, &session, &Vec::from_iter(pieces.iter().rev().flatten().copied()));
    let (other, mut differs) = (nonces(profile, &paley, &clear), 0);
    for i in 0..task.attempts {
        let coin = &signs[profile.signs() + COIN_BITS * i..][..COIN_BITS];
        let held = SET.map(|j| world.nodes[j as usize - 1].batch.as_ref().unwrap().attempts[i].as_ref());
        let Some(sum) = noise_and_mask(coin, &suite.thresholds) else {
            assert!(held.iter().all(|attempt| attempt.is_none()));
            continue;
        };
        let mut nonce = open(held.map(|attempt| &attempt.unwrap().statistic[..COORDINATES]));
        inverse_each(&mut nonce);
        let nonce = Vec::from_iter(nonce.iter().map(|x| x.centred()));
        assert_eq!(nonce, due[COORDINATES * i..COORDINATES * (i + 1)]);
        assert_eq!(open(held.map(|attempt| &attempt.unwrap().coin[..1]))[0].value(), sum);
        // Controls: the pieces in another order give other nonces, and the thresholds of the other suite give other noise.
        assert_ne!(nonce, other[COORDINATES * i..COORDINATES * (i + 1)]);
        differs += (noise_and_mask(coin, &other_suite.thresholds) != Some(sum)) as usize;
    }
    assert!(differs > 0);
    let (spent, signed) = run::spend(&mut world, &mut meter, &shared, &task, &mut batch, usize::MAX)
        .ok()
        .expect("honest parties");
    // An attempt signs with a chance near 0.57, and four deviations are 0.13.
    assert!(
        spent == task.attempts && (signed as f64 / spent as f64 - 0.57).abs() < 0.13,
        "{signed} of {spent}"
    );
}

#[test]
fn an_honest_batch_of_35_directions_follows_the_definition() {
    honest::<Of35>(&SUITE_18);
}

#[test]
fn an_honest_batch_of_18_directions_follows_the_definition() {
    honest::<Of18>(&SUITE_35);
}

fn named(found: Findings) -> (Vec<u8>, Vec<(u8, u8)>, Vec<u8>) {
    (found.cheaters, found.disputes, found.silent)
}

/// Party 3 flips these bits of one byte in its message of this round, counted from the start or from the end of the
/// inner message, which the layer's stream passes on. It gives the count of rounds, where the findings must name party
/// 3, and none if the batch passed. A disclosure is a round. The seeds are those of the honest batch.
fn cheat<A: Accepted + Send>(round: usize, byte: isize, bits: u8) -> Option<u64> {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
    meter.tamper(move |hop, mut message| {
        if hop.from_party && hop.party == 2 && hop.step + 1 == round {
            let head = if round >= 3 { 2 * MARK + ZEROS } else { 0 };
            let at = head + byte.rem_euclid((message.len() - head) as isize) as usize;
            message[at] ^= bits;
        }
        Some(message)
    });
    let found = run::prepare::<Lines<A>>(&mut world, &mut meter, &shared, &A::SUITE, &SET, 0).err()?;
    assert_eq!(named(found), (vec![3], vec![], vec![]));
    assert!(world.nodes.iter().all(|node| node.batch.is_none()));
    Some(meter.of(Phase::Offline).rounds)
}

/// The changed sum is no square in half of all cases, which shows at once. Else it gives a false sign.
#[test]
fn a_false_square_is_no_square_or_fails_the_check() {
    let ends = Vec::from_iter((0..24).map(|j| cheat::<Small>(3, 11 * j, 1)));
    assert!(ends.contains(&Some(4)) && ends.contains(&Some(17)));
    assert!(ends.iter().all(|end| matches!(end, Some(4 | 17))));
    assert_eq!(cheat::<Small>(0, 0, 1), None);
}

/// An entry, a nonce, a correlation, a product of a hidden coin and a tied value.
#[test]
fn a_false_value_fails_the_check() {
    for (round, byte) in [(5, 5_500), (6, 5_500), (7, 5_500), (8, 0), (9, 0), (10, 44), (10, -6)] {
        assert_eq!(cheat::<Small>(round, byte, 1), Some(17), "round {round}");
    }
}

/// The last nonce of a whole block.
#[test]
fn a_false_value_fails_the_check_at_full_size() {
    let last = 11 * (SUITE_18.profile.coordinates() as isize / 2 - 1);
    assert_eq!(cheat::<Of18>(6, last, 1), Some(17));
}

/// An opened bit [r < P] that is neither 0 nor 1 ends the batch at once.
#[test]
fn a_false_bit_ends_the_batch_in_round_10() {
    assert_eq!(cheat::<Small>(10, 0, 16), Some(11));
}

/// A piece that misses its binding hash names its dealer with no disclosure, before any public sign is read.
#[test]
fn a_false_piece_names_its_dealer() {
    assert_eq!(cheat::<Small>(4, -1, 1), Some(4));
    assert_eq!(cheat::<Small>(4, -64, 1), Some(4));
}

/// Where the binding hash begins in the message of round 2, and the lists of hashes that each party read in round 3.
static BIND_AT: Mutex<usize> = Mutex::new(0);
static LISTS: Mutex<Vec<(usize, Vec<u8>)>> = Mutex::new(Vec::new());
/// The pieces in the messages of round 4, by place.
static PIECES: Mutex<Vec<(usize, Vec<u8>)>> = Mutex::new(Vec::new());

/// The program, with these notes.
struct Probe<A>(Lines<A>);

impl<A: Accepted> Program for Probe<A> {
    fn new(task: &Task) -> Self {
        Self(Lines::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let out = self.0.step(e, landed)?;
        if e.ch.round == 2 && e.ch.is_party() && e.ch.me == 1 {
            let (fields, entries) = out.as_ref().expect("a message");
            let before = (0..2).map(|n| entries[n].len() + fields[n].tags(e.ch.me)).sum();
            *BIND_AT.lock().unwrap() = before;
        } else if e.ch.round == 3 && e.ch.is_party() {
            let list = Vec::from_iter(e.ch.group.dealers().iter().flat_map(|&d| landed.entry(2, d).to_vec()));
            LISTS.lock().unwrap().push((e.ch.me, list));
        } else if e.ch.round == 4 && e.ch.is_party() {
            PIECES.lock().unwrap().push((e.ch.me, out.as_ref().expect("a message").1[4].to_vec()));
        }
        Ok(out)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl<A: Accepted + Send> Starts for Probe<A> {}

/// A binding hash changed in flight in round 2 ends the batch before any piece opens: the list of round 2 stands in the
/// common part, so its sender reads its own entry changed and stops. The twin changes nothing and passes.
#[test]
fn a_changed_binding_hash_ends_the_batch_before_any_piece() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    for lie in [true, false] {
        let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
        PIECES.lock().unwrap().clear();
        meter.tamper(move |hop, mut message| {
            if lie && hop.from_party && hop.party == 2 && hop.step + 1 == 2 {
                message[*BIND_AT.lock().unwrap() + 100] ^= 1;
            }
            Some(message)
        });
        let ran = run::prepare::<Probe<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0);
        let formed = std::mem::take(&mut *PIECES.lock().unwrap()).len();
        if !lie {
            assert!(ran.is_ok() && formed == 3, "the probe notes each piece of an honest run");
            continue;
        }
        assert_eq!(formed, 0);
        let found = ran.err().expect("ended");
        assert_eq!(named(found), (vec![], vec![], vec![3]));
        assert!(meter.of(Phase::Offline).rounds <= 3, "no round 4 is answered");
    }
}

/// A reply to round 2 that shows party 3 another list of binding hashes than the others see ends the batch before any
/// piece leaves a party. The echo of round 3 catches it, and under the layer no message of round 3 opens. The change
/// is one byte of the first hash, as the lists read in round 3 show.
#[test]
fn two_lists_of_hashes_end_the_batch_before_any_piece() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    for sealed in [true, false] {
        let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
        world.sealed = sealed;
        LISTS.lock().unwrap().clear();
        PIECES.lock().unwrap().clear();
        let mut first = Vec::new();
        meter.tamper(move |hop, mut message| {
            // Party 1's message of round 2 holds the first hash of the list, at the place that the probe noted.
            if hop.from_party && hop.party == 0 && hop.step + 1 == 2 {
                let at = *BIND_AT.lock().unwrap();
                first = message[at..at + 192].to_vec();
            }
            // The reply to round 2 reaches the parties as the input of round 3.
            if !hop.from_party && hop.party == 2 && hop.step + 1 == 3 {
                let at = message.windows(192).position(|w| w == first).expect("the first hash in the reply");
                message[at] ^= 1;
            }
            Some(message)
        });
        let ran = run::prepare::<Probe<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0);
        let found = ran.err().expect("ended");
        assert!(!found.disputes.is_empty() && world.nodes.iter().all(|node| node.batch.is_none()));
        assert!(PIECES.lock().unwrap().is_empty(), "no party formed its message of round 4");
        let mut lists = std::mem::take(&mut *LISTS.lock().unwrap());
        lists.sort_by_key(|row| row.0);
        assert!(lists.len() == 3 && lists[0].1 == lists[2].1, "parties 1 and 5 read one list");
        let differ = Vec::from_iter((0..lists[0].1.len()).filter(|&b| lists[0].1[b] != lists[1].1[b]));
        assert_eq!(differ, vec![0], "party 3 read the first hash with its first byte changed");
    }
}

/// A coordinator that colludes with dealer 3 shows parties 1 and 5 another piece. Each stops on its own test, before
/// its message of round 5.
#[test]
fn each_party_tests_the_pieces() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    for (sealed, lie) in [(true, true), (false, true), (true, false), (false, false)] {
        let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
        world.sealed = sealed;
        PIECES.lock().unwrap().clear();
        meter.tamper(move |hop, mut message| {
            if lie && !hop.from_party && hop.party != 2 && hop.step + 1 == 5 {
                let pieces = PIECES.lock().unwrap();
                let piece = &pieces.iter().find(|row| row.0 == 1).expect("the piece of party 3").1;
                let at = message.windows(64).position(|w| w == piece).expect("the piece in the reply");
                message[at] ^= 1;
            }
            Some(message)
        });
        let ran = run::prepare::<Probe<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0);
        let stops = SET.map(|j| world.nodes[j as usize - 1].aborted);
        if lie {
            assert_eq!(stops, [Some(Abort::Inconsistent), None, Some(Abort::Inconsistent)]);
            assert_eq!(named(ran.err().expect("ended")), (vec![], vec![], vec![1, 5]));
            assert_eq!(meter.of(Phase::Offline).rounds, 5);
        } else {
            assert!(ran.is_ok() && stops == [None; 3]);
        }
    }
}

/// The lies that party 3 has yet to tell: the round, the field, and the entry that takes the place of its own.
static LIES: Mutex<Vec<(usize, usize, Vec<u8>)>> = Mutex::new(Vec::new());
/// The last lie that it told.
static TOLD: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// A corrupt party 3. It changes an entry before it sends, so its own test of the reply passes. Each lie is told once,
/// so the coordinator's replay runs the honest program. An empty lie is the hash of the piece that round 4 will list,
/// and a lie of one byte changes the last byte of the true entry.
struct Liar<A>(Lines<A>);

impl<A: Accepted> Program for Liar<A> {
    fn new(task: &Task) -> Self {
        Self(Lines::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (mut out, mut lies) = (self.0.step(e, landed)?, LIES.lock().unwrap());
        if e.ch.me == 1 && lies.first().is_some_and(|lie| lie.0 == e.ch.round) {
            let (_, field, mut entry) = lies.remove(0);
            if entry.is_empty() {
                entry = bind(&e.ch.session, e.ch.group.number(1), &lies[0].2);
            } else if let [bits] = entry[..] {
                entry = out.as_ref().expect("a message").1[field].to_vec();
                *entry.last_mut().unwrap() ^= bits;
            }
            *TOLD.lock().unwrap() = entry.clone();
            out.as_mut().expect("a message").1[field] = Secret::new(entry);
        }
        Ok(out)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl<A: Accepted + Send> Starts for Liar<A> {}

/// The count of rounds, where the findings must name party 3, and none if the batch passed.
fn lie(lies: Vec<(usize, usize, Vec<u8>)>) -> Option<u64> {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
    *LIES.lock().unwrap() = lies;
    let ran = run::prepare::<Liar<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0);
    assert!(LIES.lock().unwrap().is_empty(), "each lie was told");
    let found = ran.err()?;
    assert_eq!(named(found), (vec![3], vec![], vec![]));
    Some(meter.of(Phase::Offline).rounds)
}

/// A dealer cannot choose its piece in round 4. Without the test against the hash this batch passes on another coin.
#[test]
fn a_dealer_is_bound_to_its_piece() {
    assert_eq!(lie(vec![(4, 4, vec![7; 64])]), Some(4));
    assert_eq!(lie(vec![(2, 2, vec![7; 192])]), Some(4));
    assert_eq!(lie(vec![(2, 2, vec![1])]), Some(4), "the last byte of the hash counts");
    assert_eq!(lie(vec![]), None);
}

/// All parties hold a hash of dealer 3 that is false in its last byte alone, while the coordinator holds the true one
/// and so lets the piece pass. Each party must compare the whole hash.
#[test]
fn each_party_reads_the_whole_hash() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    for (bits, stop) in [(1, Some(Abort::Inconsistent)), (0, None)] {
        let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
        world.sealed = false;
        *LIES.lock().unwrap() = vec![(2, 2, vec![bits])];
        meter.tamper(move |hop, mut message| {
            if (hop.from_party, hop.party, hop.step) == (true, 2, 1)
                || (hop.from_party, hop.step) == (false, 2)
            {
                run::flip_after(&mut message, &TOLD.lock().unwrap()[..191], bits);
            }
            Some(message)
        });
        let ran = run::prepare::<Liar<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0);
        assert_eq!(SET.map(|j| world.nodes[j as usize - 1].aborted), [stop; 3]);
        assert_eq!(
            (ran.is_ok(), meter.of(Phase::Offline).rounds),
            if bits == 0 { (true, 19) } else { (false, 5) }
        );
    }
}

/// A dealer may bind itself in round 2 to a piece that its seeds do not give. The batch passes, on one coin.
#[test]
fn a_dealer_may_choose_its_piece_before_any_piece_opens() {
    assert_eq!(lie(vec![(2, 2, vec![]), (4, 4, vec![7; 64])]), None);
}

/// A message of round 4 that lacks the piece has a false form, which names its sender.
#[test]
fn a_message_without_its_piece_names_its_dealer() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
    meter.tamper(|hop, mut message| {
        if hop.from_party && hop.party == 2 && hop.step + 1 == 4 {
            message.truncate(message.len() - 64);
        }
        Some(message)
    });
    let found =
        run::prepare::<Lines<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0).err().expect("ended");
    assert_eq!(named(found), (vec![3], vec![], vec![]));
}

/// A dealer that withholds its piece is silent in round 4, and the batch ends before the commit point.
#[test]
fn a_withheld_piece_ends_the_batch() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(), Meter::new(5));
    meter.tamper(
        |hop, message| {
            if hop.from_party && hop.party == 2 && hop.step + 1 == 4 { None } else { Some(message) }
        },
    );
    let found =
        run::prepare::<Lines<Small>>(&mut world, &mut meter, &shared, &SMALL, &SET, 0).err().expect("ended");
    assert_eq!(named(found), (vec![], vec![], vec![3]));
    assert!(world.nodes.iter().all(|node| node.batch.is_none()));
}

/// Majority Moulin's own coordinator runs the batch too. It names a false piece only by a replay, so a dealer that withholds
/// its disclosure is silent there. A host should lead a block by this crate's coordinator, which names the sender of
/// a false piece at once.
#[test]
fn the_coordinator_of_moulin_majority_gives_the_same_replies() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let (world, shared) = keyed();
    for (lie, withholds) in [(false, false), (true, true), (true, false)] {
        *LIES.lock().unwrap() = if lie { vec![(4, 4, vec![7; 64])] } else { vec![] };
        let task = task(&shared, &SET, &SMALL).unwrap();
        let (mut own, bytes) =
            Preparing::<Lines<Small>>::start(&shared, task.clone(), &SMALL, [[1; 64]; 2], true);
        let (mut other, same) = sealed::Preparing::<Lines<Small>>::start(&shared, task, [[1; 64]; 2], true);
        let start =
            |j| Liar::<Small>::start(share(&world, j), &same, &SMALL, &[j; 64], Some(&[0; 64]), 3).unwrap();
        let (mut parties, mut messages): (Vec<_>, Vec<_>) =
            SET.iter().map(|&j| start(j)).map(|(p, m)| (p, Some(m))).unzip();
        assert_eq!(bytes, same);
        let mut rounds = 1;
        let last = loop {
            let turns = (own.round(&messages), other.round(&messages));
            let (Ok(Turn::Reply(reply)), Ok(Turn::Reply(due))) = turns else { break turns };
            for (p, party) in parties.iter_mut().enumerate() {
                assert!(reply.to(p) == due.to(p));
                let Ok(Step::Send(message)) = party.round(&reply.to(p)) else { panic!("the party goes on") };
                messages[p] = Some(message);
            }
            rounds += 1;
        };
        assert_eq!(rounds, if lie { 4 } else { 19 });
        if let (Ok(Turn::Done(batch, reply)), Ok(Turn::Done(_, due))) = last {
            let Ok(Step::Done(Some(held), _)) = parties[0].round(&reply.to(0)) else { panic!("a batch") };
            assert!(reply.to(0) == due.to(0) && batch.ch.view == held.ch.view);
        } else {
            assert!(lie && matches!(last.0, Err(Stop::Failed(Failure::Found(_)))));
            assert!(matches!(last.1, Err(Stop::Failed(Failure::Disclose))));
            let mut shown = Vec::from_iter(parties.into_iter().map(|party| party.disclose()));
            shown[1] = shown[1].take().filter(|_| !withholds);
            let due = if withholds { (vec![], vec![], vec![3]) } else { (vec![3], vec![], vec![]) };
            assert_eq!(named(other.identify(&shown)), due);
        }
    }
}

#[test]
fn a_task_names_its_suite() {
    let (_, shared) = keyed();
    let bytes = task(&shared, &SET, &SUITE_35).unwrap().write();
    assert!(read_task(&bytes, &shared, &SUITE_35).is_some());
    assert!(read_task(&bytes, &shared, &SUITE_18).is_none() && Task::read_batch(&bytes, &shared).is_none());
    let plain = Task::batch(&shared, &SET, 32, 0, 0).unwrap().write();
    assert!(Task::read_batch(&plain, &shared).is_some() && read_task(&plain, &shared, &SUITE_35).is_none());
    assert!(task(&shared, &SET[..2], &SUITE_35).is_none());
    for cut in 0..bytes.len() {
        assert!(read_task(&bytes[..cut], &shared, &SUITE_35).is_none());
    }
}

/// The answer of party 1 to reply 1, where it runs the program of the suite A on a task under the small suite.
fn second_message<A: Accepted>(
    world: &run::majority::World,
    shared: &Shared,
    task: Task,
) -> Result<(), Abort> {
    let start = |j| Prepare::<Lines<Small>>::start_on(share(world, j), task.clone(), &[j; 64]).unwrap().1;
    let first = SET.map(|j| Some(start(j)));
    let (mut party, _) = Prepare::<Lines<A>>::start_on(share(world, 1), task.clone(), &[1; 64]).unwrap();
    let mut coordinator = Preparing::<Lines<Small>>::start(shared, task, &SMALL, [[0; 64]; 2], false).0;
    let Ok(Turn::Reply(reply)) = coordinator.round(&first) else { panic!("the coordinator replies") };
    party.round(&reply.to(0)).map(|_| ())
}

/// The number, profile and thresholds of the small suite, with another window and other dithers.
struct Twin;

impl moulin_lines::suite::Testing for Twin {}

impl Accepted for Twin {
    const SUITE: Suite = Suite { params: Params { id: 4, ..SUITE_18.params }, ..SMALL };
}

#[test]
fn a_party_runs_only_under_the_suite_that_it_accepts() {
    let (world, shared) = keyed();
    let small = task(&shared, &SET, &SMALL).unwrap();
    assert_eq!(second_message::<Small>(&world, &shared, small.clone()), Ok(()));
    assert_eq!(second_message::<Of35>(&world, &shared, small.clone()), Err(Abort::Task));
    assert_eq!(second_message::<Of18>(&world, &shared, small.clone()), Err(Abort::Task));
    assert_eq!(second_message::<Twin>(&world, &shared, small.clone()), Err(Abort::Task));
    let (bytes, source) = (sealed_task(small).write(), Source::new(&[1; 64], &[2; 64], 0));
    assert!(start::<Small>(share(&world, 1), &bytes, &source, 3).is_ok());
    assert_eq!(start::<Of35>(share(&world, 1), &bytes, &source, 3).err(), Some(Abort::Task));
    // The bytes of a task hold the number alone, so two suites must not share one.
    assert!(start::<Twin>(share(&world, 1), &bytes, &source, 3).is_ok());
}

/// Each call takes the task of its own form, on a set within the caller's bound, for a share with its pair keys.
#[test]
fn start_refuses_other_forms_large_sets_and_bare_shares() {
    let (mut world, shared) = keyed();
    let (small, mut share) =
        (task(&shared, &[1, 2, 3, 5], &SMALL).unwrap(), world.nodes[0].share.take().unwrap());
    let bytes = [sealed_task(small.clone()).write(), small.write()];
    let source = Source::new(&[1; 64], &[2; 64], 0);
    let starts = |share: &Share, form: usize, most| {
        [
            start::<Small>(share, &bytes[form], &source, most).err(),
            start_unsealed::<Small>(share, &bytes[form], &[1; 64], most).err(),
        ]
    };
    let no = Some(Abort::Task);
    assert_eq!((starts(&share, 0, 4), starts(&share, 1, 4)), ([None, no], [no, None]));
    assert_eq!((starts(&share, 0, 3), starts(&share, 1, 3)), ([no; 2], [no; 2]));
    share.pair_keys.clear();
    assert_eq!((starts(&share, 0, 4), starts(&share, 1, 4)), ([no; 2], [no; 2]));
}

/// A sharing of another protocol on the same engine has no task.
#[test]
fn a_task_needs_a_key_of_moulin_majority() {
    let (_, mut shared) = keyed();
    let (bytes, mut form) = (shared.committee.bytes().to_vec(), shared.committee.form().clone());
    shared.committee = Committee::with(&bytes, form.clone()).unwrap();
    assert!(task(&shared, &SET, &SMALL).is_some());
    form.version = b"another".to_vec();
    shared.committee = Committee::with(&bytes, form).unwrap();
    assert!(task(&shared, &SET, &SMALL).is_none());
}

/// A suite needs a number of one byte, and must read the key as majority Moulin made it.
#[test]
fn a_task_needs_a_suite_that_fits_the_key() {
    let (_, shared) = keyed();
    let forms = |change: fn(&mut Params)| {
        let mut suite = SMALL;
        change(&mut suite.params);
        [task(&shared, &SET, &suite), moulin_lines::packed::task(&shared, &[1, 2, 3, 4, 5], &suite, 2, 3)]
            .map(|task| task.is_some())
    };
    assert_eq!(forms(|p| p.id = 255), [true; 2]);
    assert_eq!(forms(|p| p.id = 256 + 4), [false; 2]);
    assert_eq!(forms(|p| p.key = KeyDist::Wide), [false; 2]);
    assert_eq!(forms(|p| p.scales = FIPS_LARGE.scales), [false; 2]);
    assert_eq!(forms(|p| p.lifts = FIPS_LARGE.lifts), [false; 2]);
    assert_eq!(forms(|p| p.caps[1] += 1), [false; 2]);
}

#[test]
fn the_program_refuses_a_task_of_another_form() {
    let (world, shared) = keyed();
    let deals = |change: fn(&mut Task)| {
        let mut task = task(&shared, &SET, &SMALL).unwrap();
        change(&mut task);
        let start =
            |j| Prepare::<Lines<Small>>::start_on(share(&world, j), task.clone(), &[j; 64]).unwrap().1;
        let first = SET.map(|j| Some(start(j)));
        sealed::Preparing::<Lines<Small>>::start(&shared, task, [[0; 64]; 2], false).0.round(&first).is_ok()
    };
    assert!(deals(|_| ()));
    assert!(!deals(|task| task.parts[0][0] ^= 1));
    assert!(!deals(|task| task.parts[7][0] = 35));
    assert!(!deals(|task| drop(task.parts.pop())));
    assert!(!deals(|task| task.parts.push(b"sealed".to_vec())));
    assert!(!deals(|task| task.params.window[0] += 1));
    assert!(!deals(|task| task.attempts = 8));
    assert!(!deals(|task| task.audits = 2));
    assert!(!deals(|task| task.group.k = 2));
}

#[test]
fn each_threshold_is_the_nearest_integer() {
    let nearest = |thresholds: [u64; 13], variance: u64| {
        let (scale, full) = (6.0 * variance as f64, 2f64.powi(46));
        let top = (-(2f64.powi(42)) / scale).exp();
        let due = |u: usize| match u {
            11 => full * (top + top * top) / (1.0 + top + top * top),
            12 => full * top * top / (1.0 + top + top * top),
            _ => full / (1.0 + (2f64.powi(31 + u as i32) / scale).exp()),
        };
        (0..13).all(|u| (thresholds[u] as f64 - due(u)).abs() < 0.5)
    };
    for suite in [SUITE_18, SUITE_35] {
        assert!(nearest(suite.thresholds, suite.profile.variance));
        for (u, up) in (0..13).flat_map(|u| [(u, true), (u, false)]) {
            let mut moved = suite.thresholds;
            moved[u] = if up { moved[u] + 1 } else { moved[u] - 1 };
            assert!(!nearest(moved, suite.profile.variance));
        }
    }
}
