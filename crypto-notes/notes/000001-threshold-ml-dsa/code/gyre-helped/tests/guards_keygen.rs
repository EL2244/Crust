//! The guards of key generation, one property for each test: what the coordinator cannot change, split, replay or
//! read. Each refusal stands beside a twin that passes, and each reading that must fail stands beside the same
//! reading with the keys that open it.
#[path = "support/builds.rs"]
mod builds;

use gyre_helped::deal::{deal, dealings};
use gyre_helped::engine::{self, Helper};
use gyre_helped::ext::{CIPHERTEXT_BYTES, KEY_BYTES, decapsulate, encapsulate, kem_key};
use gyre_helped::extension::{F11, F16};
use gyre_helped::field::{Q, add, centre, inverse, mul, neg, pow, sub};
use gyre_helped::hash::{self, Digest};
use gyre_helped::key::{HolderKey, N1};
use gyre_helped::keycircuit::{COINS, FRESH, KeyCircuit, RHO_DRAWS, Sigmas, TRIT_DRAWS};
use gyre_helped::keygen::{Committee, K_VALUES, Next, Party, Step, first_message, parties, relay};
use gyre_helped::levels::{self, BLIND, Refusal, Use};
use gyre_helped::links::{Linking, Links, pair_key, route_first, route_second};
use gyre_helped::pack::{Geometry, dot, invert, point, weights};
use gyre_helped::shows::{Fresh, Kind, Out, Program, Show};
use gyre_helped::wire::{Abort, Reader, Writer};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

/// A change of party p's reply or message, which sees the step at which the party takes the message.
type Tamper<'a> = dyn FnMut(usize, Step, Vec<u8>) -> Vec<u8> + 'a;

/// The task of every run.
const TASK: [u8; 32] = [5; 32];
/// The helpers of a run, unless a test names others: three, one corrupt at most, so that each sharing is a line.
const M: usize = 3;

/// Setting B with three helpers, one lane, and N holders of whom two sign.
fn committee(holders: usize) -> Committee {
    Committee::setting_b(holders, 2, M, 1, 1, 1).unwrap()
}

/// Party p's lasting decapsulation seed.
fn own(p: usize) -> [u8; 64] {
    [p as u8 + 1; 64]
}

/// The same seed with its last byte changed. That half of the seed does not enter the encapsulation key.
fn own_changed(p: usize) -> [u8; 64] {
    let mut seed = own(p);
    seed[63] ^= 1;
    seed
}

/// The lasting seed of each party.
type Lasting = fn(usize) -> [u8; 64];

/// The authentic encapsulation keys of n parties.
fn keys(n: usize) -> Vec<Vec<u8>> {
    (0..n).map(|p| kem_key(&own(p))).collect()
}

/// A fresh seed for each party.
fn seeds(c: &Committee, from: u8) -> Vec<[u8; 32]> {
    (0..c.parties()).map(|p| [from + p as u8; 32]).collect()
}

/// A key generation that has ended or waits: its parties, their results and the messages that are due.
struct Run {
    parties: Vec<Party>,
    results: Vec<Result<(), Abort>>,
    due: Next,
}

impl Run {
    /// The parties before the first message.
    fn new(c: &Committee, own: Lasting, seeds: &[[u8; 32]]) -> Run {
        let n = c.parties();
        let parties = (0..n).map(|p| Party::new(c, p, &TASK, keys(n), &own(p), &seeds[p]).unwrap()).collect();
        Run { parties, results: vec![Ok(()); n], due: first_message(c, &TASK) }
    }

    /// Goes on until helper 0 waits at the step, a party refuses or no message is due.
    fn until(&mut self, c: &Committee, stop: Step, reply: &mut Tamper, message: &mut Tamper) {
        while self.parties[0].step() != stop && self.results.iter().all(|r| r.is_ok()) {
            let mut replies = vec![Vec::new(); c.parties()];
            for p in 0..c.parties() {
                if let Some(m) = self.due[p].take() {
                    let step = self.parties[p].step();
                    match self.parties[p].round(&message(p, step, m)) {
                        Ok(r) => replies[p] = reply(p, step, r),
                        Err(e) => self.results[p] = Err(e),
                    }
                }
            }
            if replies[0].is_empty() {
                return;
            }
            if self.results.iter().all(|r| r.is_ok()) {
                self.due = relay(c, &replies).unwrap();
            }
        }
    }

    /// The message that is due to party p.
    fn due(&self, p: usize) -> &[u8] {
        self.due[p].as_ref().unwrap()
    }

    /// The holders' keys of a run that is done.
    fn holder_keys(&mut self, c: &Committee) -> Vec<HolderKey> {
        (0..c.holders).map(|j| self.parties[c.holder_party(j)].holder_key().unwrap()).collect()
    }

    /// Whether every party holds its keys.
    fn done(&self) -> bool {
        self.parties.iter().all(|p| p.step() == Step::Done)
    }
}

/// No change.
fn same(_: usize, _: Step, bytes: Vec<u8>) -> Vec<u8> {
    bytes
}

/// A run from the start until helper 0 waits at the step.
fn run(c: &Committee, seeds: &[[u8; 32]], stop: Step, reply: &mut Tamper, message: &mut Tamper) -> Run {
    let mut out = Run::new(c, own, seeds);
    out.until(c, stop, reply, message);
    out
}

/// A count and then that many lists.
fn read_lists(bytes: &[u8]) -> Vec<Vec<u32>> {
    let mut r = Reader::new(bytes);
    let n = r.number(64).unwrap();
    let lists = (0..n).map(|_| r.list(1 << 20).unwrap()).collect();
    r.end().unwrap();
    lists
}

fn write_lists(lists: &[Vec<u32>]) -> Vec<u8> {
    let mut w = Writer::new();
    w.number(lists.len());
    for l in lists {
        w.values(l);
    }
    w.finish()
}

/// Column by column, the values at x of lists held by the given parties.
fn columns_at(x: u32, parties: &[usize], lists: &[&[u32]], n: usize) -> Vec<u32> {
    let nodes: Vec<u32> = parties.iter().map(|&p| point(p)).collect();
    let w = weights(&nodes, &[x]).remove(0);
    (0..n).map(|v| dot(&w, &lists.iter().map(|l| l[v]).collect::<Vec<_>>())).collect()
}

fn columns_at_zero(parties: &[usize], lists: &[&[u32]], n: usize) -> Vec<u32> {
    columns_at(0, parties, lists, n)
}

/// The places at which two lists agree.
fn agree(a: &[u32], b: &[u32]) -> usize {
    a.iter().zip(b).filter(|(x, y)| x == y).count()
}

/// Whether two lists agree at neither end of the shorter one and at one place at most. Chance explains one place:
/// unrelated lists of 10,000 values agree somewhere in about one case in 800.
fn unrelated(a: &[u32], b: &[u32]) -> bool {
    let last = a.len().min(b.len()) - 1;
    agree(a, b) < 2 && a[0] != b[0] && a[last] != b[last]
}

/// The links of n parties, as each party forms them in a run on these lasting and fresh seeds.
fn links_of(c: &Committee, own: Lasting, seeds: &[[u8; 32]]) -> Vec<Links> {
    let mut linking = linkings(&run_name(c), own, seeds);
    let (_, second) = link_messages(&mut linking);
    let to = route_second(&second, 0).unwrap();
    (0..seeds.len()).map(|p| linking[p].third(&to[p]).unwrap()).collect()
}

fn linkings(name: &Digest, own: Lasting, seeds: &[[u8; 32]]) -> Vec<Linking> {
    let n = seeds.len();
    (0..n).map(|p| Linking::new(p, name, keys(n), &own(p), &seeds[p], &[0; 32]).unwrap()).collect()
}

/// The first and second messages of all parties, with an honest coordinator.
fn link_messages(linking: &mut [Linking]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let first: Vec<Vec<u8>> = linking.iter_mut().map(|l| l.first().unwrap()).collect();
    let to = route_first(&first, 0).unwrap();
    let second = (0..linking.len()).map(|p| linking[p].second(&to[p]).unwrap()).collect();
    (first, second)
}

/// The public name of a run, which hashes the task, the shape and all authentic keys.
fn run_name(c: &Committee) -> Digest {
    let listed = hash::digest(b"gyre-helped/parties", &[&keys(c.parties()).concat()]);
    let mut shape: Vec<u8> = c.shape().iter().flat_map(|&x| (x as u32).to_le_bytes()).collect();
    shape.push(c.shared as u8);
    hash::digest(b"gyre-helped/keygen", &[&TASK, &shape, &listed])
}

/// Holder j adds lies[v] e(x) to its level of value v, for the line e with e(0) = 1 that vanishes at its seeded
/// helper. The level keeps its degree and misses K_j by lies[v] at the lane.
fn lie_in_level(c: &Committee, j: usize, lies: &[u32], dealing: Vec<u8>) -> Vec<u8> {
    let seeded = point(c.seeds(c.holder_party(j))[0]);
    let mut lists = read_lists(&dealing[1..]);
    for a in 0..M {
        let e = mul(sub(seeded, point(a)), inverse(seeded));
        for v in 0..lies.len() {
            if !lists[a].is_empty() {
                lists[a][2 * v + 1] = add(lists[a][2 * v + 1], mul(lies[v], e));
            }
        }
    }
    [&dealing[..1], &write_lists(&lists)[..]].concat()
}

/// A change of replies in which holder j's dealing carries lies[j].
fn lying<'a>(c: &'a Committee, lies: &'a [Vec<u32>]) -> impl FnMut(usize, Step, Vec<u8>) -> Vec<u8> + 'a {
    move |p, step, b| {
        if step == Step::Ciphers && p >= M && p - M < lies.len() {
            lie_in_level(c, p - M, &lies[p - M], b)
        } else {
            b
        }
    }
}

/// The lists of lines through 0 at the lane and through helper p's own points: each fits, and holds p's true list.
fn through_own_points(lists: &[Vec<u32>], p: usize) -> Vec<Vec<u32>> {
    let scale = |a: usize| mul(point(a), inverse(point(p)));
    (0..M).map(|a| lists[p].iter().map(|v| mul(*v, scale(a))).collect()).collect()
}

// The coordinator gives each helper a list of coin points of its own, which fits and holds that helper's true
// points, with the value 0 at the lane for all. Each helper's own tests pass, so that it reaches the echo on the
// digest, which refuses the split before any combination opens. The twin writes the true lists anew.
#[test]
fn a_coin_split_through_each_true_point_fails_an_echo() {
    let c = committee(2);
    for split in [true, false] {
        let (mut echoed, mut opened) = (0, false);
        let mut forge = |p: usize, step: Step, b: Vec<u8>| {
            echoed += (step == Step::CoinEcho) as usize;
            opened |= step == Step::Form;
            if step != Step::Coin {
                return b;
            }
            let lists = read_lists(&b);
            write_lists(&if split { through_own_points(&lists, p) } else { lists })
        };
        let out = run(&c, &seeds(&c, 100), Step::Done, &mut same, &mut forge);
        assert_eq!(echoed, M, "the lists pass each helper's own tests");
        if split {
            assert_eq!(out.results[..M], [Err(Abort::Echo); M]);
            assert!(!opened, "a combination opened under a split coin");
        } else {
            assert!(out.done(), "{:?}", out.results);
        }
    }
}

// A holder's level misses its K, which the true opening shows. The coordinator hides it: each helper gets lists of
// its own that fit, agree at the lane and hold its true points. The test of form passes at each, and the MACs of the
// next opening, which cover the digest, refuse the split. The twin has no lie and writes the true lists anew.
#[test]
fn a_combination_split_through_each_true_point_fails_an_echo() {
    let c = committee(2);
    for (lie, split, end) in [(7, false, Err(Abort::Check)), (7, true, Err(Abort::Echo)), (0, false, Ok(()))]
    {
        let mut passed = false;
        let mut forge = |p: usize, step: Step, b: Vec<u8>| {
            passed |= step == Step::Rho;
            if step != Step::Form {
                return b;
            }
            let lists = read_lists(&b);
            write_lists(&if split { through_own_points(&lists, p) } else { lists })
        };
        let out = run(&c, &seeds(&c, 100), Step::Done, &mut lying(&c, &[vec![lie]]), &mut forge);
        assert_eq!(out.results[..M], [end; M], "lie {lie}, split {split}");
        assert_eq!(passed, split || lie == 0, "the forged lists pass the test of form itself");
        assert_eq!(out.done(), end.is_ok());
    }
}

/// Helper 1 as a cheat. It follows the digest of common data through a second copy of its circuit, so that it can
/// put true MACs on false points.
struct Cheat {
    links: Links,
    name: Digest,
    geo: Geometry,
    task: [u8; 32],
    circuit: Helper<KeyCircuit>,
    digest: Digest,
}

impl Cheat {
    fn new(c: &Committee, seeds: &[[u8; 32]]) -> Cheat {
        let (name, geo, links) = (run_name(c), c.geometry().unwrap(), links_of(c, own, seeds).remove(1));
        let task = hash::short(b"gyre-helped/keygen-batch", &[&name, b"circuit"]);
        let nonce = hash::short(b"gyre-helped/nonce-seed", &[&seeds[1], &task]);
        let circuit = Helper::new(&geo, 1, links.run[..M].to_vec(), name, task, &nonce, KeyCircuit::new());
        Cheat { links, name, geo, task, circuit, digest: name }
    }

    /// Folds what a message to helper 1 adds into the digest.
    fn sees(&mut self, step: Step, message: &[u8]) {
        let more = match step {
            Step::Deals | Step::Circuit => {
                let next = if step == Step::Deals { &self.task[..] } else { message };
                self.circuit.round(&self.geo, next).unwrap();
                if self.circuit.step() != engine::Step::Passed {
                    return;
                }
                self.circuit.digest().to_vec()
            }
            Step::Coin | Step::Form => message.to_vec(),
            Step::CoinEcho | Step::Rho => {
                let mut r = Reader::new(message);
                (0..M).flat_map(|_| hash::bytes_of(&(r.list(64).unwrap(), r.short().unwrap()).0)).collect()
            }
            _ => return,
        };
        self.digest = hash::digest(b"gyre-helped/keygen-common", &[&self.digest, &more]);
    }

    /// The reply that opens points, with lie added to the last point and, at a stage with MACs, each MAC made anew.
    fn opens(&self, reply: &[u8], stage: Option<u32>, lie: u32) -> Vec<u8> {
        let mut points = Reader::new(&reply[1..]).list(1 << 20).unwrap();
        let last = points.len() - 1;
        points[last] = add(points[last], lie);
        let mut w = Writer::new();
        w.bytes(&reply[..1]);
        w.values(&points);
        for b in 0..M {
            if let Some(stage) = stage {
                let (from, to, body) =
                    (1u32.to_le_bytes(), (b as u32).to_le_bytes(), hash::bytes_of(&points));
                let parts: [&[u8]; 7] = [
                    &self.links.lasting[b],
                    &self.name,
                    &from,
                    &to,
                    &stage.to_le_bytes(),
                    &self.digest,
                    &body,
                ];
                w.bytes(&hash::short(b"gyre-helped/seal", &parts));
            }
        }
        w.finish()
    }
}

// A corrupt helper that could open a false point would move the coin, rho or t. Helper 1 adds 1 to its last point
// of one of them, the same to all and, for rho and t, under true MACs. The other helpers refuse it, since it does
// not fit. In the twin it writes all three replies anew with no lie, and the run passes.
#[test]
fn a_false_point_of_the_coin_rho_or_t_does_not_fit() {
    let c = committee(2);
    let seeds = seeds(&c, 100);
    for at in [Step::Coin, Step::Rho, Step::Vector, Step::Done] {
        let cheat = RefCell::new(Cheat::new(&c, &seeds));
        let mut reached = Step::Start;
        let mut messages = |p: usize, step: Step, b: Vec<u8>| {
            if p == 1 {
                cheat.borrow_mut().sees(step, &b);
                reached = step;
            }
            b
        };
        let mut replies = |p: usize, step: Step, b: Vec<u8>| {
            let cheat = cheat.borrow();
            let passed = cheat.circuit.step() == engine::Step::Passed;
            match step {
                Step::Circuit if p == 1 && passed => cheat.opens(&b, None, (at == Step::Coin) as u32),
                Step::Form if p == 1 => cheat.opens(&b, Some(0), (at == Step::Rho) as u32),
                Step::Rho if p == 1 => cheat.opens(&b, Some(1), (at == Step::Vector) as u32),
                _ => b,
            }
        };
        let out = run(&c, &seeds, Step::Done, &mut replies, &mut messages);
        if at == Step::Done {
            assert!(out.done(), "{:?}", out.results);
        } else {
            assert_eq!((out.results[0], out.results[2], reached), (Err(Abort::Fit), Err(Abort::Fit), at));
        }
    }
}

/// The coin of the test of form in a run on these seeds, whose true opening is given: a lie of 1 in the level of
/// holder 0's first value moves the opened level of helper 1 by the coin times e(x).
fn coin_of(c: &Committee, seeds: &[[u8; 32]], truth: &[Vec<u32>]) -> F16 {
    let moved = read_lists(run(c, seeds, Step::Form, &mut lying(c, &[vec![1]]), &mut same).due(0));
    let step = F16::at(&moved[1], BLIND).minus(F16::at(&truth[1], BLIND));
    // Holder 0 seeds helper 0, so e(x) = 1 - x, which is -1 at helper 1.
    F16::ZERO.minus(step)
}

/// Seventeen values d_j of F_q, the last 1, with sum_j d_j gamma^(j + 1) = sum.
fn lies_that_give(gamma: F16, sum: F16) -> Vec<u32> {
    let mut powers = vec![gamma];
    for j in 1..17 {
        powers.push(powers[j - 1].times(gamma));
    }
    let matrix: Vec<Vec<u32>> = (0..16).map(|e| (0..16).map(|j| powers[j].0[e]).collect()).collect();
    let back = invert(&matrix).expect("the coin generates its field");
    let mut lies: Vec<u32> = back.iter().map(|row| dot(row, &sum.minus(powers[16]).0)).collect();
    lies.push(1);
    lies
}

// The test of form is sound only for a coin that no dealer knows when it deals. Lies fitted to a run's coin pass in
// that run, replayed on the same seeds (the control), and are refused in a run of the same task and keys on other
// fresh seeds, whose coin is another.
#[test]
fn lies_fitted_to_one_coin_fail_under_a_fresh_coin() {
    let c = committee(2);
    let truth = read_lists(run(&c, &seeds(&c, 100), Step::Form, &mut same, &mut same).due(0));
    let gamma = coin_of(&c, &seeds(&c, 100), &truth);
    let lies = [lies_that_give(gamma, F16::ZERO)];
    let replayed = run(&c, &seeds(&c, 100), Step::Vector, &mut lying(&c, &lies), &mut same);
    assert!(replayed.results.iter().all(|r| r.is_ok()), "{:?}", replayed.results);
    assert_eq!(replayed.parties[0].step(), Step::Vector);
    let fresh = run(&c, &seeds(&c, 150), Step::Vector, &mut lying(&c, &lies), &mut same);
    assert_eq!(fresh.results[..M], [Err(Abort::Check); M]);
}

// Lies fitted to the coin can move one component of the combination alone, the first or the last, and each is
// refused. The twin fits its lies so that no component moves.
#[test]
fn lies_that_move_one_component_are_refused() {
    let c = committee(2);
    let truth = read_lists(run(&c, &seeds(&c, 100), Step::Form, &mut same, &mut same).due(0));
    let gamma = coin_of(&c, &seeds(&c, 100), &truth);
    for (e, by, end) in [(0, 1, Err(Abort::Check)), (BLIND - 1, 1, Err(Abort::Check)), (0, 0, Ok(()))] {
        let mut sum = F16::ZERO;
        sum.0[e] = by;
        let lies = [lies_that_give(gamma, sum)];
        let out = run(&c, &seeds(&c, 100), Step::Vector, &mut lying(&c, &lies), &mut same);
        assert_eq!(out.results[..M], [end; M], "component {e} moved by {by}");
    }
}

// The test of form reads both degrees and both lanes of every component. Five helpers, one corrupt at most, open
// shares of degree 1 and levels of degree 2 with lanes 0 and -1. Each change breaks one clause alone, in one
// component. The twin has no change.
#[test]
fn the_test_of_form_reads_each_clause_of_every_component() {
    let (m, level) = (5, 2);
    let geo = Geometry::new(m, 1, 1).unwrap();
    let to_levels = levels::to_places(m, &levels::level_places(level));
    let r = hash::values(b"gyre-helped/test", &[b"form"], 3 * BLIND);
    let truth: Vec<Vec<u32>> = (0..m)
        .map(point)
        .map(|x| {
            let share = (0..BLIND).map(|e| add(r[e], mul(r[BLIND + e], x)));
            share.chain((0..BLIND).map(|e| add(r[e], mul(r[2 * BLIND + e], x * (x + 1))))).collect()
        })
        .collect();
    assert_eq!(levels::test(&geo, &truth, level, &to_levels), Ok(()));
    type Change = (&'static str, usize, fn(u32) -> u32, Refusal);
    let changes: [Change; 4] = [
        ("a share of degree 2", 0, |x| x * x, Refusal::Degree),
        ("a level of degree 3", BLIND, |x| x * x * (x + 1), Refusal::Degree),
        ("a level off at lane 0", BLIND, |x| x + 1, Refusal::Lane),
        ("a level off at lane -1", BLIND, |x| x, Refusal::Lane),
    ];
    for e in 0..BLIND {
        for (what, from, by, end) in changes {
            let mut lists = truth.clone();
            for a in 0..m {
                lists[a][from + e] = add(lists[a][from + e], by(point(a)));
            }
            assert_eq!(levels::test(&geo, &lists, level, &to_levels), Err(end), "{what}, component {e}");
        }
    }
}

// Each dealt value takes its own power of the coin, so two lies that sum to zero do not cancel, in one dealing or
// across two. The twin goes through the same writing with lies of 0.
#[test]
fn lies_that_sum_to_zero_do_not_cancel() {
    let c = committee(2);
    let cases = [
        (vec![vec![1, neg(1)]], Err(Abort::Check)),
        (vec![vec![1], vec![neg(1)]], Err(Abort::Check)),
        (vec![vec![0, 0], vec![0]], Ok(())),
    ];
    for (lies, end) in cases {
        let out = run(&c, &seeds(&c, 100), Step::Vector, &mut lying(&c, &lies), &mut same);
        assert_eq!(out.results[..M], [end; M], "{lies:?}");
    }
}

/// What the coordinator sees of an honest run, and the keys that it leaves.
struct Record {
    firsts: Vec<Vec<u8>>,
    dealings: Vec<Vec<Vec<u32>>>,
    nonces: Vec<Vec<u8>>,
    opened: Vec<Vec<u32>>,
    deliveries: Vec<Delivery>,
    holders: Vec<HolderKey>,
}

fn record(c: &Committee, own: Lasting, seeds: &[[u8; 32]]) -> Record {
    let (mut firsts, mut dealings, mut nonces) = (Vec::new(), Vec::new(), Vec::new());
    let (mut opened, mut deliveries) = (Vec::new(), Vec::new());
    let mut replies = |_: usize, step: Step, b: Vec<u8>| {
        if step == Step::Start {
            firsts.push(b[1..].to_vec());
        }
        if step == Step::Ciphers {
            dealings.push(read_lists(&b[1..]));
        }
        // The replies at these steps start the two batches, each with the helper's nonce.
        if step == Step::Deals || step == Step::Vector {
            nonces.push(b[1..].to_vec());
        }
        b
    };
    let mut messages = |p: usize, step: Step, b: Vec<u8>| {
        if step == Step::Form && p == 0 {
            opened = read_lists(&b);
        }
        if step == Step::Final && p >= M {
            deliveries.push(Delivery::read(&b));
        }
        b
    };
    let mut out = Run::new(c, own, seeds);
    out.until(c, Step::Done, &mut replies, &mut messages);
    assert!(out.done(), "{:?}", out.results);
    let holders = out.holder_keys(c);
    Record { firsts, dealings, nonces, opened, deliveries, holders }
}

/// A holder's K as values of F_q, in the order in which it deals them.
fn k_values(key: &HolderKey) -> Vec<u32> {
    key.k().iter().flat_map(|e| e.0).collect()
}

/// A list minus the pads that a key gives, or the list as it is without a key.
fn unpadded(list: &[u32], key: Option<[u8; 32]>, name: &Digest, what: Use, ends: (usize, usize)) -> Vec<u32> {
    let mut out = list.to_vec();
    if let Some(key) = key {
        levels::pad(&key, name, what, ends, &mut out, false);
    }
    out
}

/// The points of shares, at the even places of a dealing, or of levels, at the odd places.
fn half(points: &[u32], form: Use) -> Vec<u32> {
    points.iter().skip(matches!(form, Use::Level) as usize).step_by(2).copied().collect()
}

/// The first n values of a stream.
fn drawn(key: &[u8; 32], name: &Digest, what: Use, (from, to): (usize, usize), n: usize) -> Vec<u32> {
    hash::uniforms(&mut levels::stream(key, name, what, from, to), n)
}

// Holder 0 shares each value of its K on two lines, a share and a level, and any two points of a line give the
// value. It sends the points of helpers 1 and 2, and helper 0 draws its points from streams. The coordinator reads
// nothing from the sent points as they are, under a key that all know, or under the pair keys that stay in the key
// files. Nor does helper 1, which has one point of each line, get a second from the streams under such a key. The
// controls read all of K under the run keys, which the parties erase.
#[test]
fn a_dealing_opens_under_the_run_keys_alone() {
    let c = committee(2);
    let (seeds, name) = (seeds(&c, 100), run_name(&c));
    let seen = record(&c, own, &seeds);
    let (links, k) = (links_of(&c, own, &seeds), k_values(&seen.holders[0]));
    let (kept, erased) = (seen.holders[0].helpers(), &links[M].run);
    assert_eq!(kept, &links[M].lasting[..M]);
    for (form, what) in [(Use::Share, "shares"), (Use::Level, "levels")] {
        let point_of = |a: usize, key: Option<[u8; 32]>| {
            half(&unpadded(&seen.dealings[M][a], key, &name, Use::Pad, (M, a)), form)
        };
        let sent = |key: &dyn Fn(usize) -> Option<[u8; 32]>| {
            columns_at_zero(&[1, 2], &[&point_of(1, key(1)), &point_of(2, key(2))], K_VALUES)
        };
        assert!(unrelated(&sent(&|_| None), &k), "the {what} travel bare");
        assert!(unrelated(&sent(&|_| Some([0; 32])), &k), "the pads of {what} take no key");
        assert!(unrelated(&sent(&|a| Some(kept[a])), &k), "the kept pair keys open the {what}");
        assert!(sent(&|a| Some(erased[a])) == k, "the control on sent {what}");
        let held = point_of(1, Some(erased[1]));
        let seeded = |key: &[u8; 32]| {
            let first = drawn(key, &name, form, (M, 0), K_VALUES);
            columns_at_zero(&[0, 1], &[&first, &held], K_VALUES)
        };
        assert!(unrelated(&seeded(&[0; 32]), &k), "the streams of {what} take no key");
        assert!(unrelated(&seeded(&kept[0]), &k), "the kept pair key gives the streams of {what}");
        assert!(seeded(&erased[0]) == k, "the control on streams of {what}");
    }
}

// A blind hides the opened combination only while it is hidden itself. Helper 0 deals its blind on two lines, after
// its K in setting A. Helper 1 draws one point of each line from streams, and a second point travels to helper 2.
// Helper 1 reads no component through that point as it is, under a key that all know, or under the kept pair key.
// The control reads one blind from both lines under the run key.
#[test]
fn a_blind_opens_under_the_run_keys_alone() {
    for c in [committee(2), Committee::setting_a(3, 2, 1, 1).unwrap()] {
        let (seeds, name, n) = (seeds(&c, 100), run_name(&c), c.dealt_values(0));
        let mut sent = Vec::new();
        let mut replies = |p: usize, step: Step, b: Vec<u8>| {
            if p == 0 && step == Step::Ciphers {
                sent = read_lists(&b[1..]).remove(2);
            }
            b
        };
        run(&c, &seeds, Step::Deals, &mut replies, &mut same);
        let links = links_of(&c, own, &seeds).remove(0);
        let read = |form: Use, key: Option<[u8; 32]>| {
            let first = drawn(&links.run[1], &name, form, (0, 1), n);
            let second = half(&unpadded(&sent, key, &name, Use::Pad, (0, 2)), form);
            columns_at_zero(&[1, 2], &[&first, &second], n).split_off(n - BLIND)
        };
        let blind = read(Use::Share, Some(links.run[2]));
        for key in [None, Some([0; 32]), Some(links.lasting[2])] {
            let (share, level) = (read(Use::Share, key), read(Use::Level, key));
            let found = [agree(&share, &blind), agree(&level, &blind), agree(&share, &level)];
            assert_eq!(found, [0; 3], "a blind opens without the run key");
        }
        assert_eq!(read(Use::Level, Some(links.run[2])), blind, "the control");
    }
}

// The lines of a dealing have their whole degree only if h helpers draw free points. Every party of both settings,
// as a dealer of K or of a blind, seeds h different helpers other than itself.
#[test]
fn each_dealer_seeds_h_other_helpers() {
    for c in [Committee::setting_a(7, 4, 1, 1).unwrap(), Committee::setting_b(9, 2, 7, 3, 1, 1).unwrap()] {
        for p in 0..c.parties() {
            let seeded: BTreeSet<usize> = c.seeds(p).into_iter().collect();
            assert!(seeded.len() == 3 && seeded.iter().all(|&a| a != p && a < 7), "party {p}: {seeded:?}");
        }
    }
}

/// Each helper's blind, read under the run keys from the stream of its seeded helper and the points that it sends.
fn blinds_of(seen: &Record, links: &[Links], name: &Digest) -> Vec<Vec<u32>> {
    let blind = |a: usize| {
        let (seeded, sent) = ((a + 1) % M, (a + 2) % M);
        let first = drawn(&links[a].run[seeded], name, Use::Share, (a, seeded), BLIND);
        let second = unpadded(&seen.dealings[a][sent], Some(links[a].run[sent]), name, Use::Pad, (a, sent));
        columns_at_zero(&[seeded, sent], &[&first, &half(&second, Use::Share)], BLIND)
    };
    (0..M).map(blind).collect()
}

// The opened combination is the combination of all K under the coin plus every helper's blind (the control, which
// reads the blinds under the run keys), and it differs from the combination of the K in every component. No
// component of a blind is 0, and no two components of the blinds are equal.
#[test]
fn the_opened_combination_is_hidden_by_every_blind() {
    let c = committee(2);
    let (seeds, name) = (seeds(&c, 100), run_name(&c));
    let seen = record(&c, own, &seeds);
    let gamma = coin_of(&c, &seeds, &seen.opened);
    let (mut bare, mut power) = (F16::ZERO, gamma);
    for key in &seen.holders {
        for v in k_values(key) {
            bare = bare.plus(power.scale(v));
            power = power.times(gamma);
        }
    }
    let blinds = blinds_of(&seen, &links_of(&c, own, &seeds), &name);
    let mut values: BTreeSet<u32> = blinds.concat().into_iter().collect();
    assert!(values.insert(0) && values.len() == 1 + M * BLIND, "a component of a blind is 0 or repeats");
    let sum = blinds.iter().fold(F16::ZERO, |sum, b| sum.plus(F16::at(b, 0)));
    let lists: Vec<&[u32]> = seen.opened.iter().map(|l| &l[..]).collect();
    let both = columns_at_zero(&[0, 1, 2], &lists, 2 * BLIND);
    for opened in [F16::at(&both, 0), F16::at(&both, BLIND)] {
        assert_eq!(agree(&opened.0, &bare.0), 0, "the combination of the K opens bare");
        assert_eq!(opened, bare.plus(sum));
    }
}

/// The last message to a holder: rho, t and the digest that gives kid, then each helper's points minus masks, its
/// masks and its MAC.
struct Delivery {
    rho: [u8; 32],
    t: Vec<u32>,
    kid: Digest,
    points: Vec<Vec<u32>>,
    masks: Vec<Vec<u32>>,
    macs: Vec<[u8; 32]>,
}

impl Delivery {
    fn read(bytes: &[u8]) -> Delivery {
        let mut r = Reader::new(bytes);
        let (rho, t, kid) = (r.short().unwrap(), r.list(1 << 20).unwrap(), r.digest().unwrap());
        let mut out = Delivery { rho, t, kid, points: Vec::new(), masks: Vec::new(), macs: Vec::new() };
        for _ in 0..M {
            out.points.push(r.list(1 << 20).unwrap());
            out.masks.push(r.list(1 << 20).unwrap());
            out.macs.push(r.short().unwrap());
        }
        r.end().unwrap();
        out
    }

    fn write(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(&self.rho);
        w.values(&self.t);
        w.bytes(&self.kid);
        for a in 0..M {
            w.values(&self.points[a]);
            w.values(&self.masks[a]);
            w.bytes(&self.macs[a]);
        }
        w.finish()
    }
}

// The coordinator changes a part of the delivery to each of six holders: helper 1's points, t, rho, the run's
// digest, helper 0's masks and helper 2's points, at the first place or the last. Each refuses and holds no
// key, and the seventh, whose delivery is only written anew, accepts. With changes of 0, all accept.
#[test]
fn a_holder_refuses_a_changed_point_t_rho_kid_or_mask() {
    let c = committee(7);
    for (lie, last) in [(1u32, false), (1, true), (0, false)] {
        let at = |len: usize| if last { len - 1 } else { 0 };
        let moved = |list: &mut Vec<u32>| {
            let v = at(list.len());
            list[v] = add(list[v], lie);
        };
        let mut change = |p: usize, step: Step, b: Vec<u8>| {
            if step != Step::Final || p < M {
                return b;
            }
            let mut d = Delivery::read(&b);
            match p - M {
                0 => moved(&mut d.points[1]),
                1 => moved(&mut d.t),
                2 => d.rho[at(32)] ^= lie as u8,
                3 => d.kid[at(64)] ^= lie as u8,
                4 => moved(&mut d.masks[0]),
                5 => moved(&mut d.points[2]),
                _ => {}
            }
            d.write()
        };
        let mut out = run(&c, &seeds(&c, 100), Step::Done, &mut same, &mut change);
        for j in 0..7 {
            let refused = lie == 1 && j < 6;
            let end = if refused { Err(Abort::Echo) } else { Ok(()) };
            assert_eq!(out.results[M + j], end, "holder {j}, last place {last}");
            assert_eq!(out.parties[M + j].holder_key().is_none(), refused, "holder {j}");
        }
    }
}

/// A holder's shares of s1 and then of each sigma_i, in the order of a hand-off.
fn handed_values(key: &HolderKey) -> Vec<u32> {
    key.s1().iter().copied().chain(key.sigma().iter().flatten().flat_map(|e| e.0)).collect()
}

// Each helper sends its points of s1 and of each sigma_i minus masks. A sigma_i must stay hidden like s1, since it
// gives s1 to the holder of K_i. A mask is a line over the holders, so any two of its points give it: two holders
// draw theirs from streams, and the other two points travel under pads. The coordinator reads neither part from the
// helpers' points, nor through either pair of mask points as they are, under a key that all know, or under the kept
// pair keys. The controls read both parts whole under the run keys. No holder's shares are the values themselves.
#[test]
fn a_hand_off_to_holders_opens_under_the_run_keys_alone() {
    let c = committee(4);
    let (seeds, name, len) = (seeds(&c, 100), run_name(&c), c.handed());
    let seen = record(&c, own, &seeds);
    let links = links_of(&c, own, &seeds);
    let shares: Vec<Vec<u32>> = seen.holders.iter().map(handed_values).collect();
    let truth = columns_at_zero(&[0, 1], &[&shares[0], &shares[1]], len);
    // Whether s1 stays hidden from a reading, and whether the sigma_i do.
    let hidden = |read: &[u32]| [unrelated(&read[..N1], &truth[..N1]), unrelated(&read[N1..], &truth[N1..])];
    for j in 0..4 {
        assert_eq!(hidden(&shares[j]), [true; 2], "holder {j} holds the values");
    }
    let points = &seen.deliveries[0].points;
    let masked = columns_at_zero(&[0, 1, 2], &[&points[0], &points[1], &points[2]], len);
    assert_eq!(hidden(&masked), [true; 2], "the points travel bare");
    // Helper a seeds holders a and a + 1, and sends to the other two. mask(a, j) is holder j's point of a's masks.
    let read = |first: usize, mask: &dyn Fn(usize, usize) -> Vec<u32>| {
        let mut whole = Vec::new();
        for a in 0..M {
            let by = [(a + first) % 4, (a + first + 1) % 4];
            let at_zero = columns_at_zero(&by, &[&mask(a, by[0]), &mask(a, by[1])], len);
            whole.push((0..len).map(|v| add(points[a][v], at_zero[v])).collect::<Vec<u32>>());
        }
        columns_at_zero(&[0, 1, 2], &[&whole[0], &whole[1], &whole[2]], len)
    };
    let kept = |a: usize, j: usize| seen.holders[j].helpers()[a];
    let erased = |a: usize, j: usize| links[a].run[M + j];
    let sent = |key: &dyn Fn(usize, usize) -> Option<[u8; 32]>| {
        read(2, &|a, j| unpadded(&seen.deliveries[j].masks[a], key(a, j), &name, Use::MaskPad, (a, M + j)))
    };
    assert_eq!(hidden(&sent(&|_, _| None)), [true; 2], "the masks travel bare");
    assert_eq!(hidden(&sent(&|_, _| Some([0; 32]))), [true; 2], "the pads take no key");
    assert_eq!(hidden(&sent(&|a, j| Some(kept(a, j)))), [true; 2], "the kept pair keys open the masks");
    assert!(sent(&|a, j| Some(erased(a, j))) == truth, "the control on sent masks");
    let seeded = |key: &dyn Fn(usize, usize) -> [u8; 32]| {
        read(0, &|a, j| drawn(&key(a, j), &name, Use::Mask, (a, M + j), len))
    };
    assert_eq!(hidden(&seeded(&|_, _| [0; 32])), [true; 2], "the streams of masks take no key");
    assert_eq!(hidden(&seeded(&kept)), [true; 2], "the kept pair keys give the streams of masks");
    assert!(seeded(&erased) == truth, "the control on streams of masks");
}

// The random values of a batch follow from its keys and its public name, so both batches of key generation must run
// under keys that are erased. Helper 0's first dealing in each is made again from the run keys (the control), and
// not from a key that all know or from the kept pair keys. Four helpers, so that a dealer sends some points.
#[test]
fn both_batches_deal_under_the_run_keys_alone() {
    let c = Committee::setting_b(2, 2, 4, 1, 1, 1).unwrap();
    let (seeds, name, geo) = (seeds(&c, 100), run_name(&c), c.geometry().unwrap());
    let steps = [Step::Circuit, Step::Products];
    let (mut nonces, mut sent) = (Vec::new(), Vec::new());
    // The first message of a batch at its step holds the nonces, and the reply is the dealing.
    let mut messages = |p: usize, step: Step, b: Vec<u8>| {
        if p == 0 && steps.get(nonces.len()) == Some(&step) {
            nonces.push(b.clone());
        }
        b
    };
    let mut replies = |p: usize, step: Step, b: Vec<u8>| {
        if p == 0 && steps.get(sent.len()) == Some(&step) {
            let mut r = Reader::new(&b[1..]);
            let lists = (0..r.number(4).unwrap()).map(|_| (r.list(1 << 20).unwrap(), r.short().unwrap()).0);
            sent.push(lists.collect::<Vec<_>>().concat());
        }
        b
    };
    run(&c, &seeds, Step::Final, &mut replies, &mut messages);
    let links = links_of(&c, own, &seeds);
    let products = 11 * 256 * c.holders;
    let batches: [(&[u8], usize, usize); 2] =
        [(b"circuit", FRESH + TRIT_DRAWS, RHO_DRAWS + 2 * TRIT_DRAWS), (b"products", products, products)];
    for (i, (what, randoms, covers)) in batches.into_iter().enumerate() {
        let task = hash::short(b"gyre-helped/keygen-batch", &[&name, what]);
        let rid = hash::digest(b"gyre-helped/batch", &[&name, &task, &nonces[i]]);
        let (randoms, covers) = (dealings(&geo, randoms), dealings(&geo, covers));
        let again = |keys: &[[u8; 32]]| deal(&geo, 0, keys, &rid, 1, randoms, covers).0.concat();
        assert!(sent[i].len() >= randoms, "batch {i} sends points");
        assert!(unrelated(&again(&[[0; 32]; 4]), &sent[i]), "batch {i} takes no key");
        assert!(unrelated(&again(&links[0].lasting[..4]), &sent[i]), "batch {i} runs on pair keys");
        assert_eq!(again(&links[0].run[..4]), sent[i], "the control on batch {i}");
    }
}

// Two runs of one task in which only holder 0's fresh seed differs give one public key, and each has its own kid.
// Holder 0 refuses the delivery of the other run, whose MACs were made for other pair keys. The helpers keep their
// pair keys across the two runs, and helper 0 still refuses the other run's MACs, which are on another kid. The
// twins take the messages of their own run.
#[test]
fn another_run_of_one_public_key_has_another_kid_and_its_delivery_is_refused() {
    let c = committee(2);
    let (first, mut second) = (seeds(&c, 100), seeds(&c, 100));
    second[M] = [200; 32];
    let mut one = run(&c, &first, Step::Final, &mut same, &mut same);
    let mut two = run(&c, &second, Step::Final, &mut same, &mut same);
    let delivery = one.due(M).to_vec();
    let (a, b) = (Delivery::read(&delivery), Delivery::read(two.due(M)));
    assert!(a.rho == b.rho && a.t == b.t, "the runs share their public key");
    assert_ne!(a.kid, b.kid);
    assert_eq!(two.parties[M].round(&delivery), Err(Abort::Echo));
    assert_eq!(one.parties[M].round(&delivery), Ok(Vec::new()));
    assert!(one.parties[M].holder_key().is_some());
    let pair_keys = |seeds: &[[u8; 32]]| links_of(&c, own, seeds)[0].lasting[..M].to_vec();
    assert_eq!(pair_keys(&first), pair_keys(&second));
    let macs = one.due(0).to_vec();
    assert_eq!(two.parties[0].round(&macs), Err(Abort::Echo), "MACs on another kid");
    assert_eq!(one.parties[0].round(&macs), Ok(Vec::new()));
}

// A holder keeps its run keys and its dealt values while it waits for the hand-off (the twin), and erases them when
// it takes its keys.
#[test]
fn a_holder_erases_the_run_when_it_takes_its_keys() {
    let c = committee(2);
    let mut out = run(&c, &seeds(&c, 100), Step::Final, &mut same, &mut same);
    assert!(out.parties[M..].iter().all(|p| p.holds_run_secrets()));
    out.until(&c, Step::Done, &mut same, &mut same);
    assert!(out.done(), "{:?}", out.results);
    for p in 0..c.parties() {
        assert!(!out.parties[p].holds_run_secrets(), "party {p}");
    }
}

// A refusal erases the run too, as far as holds_run_secrets reads it. A helper refuses a message that is one byte
// short at the start, in each batch and at the opening of t, and a holder does so at its delivery. Each holds
// secrets of the run just before, and not after, and it then refuses the whole message too. The twin takes the whole
// message at once, and a helper keeps them.
#[test]
fn a_party_that_refuses_erases_the_run() {
    let c = committee(2);
    let cases =
        [(0, Step::Start), (0, Step::Circuit), (0, Step::Vector), (0, Step::Products), (M, Step::Final)];
    for (p, step) in cases {
        for short in [true, false] {
            let mut out = run(&c, &seeds(&c, 100), step, &mut same, &mut same);
            let whole = out.due(p).to_vec();
            let party = &mut out.parties[p];
            assert!(party.step() == step && party.holds_run_secrets(), "before {step:?}");
            let result = party.round(&whole[..whole.len() - short as usize]);
            assert_eq!(result.is_err(), short, "party {p} at {step:?}");
            assert_eq!(party.holds_run_secrets(), !short && p < M, "party {p} after {step:?}, short {short}");
            if short {
                assert_eq!(
                    (party.step(), party.round(&whole)),
                    (Step::Failed, Err(Abort::Step)),
                    "at {step:?}"
                );
            }
        }
    }
}

// A MAC on kid holds in one direction. The coordinator returns to helper 0 its own MACs in place of the other
// helpers', as if they had confirmed, and helper 0 refuses. In the twin it takes the true MACs.
#[test]
fn a_helper_refuses_its_own_macs_on_kid_sent_back() {
    let c = committee(2);
    for back in [true, false] {
        let mut out = run(&c, &seeds(&c, 100), Step::Final, &mut same, &mut same);
        let own_macs: Vec<u8> = (0..M).flat_map(|a| out.due(a)[..32].to_vec()).collect();
        let macs = if back { own_macs } else { out.due(0).to_vec() };
        assert_eq!(out.parties[0].round(&macs), if back { Err(Abort::Echo) } else { Ok(Vec::new()) });
        assert_eq!(out.parties[0].helper_key().is_none(), back);
    }
}

// A helper tests the MAC of each other helper on the coin, on rho, on t and on kid. In each run the coordinator
// changes one bit of one MAC on the way to each helper, so that every pair of sender and receiver has its turn, and
// each helper refuses. In the twin the bit lies in the helper's own slot, which nobody reads, and the run passes.
#[test]
fn a_helper_tests_the_mac_of_each_other_helper_at_each_opening() {
    let c = committee(2);
    for at in [Step::CoinEcho, Step::Rho, Step::Vector, Step::Final] {
        for shift in 0..M {
            let mut seen = 0;
            let mut flip = |p: usize, step: Step, mut b: Vec<u8>| {
                if step == at && p < M {
                    // Each sender has a block of one length, which ends with its MAC.
                    let block = b.len() / M;
                    b[block * ((p + shift) % M + 1) - 1] ^= 1;
                    seen += 1;
                }
                b
            };
            let out = run(&c, &seeds(&c, 100), Step::Done, &mut same, &mut flip);
            assert_eq!(seen, M, "at {at:?}");
            if shift == 0 {
                assert!(out.done(), "at {at:?}: {:?}", out.results);
            } else {
                assert_eq!(out.results[..M], [Err(Abort::Echo); M], "at {at:?}, shift {shift}");
            }
        }
    }
}

// Parties on builds that expand A or order the slots otherwise end no key generation together. Helper 0 and each
// holder get the last MACs as helpers on another build form them, or with no image, and refuse. In the twin the MACs
// are formed for this build, and are those that the helpers sent.
#[test]
fn the_last_macs_cover_the_image_of_the_key() {
    let c = committee(3);
    let (fresh, name) = (seeds(&c, 100), run_name(&c));
    let (links, done) = (links_of(&c, own, &fresh), run(&c, &fresh, Step::Done, &mut same, &mut same));
    let public = done.parties[0].public().unwrap();
    let mac = |from: usize, to: usize, stage: u32, body: &[u8]| {
        let [a, b, s] = [from as u32, to as u32, stage].map(u32::to_le_bytes);
        hash::short(b"gyre-helped/seal", &[&links[from].lasting[to], &name, &a, &b, &s, &public.kid(), body])
    };
    let mut images = vec![("no image", Vec::new())];
    for build in [&builds::SAME].into_iter().chain(&builds::MATRICES).chain(&builds::ORDERS) {
        images.push((build.name, builds::image(build, public)));
    }
    for (what, image) in images {
        let end = if what == builds::SAME.name { Ok(Vec::new()) } else { Err(Abort::Echo) };
        let mut out = run(&c, &fresh, Step::Final, &mut same, &mut same);
        let echo: Vec<u8> =
            (0..M).flat_map(|a| if a == 0 { [0; 32] } else { mac(a, 0, 2, &image) }).collect();
        assert_eq!(echo == out.due(0), end.is_ok(), "{what}");
        assert_eq!(out.parties[0].round(&echo), end, "{what}");
        for p in M..c.parties() {
            let mut d = Delivery::read(out.due(p));
            for a in 0..M {
                let lists = [&d.t, &d.points[a], &d.masks[a]].map(|list| hash::bytes_of(list)).concat();
                d.macs[a] = mac(a, p, 3, &[&image[..], &d.rho, &lists].concat());
            }
            assert_eq!(d.write() == out.due(p), end.is_ok(), "{what}, party {p}");
            assert_eq!(out.parties[p].round(&d.write()), end, "{what}, party {p}");
            assert_eq!(out.parties[p].holder_key().is_some(), end.is_ok(), "{what}, party {p}");
        }
    }
}

// The digest of the parties is the one that the run's name hashes. Lists that join to the same bytes with keys of
// other lengths give none, and neither do a list of another count and a shape that no party takes.
#[test]
fn the_digest_of_the_parties_takes_one_whole_key_for_each() {
    let (c, list) = (committee(2), keys(5));
    assert_eq!(parties(&c, &list), Some(hash::digest(b"gyre-helped/parties", &[&list.concat()])));
    for at in [0, 3] {
        let mut moved = list.clone();
        let last = moved[at].pop().unwrap();
        moved[at + 1].insert(0, last);
        assert!(moved.concat() == list.concat() && parties(&c, &moved).is_none());
    }
    let mut long = list.clone();
    long[4].push(0);
    assert!(
        parties(&c, &long).is_none() && parties(&c, &keys(4)).is_none() && parties(&c, &keys(6)).is_none()
    );
    assert!(parties(&Committee { threshold: 3, ..c }, &list).is_none());
    let mut turned = list.clone();
    turned.swap(0, 4);
    assert_ne!(parties(&c, &turned), parties(&c, &list));
}

// A party takes one key of the right length for each party, at each place of the list.
#[test]
fn a_party_takes_one_whole_key_for_each() {
    let c = committee(2);
    let made = |list: Vec<Vec<u8>>| Party::new(&c, 0, &TASK, list, &own(0), &[1; 32]).map(drop);
    assert_eq!(made(keys(5)), Ok(()));
    assert_eq!([made(keys(4)), made(keys(6))], [Err(Abort::Rule); 2]);
    for p in 1..5 {
        let mut short = keys(5);
        short[p].pop();
        assert_eq!(made(short), Err(Abort::Rule), "party {p}");
    }
}

// The coordinator refuses a round in which any one reply has another tag, is missing or extra, or holds a list of
// another length, whichever helper sent it.
#[test]
fn the_relay_tests_each_reply_of_a_round() {
    let c = committee(2);
    let reply = |tag: u8, n: usize| {
        let mut w = Writer::new();
        w.bytes(&[tag]);
        w.values(&vec![1; n]);
        w.bytes(&vec![0; if tag == 20 { 32 * M } else { 0 }]);
        w.finish()
    };
    for tag in [19, 20] {
        let round = |n: usize| Vec::from_iter((0..5).map(|p| if p < M { reply(tag, n) } else { Vec::new() }));
        assert!(relay(&c, &round(32)).is_ok());
        let refused = |replies: &[Vec<u8>]| relay(&c, replies).err() == Some(Abort::Malformed);
        assert!(refused(&round(32)[..4]) && refused(&[round(32), vec![Vec::new()]].concat()));
        for p in 1..5 {
            let changed = |to: Vec<u8>| {
                let mut replies = round(32);
                replies[p] = to;
                refused(&replies)
            };
            let others = [reply(39 - tag, 32), reply(tag, 0), vec![tag]];
            assert!(others.into_iter().all(changed), "tag {tag}, party {p}");
            assert_eq!(changed(Vec::new()), p < M);
        }
    }
    let sealed = |n: usize| Vec::from_iter((0..5).map(|p| if p < M { reply(20, n) } else { Vec::new() }));
    assert!([0, 32, 1536].iter().all(|&n| relay(&c, &sealed(n)).is_ok()) && relay(&c, &sealed(31)).is_err());
}

// The coordinator refuses a dealing in which any one list holds the value q, though all lists after it are well formed.
// The twin writes the true lists anew.
#[test]
fn the_relay_reads_each_list_of_a_dealing() {
    let (c, mut sent) = (committee(2), Vec::new());
    let mut keep = |_, step, b: Vec<u8>| {
        sent.extend((step == Step::Ciphers).then(|| b.clone()));
        b
    };
    run(&c, &seeds(&c, 100), Step::Deals, &mut keep, &mut same);
    let mut places = BTreeSet::new();
    for p in 0..c.parties() {
        for (b, high) in (0..M).filter(|&b| c.sent(p, b) > 0).flat_map(|b| [(b, true), (b, false)]) {
            let (mut replies, mut lists) = (sent.clone(), read_lists(&sent[p][1..]));
            lists[b][0] = if high { Q } else { lists[b][0] };
            replies[p] = [&sent[p][..1], &write_lists(&lists)[..]].concat();
            assert_eq!(relay(&c, &replies).err(), high.then_some(Abort::Malformed), "from {p} to {b}");
            places.insert(b);
        }
    }
    assert_eq!(places.len(), M);
}

// A helper refuses an opening of the coin or of the combinations in which the list of any one helper holds the value
// q. In each run each helper finds it at another place. The twin writes the true lists anew.
#[test]
fn a_helper_reads_each_list_of_an_opening() {
    let c = committee(2);
    for at in [Step::Coin, Step::Form] {
        for shift in 0..=M {
            let mut out = run(&c, &seeds(&c, 100), at, &mut same, &mut same);
            for p in 0..M {
                let mut lists = read_lists(out.due(p));
                if shift < M {
                    lists[(p + shift) % M][0] = Q;
                }
                let end = out.parties[p].round(&write_lists(&lists)).err();
                assert_eq!(
                    end,
                    (shift < M).then_some(Abort::Malformed),
                    "at {at:?}, helper {p}, shift {shift}"
                );
            }
        }
    }
}

// A row of MACs that lacks one whole MAC is refused, by a helper at the echo on kid and by the coordinator in a sealed
// reply. The twins hold all MACs.
#[test]
fn a_row_of_macs_holds_one_for_each_helper() {
    let c = committee(2);
    for macs in [M - 1, M] {
        let refusal = (macs < M).then_some(Abort::Malformed);
        let mut out = run(&c, &seeds(&c, 100), Step::Final, &mut same, &mut same);
        let echo = out.due(0)[..32 * macs].to_vec();
        assert_eq!(out.parties[0].round(&echo).err(), refusal);
        let sealed = |p: usize| [vec![20, 0, 0, 0, 0], vec![0; 32 * if p == 1 { macs } else { M }]].concat();
        let replies = Vec::from_iter((0..5).map(|p| if p < M { sealed(p) } else { Vec::new() }));
        assert_eq!(relay(&c, &replies).err(), refusal);
    }
}

// kid hashes the run's digest, which takes in the digests of both batches and each opened list. The test follows
// that digest from what helper 0 is sent, and finds kid. With any of the seven parts left out it finds another value.
#[test]
fn kid_hashes_both_batches_and_each_opened_list() {
    let c = committee(2);
    let name = run_name(&c);
    let (tag, batch, parts) = (RefCell::new(0u8), RefCell::new(name), RefCell::new(Vec::<Vec<u8>>::new()));
    let mut replies = |p: usize, step: Step, b: Vec<u8>| {
        if p == 0 && !b.is_empty() {
            // A batch has ended when the reply to one of its messages bears no tag of the engine.
            if (step == Step::Circuit || step == Step::Products) && b[0] > 4 {
                parts.borrow_mut().push(batch.borrow().to_vec());
            }
            *tag.borrow_mut() = b[0];
        }
        b
    };
    let mut messages = |p: usize, step: Step, b: Vec<u8>| {
        match step {
            Step::Circuit | Step::Products if p == 0 => {
                let what: &[u8] = if step == Step::Circuit { b"circuit" } else { b"products" };
                let task = hash::short(b"gyre-helped/keygen-batch", &[&name, what]);
                let last = *batch.borrow();
                *batch.borrow_mut() = match *tag.borrow() {
                    1 => hash::digest(b"gyre-helped/batch", &[&name, &task, &b]),
                    3 | 4 => hash::digest(b"gyre-helped/common", &[&last, &b]),
                    _ => last,
                };
            }
            Step::Coin | Step::Form if p == 0 => parts.borrow_mut().push(b.clone()),
            Step::CoinEcho | Step::Rho | Step::Vector if p == 0 => {
                let mut r = Reader::new(&b);
                let mut list = || hash::bytes_of(&(r.list(1 << 20).unwrap(), r.short().unwrap()).0);
                parts.borrow_mut().push((0..M).flat_map(|_| list()).collect());
            }
            _ => {}
        }
        b
    };
    let out = run(&c, &seeds(&c, 100), Step::Done, &mut replies, &mut messages);
    assert!(out.done(), "{:?}", out.results);
    let (parts, public) = (parts.into_inner(), out.parties[0].public().unwrap());
    assert_eq!(parts.len(), 7);
    let mut shape: Vec<u8> = c.shape().iter().flat_map(|&x| (x as u32).to_le_bytes()).collect();
    shape.push(c.shared as u8);
    let kid = |without: usize| {
        let kept = parts.iter().enumerate().filter(|(i, _)| *i != without);
        let digest = kept.fold(name, |d, (_, part)| hash::digest(b"gyre-helped/keygen-common", &[&d, part]));
        hash::digest(b"gyre-helped/kid", &[&name, &digest, &shape, public.pk()])
    };
    assert_eq!(kid(parts.len()), public.kid());
    for without in 0..parts.len() {
        assert_ne!(kid(without), public.kid(), "without part {without}");
    }
}

// In setting A a party makes its keys before the echo on kid. It gives out neither key nor the public data while it
// waits for the echo, or after a false MAC. The twin takes the true MACs and gives out all three.
#[test]
fn no_key_leaves_a_party_before_the_echo_on_kid_holds() {
    let c = Committee::setting_a(3, 2, 1, 1).unwrap();
    let given = |p: &mut Party| [p.holder_key().is_some(), p.helper_key().is_some(), p.public().is_some()];
    for flip in [1, 0] {
        let mut out = run(&c, &seeds(&c, 100), Step::Final, &mut same, &mut same);
        let mut macs = out.due(0).to_vec();
        macs[32] ^= flip;
        assert_eq!(given(&mut out.parties[0]), [false; 3], "before the echo");
        assert_eq!(out.parties[0].round(&macs), if flip == 1 { Err(Abort::Echo) } else { Ok(Vec::new()) });
        assert_eq!(given(&mut out.parties[0]), [flip == 0; 3], "after the echo");
    }
}

// A random source that gives all parties the same bytes still leaves them different fresh keys, coins of
// encapsulation in both passes, K, blinds, nonces of both batches and private seeds. The run itself passes.
#[test]
fn a_stuck_random_source_leaves_each_party_its_own_secrets() {
    let c = committee(2);
    let stuck = vec![[100; 32]; c.parties()];
    let seen = record(&c, own, &stuck);
    let first = &seen.firsts;
    assert_ne!(first[0][..KEY_BYTES], first[1][..KEY_BYTES], "one fresh key");
    // In each pass the second ciphertext of parties 0 and 1 goes to party 2, under one key.
    let to_two = KEY_BYTES + CIPHERTEXT_BYTES..KEY_BYTES + 2 * CIPHERTEXT_BYTES;
    assert!(first[0][to_two.clone()] != first[1][to_two], "one coin in the first pass");
    let (_, second) = link_messages(&mut linkings(&run_name(&c), own, &stuck));
    let to_two = CIPHERTEXT_BYTES + 32..2 * CIPHERTEXT_BYTES + 32;
    assert!(second[0][to_two.clone()] != second[1][to_two], "one coin in the second pass");
    assert!(unrelated(&k_values(&seen.holders[0]), &k_values(&seen.holders[1])), "one K");
    let blinds = blinds_of(&seen, &links_of(&c, own, &stuck), &run_name(&c));
    assert_eq!(agree(&blinds[0], &blinds[1]), 0, "one blind");
    assert_eq!(seen.nonces.iter().collect::<BTreeSet<_>>().len(), 2 * M, "one nonce");
    assert_ne!(seen.holders[0].holders()[0], seen.holders[1].holders()[1], "one private seed");
}

// These secrets hash the lasting seed itself, and not a public value such as the party's number or key, so that a
// known random source does not give them away. They hash the fresh seed and the run's name too, so that no other run
// repeats them. Three runs of one task share none of them with the first run: one whose lasting seeds differ in the
// half that the public keys do not read, one on other fresh seeds, and one with a third holder. The control repeats
// the first run and finds them all again.
#[test]
fn each_secret_of_a_run_hashes_both_seeds_and_the_name_of_the_run() {
    let secrets = |holders: usize, lasting: Lasting, from: u8| {
        let c = committee(holders);
        let (seeds, name) = (seeds(&c, from), run_name(&c));
        let seen = record(&c, lasting, &seeds);
        let bytes =
            |b: &[u8]| b.chunks(32).map(|part| hash::values(b"gyre-helped/test", &[part], 1)[0]).collect();
        let parts: [(&str, Vec<u32>); 6] = [
            ("fresh key", bytes(&seen.firsts[M][..KEY_BYTES])),
            ("ciphertexts of the first pass", bytes(&seen.firsts[M][KEY_BYTES..])),
            ("K", k_values(&seen.holders[0])),
            ("blinds", blinds_of(&seen, &links_of(&c, lasting, &seeds), &name).concat()),
            ("nonces of the batches", bytes(&seen.nonces.concat())),
            ("private seed", bytes(&seen.holders[0].holders()[0])),
        ];
        parts
    };
    assert_eq!(kem_key(&own_changed(M)), kem_key(&own(M)));
    let first = secrets(2, own, 100);
    assert!(first == secrets(2, own, 100), "the control");
    let others = [
        ("lasting seeds", secrets(2, own_changed, 100)),
        ("fresh seeds", secrets(2, own, 150)),
        ("holders", secrets(3, own, 100)),
    ];
    for (changed, other) in &others {
        for ((what, a), (_, b)) in first.iter().zip(other) {
            assert!(unrelated(a, b), "the same {what} with other {changed}");
        }
    }
}

/// The key circuit at a helper that moves its points of the draws, and notes them as they were.
struct Moved {
    circuit: KeyCircuit,
    by: Vec<u32>,
    drawn: Rc<RefCell<Vec<u32>>>,
}

impl Program for Moved {
    fn fresh(&self) -> usize {
        self.circuit.fresh()
    }
    fn shows(&self) -> [usize; 2] {
        self.circuit.shows()
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        if fresh.taken() > 0 {
            return self.circuit.ask(fresh);
        }
        let drawn: Vec<u32> = (0..FRESH).map(|_| fresh.take()).collect();
        let moved = (0..FRESH).map(|i| add(drawn[i], self.by[i])).collect();
        *self.drawn.borrow_mut() = drawn;
        self.circuit.ask(&mut Fresh::of(moved))
    }
    fn take(&mut self, outs: &[Out]) {
        self.circuit.take(outs)
    }
}

/// The circuit's batch with helper 0 honest, while helpers 1 and 2 subtract from each draw i the line that is
/// less[i] at the lane and 0 at helper 0. Gives helper 0's last reply and step, and the points of each draw at
/// helpers 1 and 2 before the move.
fn circuit_with_draws_moved(less: &[u32]) -> (Result<Vec<u8>, Abort>, Step, [Vec<u32>; 2]) {
    let c = committee(2);
    let (seeds, name, geo) = (seeds(&c, 100), run_name(&c), c.geometry().unwrap());
    let (links, task) =
        (links_of(&c, own, &seeds), hash::short(b"gyre-helped/keygen-batch", &[&name, b"circuit"]));
    let mut out = run(&c, &seeds, Step::Deals, &mut same, &mut same);
    let drawn = [Rc::new(RefCell::new(Vec::new())), Rc::new(RefCell::new(Vec::new()))];
    let mut others: Vec<Helper<Moved>> = (1..M)
        .map(|a| {
            let by = less.iter().map(|v| mul(*v, sub(point(a), point(0)))).collect();
            let program = Moved { circuit: KeyCircuit::new(), by, drawn: drawn[a - 1].clone() };
            Helper::new(&geo, a, links[a].run[..M].to_vec(), name, task, &[a as u8; 32], program)
        })
        .collect();
    let mut due = [out.due(0).to_vec(), task.to_vec(), task.to_vec()];
    let result = loop {
        let mut replies = vec![Vec::new(); c.parties()];
        match out.parties[0].round(&due[0]) {
            Ok(r) => replies[0] = r,
            Err(e) => break Err(e),
        }
        if out.parties[0].step() != Step::Circuit {
            break Ok(replies.remove(0));
        }
        for a in 1..M {
            replies[a] = others[a - 1].round(&geo, &due[a]).unwrap();
        }
        let next = relay(&c, &replies).unwrap();
        for a in 0..M {
            due[a] = next[a].clone().unwrap();
        }
    };
    (result, out.parties[0].step(), [drawn[0].take(), drawn[1].take()])
}

// A batch can pass its check and still leave no key: nine draws that are zero use up the eight spares. Two helpers,
// past the bound on corruption, move draws to zero on lines through the honest helper's points, so that every
// relation holds. The honest helper refuses the void circuit at nine zeros, and goes on at eight, among the bits of
// rho and among the trits. The test of the circuit in the clear, below, shows that the spares then stand in.
#[test]
fn a_circuit_whose_spares_run_out_is_refused() {
    let (result, step, drawn) = circuit_with_draws_moved(&[0; FRESH]);
    assert_eq!((result.err(), step), (None, Step::Coin));
    let values = columns_at_zero(&[1, 2], &[&drawn[0], &drawn[1]], FRESH);
    for from in [0, RHO_DRAWS] {
        for (zeros, end) in [(9, (Some(Abort::Rule), Step::Failed)), (8, (None, Step::Coin))] {
            let mut less = vec![0; FRESH];
            less[from..from + zeros].copy_from_slice(&values[from..from + zeros]);
            let (result, step, _) = circuit_with_draws_moved(&less);
            assert_eq!((result.err(), step), end, "{zeros} zeros from draw {from}");
        }
    }
}

// What a helper opens for the coin must show nothing of the key. Helper 0's point of each draw follows from the
// points of helpers 1 and 2. Its reply after the circuit holds its points of the last 16 draws, which no show reads
// (the next test), and nothing else.
#[test]
fn the_coin_opens_draws_that_the_key_does_not_use() {
    let (reply, step, drawn) = circuit_with_draws_moved(&[0; FRESH]);
    assert_eq!(step, Step::Coin);
    let reply = reply.unwrap();
    let mut r = Reader::new(&reply[1..]);
    let opened = r.list(64).unwrap();
    r.end().unwrap();
    let held = columns_at(point(0), &[1, 2], &[&drawn[0], &drawn[1]], FRESH);
    assert_eq!(opened, held[FRESH - COINS..]);
}

// The key circuit in the clear, on draws of which eight for bits and eight for trits are zero. It opens the square of
// each draw for a bit and the cube of each draw for a trit, and nothing else: a square beside its cube would give
// the trit. The spares stand in for the zeros, so that bytes and coefficients lie in their ranges. The coins, which
// open later, are the last 16 draws, which no show reads. The products of K and Sigma are all kept.
#[test]
fn the_circuits_open_only_squares_of_bits_and_cubes_of_trits() {
    let mut tape = hash::values(b"gyre-helped/test", &[b"draws"], FRESH);
    for i in 0..8 {
        (tape[30 * i], tape[RHO_DRAWS + 700 * i]) = (0, 0);
    }
    let (mut circuit, mut fresh) = (KeyCircuit::new(), Fresh::of(tape.clone()));
    let (mut opened, mut read) = (Vec::new(), BTreeSet::new());
    for _ in 0..2 {
        let shows = circuit.ask(&mut fresh);
        opened.extend(shows.iter().filter(|s| s.kind == Kind::Open).map(Show::value));
        read.extend(shows.iter().flat_map(|s| &s.pairs).flat_map(|&(x, y)| [x, y]));
        let out = |s: &Show| match (s.kind, s.value()) {
            (Kind::Keep, v) => Out::Kept(v),
            (Kind::Open, v) => Out::Opened(vec![v], v),
        };
        circuit.take(&shows.iter().map(out).collect::<Vec<Out>>());
    }
    assert!(circuit.ask(&mut fresh).is_empty() && !circuit.void());
    let (bits, trits) = (&tape[..RHO_DRAWS], &tape[RHO_DRAWS..RHO_DRAWS + TRIT_DRAWS]);
    let allowed: Vec<u32> = bits.iter().map(|a| pow(*a, 2)).chain(trits.iter().map(|t| pow(*t, 3))).collect();
    assert!(opened == allowed, "another value opens");
    assert!(circuit.rho().iter().all(|b| *b < 256), "a byte out of range");
    assert!(circuit.s().iter().all(|v| centre(*v).abs() <= 4), "a coefficient out of range");
    assert!(circuit.coins().iter().all(|v| !read.contains(v)), "a coin is a draw of the key");
    assert_eq!(circuit.coins(), &tape[FRESH - COINS..]);
    let shows = Sigmas::new(vec![vec![F11::of(2); 256]], vec![F11::of(3); 256]).ask(&mut fresh);
    assert!(shows.len() == 11 * 256 && shows.iter().all(|s| s.kind == Kind::Keep), "a product opens");
}

// A party refuses a list of keys that holds another key at its own place, since the others would link to whoever
// holds that key. It refuses a list with one key twice, and a committee with one helper, which would seed itself.
// The twins start.
#[test]
fn a_party_refuses_another_key_at_its_place_and_a_lone_helper() {
    let c = committee(2);
    let mut other = keys(5);
    other[1] = kem_key(&[77; 64]);
    assert_eq!(Party::new(&c, 1, &TASK, other.clone(), &own(1), &[0; 32]).err(), Some(Abort::Rule));
    assert!(Party::new(&c, 1, &TASK, keys(5), &own(1), &[0; 32]).is_ok());
    assert!(
        Party::new(&c, 0, &TASK, other, &own(0), &[0; 32]).is_ok(),
        "the caller answers for the others' keys"
    );
    let mut twice = keys(5);
    twice[4] = twice[3].clone();
    assert_eq!(Party::new(&c, 0, &TASK, twice, &own(0), &[0; 32]).err(), Some(Abort::Rule));
    let lone = Committee { helpers: 1, corrupt: 0, ..c };
    assert_eq!(Party::new(&lone, 0, &TASK, keys(3), &own(0), &[0; 32]).err(), Some(Abort::Rule));
    let pair = Committee { helpers: 2, corrupt: 0, ..c };
    assert!(Party::new(&pair, 0, &TASK, keys(4), &own(0), &[0; 32]).is_ok());
    // The coordinator's calls refuse the lone helper too.
    assert_eq!((first_message(&lone, &TASK).len(), first_message(&pair, &TASK).len()), (0, 4));
    let opened = [&[19][..], &write_lists(&[])].concat();
    assert_eq!(relay(&lone, &[opened.clone(), vec![], vec![]]).err(), Some(Abort::Malformed));
    assert!(relay(&pair, &[opened.clone(), opened, vec![], vec![]]).is_ok());
}

// Each rule of a shape refuses a shape that breaks it alone, beside the nearest shape that keeps it.
#[test]
fn each_rule_of_a_shape_refuses_alone() {
    let cases = [
        ("T >= 1", [2, 0, 3, 1, 1, 1], [2, 1, 3, 1, 1, 1]),
        ("T <= N", [2, 3, 3, 1, 1, 1], [3, 3, 3, 1, 1, 1]),
        ("N <= 1024", [1025, 2, 3, 1, 1, 1], [1024, 2, 3, 1, 1, 1]),
        ("m >= 2", [2, 2, 1, 0, 1, 1], [2, 2, 2, 0, 1, 1]),
        ("m <= 128", [2, 2, 129, 1, 1, 1], [2, 2, 128, 1, 1, 1]),
        ("k >= 1", [2, 2, 3, 1, 0, 1], [2, 2, 3, 1, 1, 1]),
        ("k <= h + 1", [2, 2, 9, 1, 3, 3], [2, 2, 9, 1, 2, 3]),
        ("k' >= k", [2, 2, 5, 1, 2, 1], [2, 2, 5, 1, 2, 2]),
        ("2 h + k + k' - 2 < m, by m", [2, 2, 4, 1, 2, 2], [2, 2, 5, 1, 2, 2]),
        ("2 h + k + k' - 2 < m, by k'", [2, 2, 5, 1, 1, 4], [2, 2, 5, 1, 1, 3]),
        ("2 h + k + k' - 2 < m, by k", [2, 2, 5, 1, 2, 3], [2, 2, 5, 1, 1, 3]),
    ];
    for (rule, broken, kept) in cases {
        let shape = |s: [usize; 6]| Committee::setting_b(s[0], s[1], s[2], s[3], s[4], s[5]);
        assert!(shape(broken).is_none() && shape(kept).is_some(), "{rule}");
    }
    // Setting A, made by hand: m = N, h = T - 1, so that the helpers' points are shares of degree T - 1, and T >= 2.
    let a = Committee::setting_a(5, 3, 1, 1).unwrap();
    let start = |c: Committee| Party::new(&c, 0, &TASK, keys(5), &own(0), &[0; 32]).err();
    assert_eq!((start(Committee { helpers: 6, ..a }), start(a)), (Some(Abort::Rule), None));
    assert_eq!(start(Committee { corrupt: 1, ..a }), Some(Abort::Rule));
    assert_eq!(start(Committee { threshold: 1, corrupt: 0, ..a }), Some(Abort::Rule));
    assert_eq!(start(Committee { threshold: 2, corrupt: 1, ..a }), None);
}

// The name of a run hashes the shape, and the links read it. A holder whose caller names another count of lanes,
// which changes the length of no message, gets no key, since all parties refuse the links. In the twin its caller
// names the same shape.
#[test]
fn a_holder_that_was_given_another_shape_gets_no_key() {
    let c = Committee::setting_b(2, 2, 5, 1, 2, 2).unwrap();
    for lanes in [1, 2] {
        let mut out = Run::new(&c, own, &seeds(&c, 100));
        out.parties[5] =
            Party::new(&Committee { lanes, ..c }, 5, &TASK, keys(7), &own(5), &[105; 32]).unwrap();
        out.until(&c, Step::Done, &mut same, &mut same);
        assert_eq!(out.results, [if lanes == 1 { Err(Abort::Echo) } else { Ok(()) }; 7]);
        assert_eq!(out.parties[5].holder_key().is_some(), lanes == 2);
    }
}

/// The name of a run of two parties, and their fresh seeds.
const NAME: Digest = [5; 64];
const TWO: [[u8; 32]; 2] = [[100; 32], [101; 32]];

// The coordinator puts its own encapsulation under party 0's fresh key in place of party 1's, so that it would know
// that half of the run key. The MAC covers the ciphertext, and party 0 refuses. The twin takes the true one.
#[test]
fn a_ciphertext_under_a_fresh_key_changed_on_the_way_is_refused() {
    for change in [true, false] {
        let mut linking = linkings(&NAME, own, &TWO);
        let (first, second) = link_messages(&mut linking);
        let mut to = route_second(&second, 0).unwrap();
        if change {
            let (ciphertext, _) = encapsulate(&first[0][..KEY_BYTES], &[9; 32]).unwrap();
            to[0][..CIPHERTEXT_BYTES].copy_from_slice(&ciphertext);
        }
        assert_eq!(linking[0].third(&to[0]).err(), if change { Some(Abort::Echo) } else { None });
        assert!(linking[1].third(&to[1]).is_ok());
    }
}

// The coordinator puts its own key in place of party 1's fresh key on the way to party 0. Each MAC covers both fresh
// keys as its sender holds them, so both ends refuse, and party 0 keeps no run key from a secret that it sent to the
// coordinator. The twin routes the true key.
#[test]
fn a_fresh_key_changed_on_the_way_is_refused_at_both_ends() {
    for change in [true, false] {
        let mut linking = linkings(&NAME, own, &TWO);
        let first: Vec<Vec<u8>> = linking.iter_mut().map(|l| l.first().unwrap()).collect();
        let mut to = route_first(&first, 0).unwrap();
        if change {
            to[0][..KEY_BYTES].copy_from_slice(&kem_key(&[77; 64]));
        }
        let second: Vec<Vec<u8>> = (0..2).map(|p| linking[p].second(&to[p]).unwrap()).collect();
        let to = route_second(&second, 0).unwrap();
        for p in 0..2 {
            assert_eq!(
                linking[p].third(&to[p]).err(),
                if change { Some(Abort::Echo) } else { None },
                "party {p}"
            );
        }
    }
}

// Anyone can encapsulate to an authentic key, so a pair key needs both secrets. An impostor that lacks a party's
// decapsulation seed plays that party, the lower or the higher one, and the other party refuses the link. The twin
// is the party itself.
#[test]
fn an_impostor_without_the_decapsulation_seed_gets_no_link() {
    for played in [0, 1] {
        for impostor in [true, false] {
            let mut linking = linkings(&NAME, own, &TWO);
            if impostor {
                let mut listed = keys(2);
                listed[played] = kem_key(&[77; 64]);
                linking[played] = Linking::new(played, &NAME, listed, &[77; 64], &[9; 32], &[0; 32]).unwrap();
            }
            let (_, second) = link_messages(&mut linking);
            let to = route_second(&second, 0).unwrap();
            let other = 1 - played;
            let end = if impostor { Some(Abort::Echo) } else { None };
            assert_eq!(linking[other].third(&to[other]).err(), end, "party {played} played");
        }
    }
}

// Whoever later reads both lasting seeds and the record forms the pair key (a control) and not the run key, from
// either pass of ciphertexts and under either label. The run key comes from the second pass under the two fresh
// decapsulation seeds, which the parties erase (the other control). Both ends hold the same two keys.
#[test]
fn the_lasting_seeds_and_the_record_give_the_pair_key_and_not_the_run_key() {
    let mut linking = linkings(&NAME, own, &TWO);
    let (first, second) = link_messages(&mut linking);
    let to = route_second(&second, 0).unwrap();
    let (low, high) = (linking[0].third(&to[0]).unwrap(), linking[1].third(&to[1]).unwrap());
    assert_eq!((low.lasting[1], low.run[1]), (high.lasting[0], high.run[0]));
    let formed = |seed: Lasting, label: &[u8], (up, down): (&[u8], &[u8])| {
        let (up, down) = (decapsulate(&seed(1), up).unwrap(), decapsulate(&seed(0), down).unwrap());
        pair_key(label, &NAME, 0, 1, (&up, &down))
    };
    let passes = [
        (&first[0][KEY_BYTES..], &first[1][KEY_BYTES..]),
        (&second[0][..CIPHERTEXT_BYTES], &second[1][..CIPHERTEXT_BYTES]),
    ];
    assert_eq!(formed(own, b"gyre-helped/pair", passes[0]), low.lasting[1], "the control on the pair key");
    for pass in passes {
        for label in [&b"gyre-helped/pair"[..], &b"gyre-helped/run"[..]] {
            assert_ne!(formed(own, label, pass), low.run[1]);
        }
    }
    let fresh: Lasting = |p| hash::digest(b"gyre-helped/link-seeds", &[&TWO[p], &own(p), &NAME]);
    assert_eq!(formed(fresh, b"gyre-helped/run", passes[1]), low.run[1], "the control on the run key");
}

// The coins of the second pass give the run keys, so they hash both seeds of the sender: the lasting one against a
// known random source, and the fresh one against a later reader of the lasting seed. Party 0 changes one of them,
// and its ciphertext under party 1's fresh key, which stays the same, is another. The control repeats both seeds.
#[test]
fn the_coins_of_the_second_pass_hash_both_seeds_of_the_sender() {
    let sent = |lasting: Lasting, seed: [u8; 32]| {
        let (first, second) = link_messages(&mut linkings(&NAME, lasting, &[seed, TWO[1]]));
        (first[1][..KEY_BYTES].to_vec(), second[0][..CIPHERTEXT_BYTES].to_vec())
    };
    let (key, ciphertext) = sent(own, TWO[0]);
    assert!(sent(own, TWO[0]).1 == ciphertext, "the control");
    let changed: Lasting = |p| if p == 0 { own_changed(p) } else { own(p) };
    for (what, other) in [("lasting", sent(changed, TWO[0])), ("fresh", sent(own, [9; 32]))] {
        assert!(other.0 == key, "party 1's fresh key moved");
        assert!(other.1 != ciphertext, "the same coin under another {what} seed");
    }
}

// The coins of an encapsulation hash the peer's key and the pass. The coordinator gives party 0 the authentic key of
// party 1 as its fresh key, and party 0 still sends another ciphertext than in the first pass. Both ciphertexts come
// from the coins of the specification (the control), and not from coins without the key or with the other pass.
#[test]
fn the_coins_hash_the_key_of_the_peer_and_the_pass() {
    let mut linking = linkings(&NAME, own, &TWO);
    let first: Vec<Vec<u8>> = linking.iter_mut().map(|l| l.first().unwrap()).collect();
    let (mut to, key) = (route_first(&first, 0).unwrap(), keys(2).remove(1));
    to[0][..KEY_BYTES].copy_from_slice(&key);
    let second = linking[0].second(&to[0]).unwrap();
    let sent = [&first[0][KEY_BYTES..], &second[..CIPHERTEXT_BYTES]];
    assert!(sent[0] != sent[1], "one ciphertext in both passes");
    let mut seeds = [0u8; 96];
    hash::stream(b"gyre-helped/link-seeds", &[&TWO[0], &own(0), &NAME]).squeeze(&mut seeds);
    let formed = |hashed: &[u8], pass: u8| {
        let parts: [&[u8]; 5] = [&seeds[64..], &own(0), hashed, &[pass], &1u32.to_le_bytes()];
        encapsulate(&key, &hash::short(b"gyre-helped/link-coins", &parts)).unwrap().0.to_vec()
    };
    for pass in [0, 1] {
        assert!(formed(&key, pass) == sent[pass as usize], "the control in pass {pass}");
        assert!(formed(&[], pass) != sent[pass as usize] && formed(&key, 1 - pass) != sent[pass as usize]);
    }
}

// A key of a pair changes with its label, the run's name, each end and the last byte of each secret, and with the
// order of the secrets. The same arguments give the same key.
#[test]
fn a_key_of_a_pair_reads_its_label_run_ends_and_both_secrets() {
    let (s, t, mut s2, mut t2) = ([1; 32], [2; 32], [1; 32], [2; 32]);
    (s2[31], t2[31]) = (0, 0);
    let all = [
        pair_key(b"gyre-helped/pair", &NAME, 0, 1, (&s, &t)),
        pair_key(b"gyre-helped/run", &NAME, 0, 1, (&s, &t)),
        pair_key(b"gyre-helped/pair", &[6; 64], 0, 1, (&s, &t)),
        pair_key(b"gyre-helped/pair", &NAME, 0, 2, (&s, &t)),
        pair_key(b"gyre-helped/pair", &NAME, 1, 2, (&s, &t)),
        pair_key(b"gyre-helped/pair", &NAME, 0, 1, (&s2, &t)),
        pair_key(b"gyre-helped/pair", &NAME, 0, 1, (&s, &t2)),
        pair_key(b"gyre-helped/pair", &NAME, 0, 1, (&t, &s)),
    ];
    for i in 0..all.len() {
        for j in 0..i {
            assert_ne!(all[i], all[j], "keys {j} and {i}");
        }
    }
    assert_eq!(all[0], pair_key(b"gyre-helped/pair", &NAME, 0, 1, (&s, &t)));
}

// No two uses share a stream: it changes with the key, the run, the use, and each end, and with the direction
// between two parties. The same arguments give the same stream.
#[test]
fn the_streams_of_a_dealing_differ_by_key_run_use_and_direction() {
    let head = |key: u8, name: u8, what: Use, from: usize, to: usize| {
        hash::uniforms(&mut levels::stream(&[key; 32], &[name; 64], what, from, to), 64)
    };
    let all = [
        head(1, 1, Use::Pad, 0, 1),
        head(2, 1, Use::Pad, 0, 1),
        head(1, 2, Use::Pad, 0, 1),
        head(1, 1, Use::Pad, 1, 0),
        head(1, 1, Use::Pad, 2, 1),
        head(1, 1, Use::Pad, 0, 2),
        head(1, 1, Use::Share, 0, 1),
        head(1, 1, Use::Level, 0, 1),
        head(1, 1, Use::Mask, 0, 1),
        head(1, 1, Use::MaskPad, 0, 1),
    ];
    for i in 0..all.len() {
        for j in 0..i {
            assert_eq!(agree(&all[i], &all[j]), 0, "streams {j} and {i}");
        }
    }
    assert_eq!(all[0], head(1, 1, Use::Pad, 0, 1));
}
