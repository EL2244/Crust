//! The guards of a batch, one property for each test: what the coordinator cannot change, replay or read, and what a
//! helper holds back. Each refusal stands beside a twin that passes, and each reading that must fail stands beside
//! the same reading with the keys that open it.
use gyre_helped::check::{self, Fold, Log};
use gyre_helped::deal::{self, Use, pair_stream};
use gyre_helped::engine::{Helper, Relay, Step, Tag, check_counts, coin_sharings, relay};
use gyre_helped::extension::F16;
use gyre_helped::field::{add, mul, neg, pow, sub};
use gyre_helped::hash::{self, Digest};
use gyre_helped::pack::{Geometry, dot, invert, point, weights};
use gyre_helped::shows::{Fresh, Kind, Out, Program, Show};
use gyre_helped::wire::{Abort, Reader, Writer};
use std::collections::BTreeSet;

/// For fresh a and b in each lane: a b kept and a^2 opened, then a (b + i) kept and b (a + i) opened for each i below
/// more, and in a second round (a b) b opened and a b + 3 b kept.
struct Toy {
    more: usize,
    declared: [usize; 2],
    round: usize,
    a: u32,
    b: u32,
    ab: u32,
}

impl Toy {
    fn new(more: usize) -> Toy {
        Toy { more, declared: [more + 2; 2], round: 0, a: 0, b: 0, ab: 0 }
    }
}

impl Program for Toy {
    fn fresh(&self) -> usize {
        2
    }
    fn shows(&self) -> [usize; 2] {
        self.declared
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.round += 1;
        let mut out = Vec::new();
        if self.round == 1 {
            (self.a, self.b) = (fresh.take(), fresh.take());
            out.push(Show::product(self.a, self.b, Kind::Keep));
            out.push(Show::product(self.a, self.a, Kind::Open));
            for i in 1..=self.more as u32 {
                out.push(Show::product(self.a, add(self.b, i), Kind::Keep));
                out.push(Show::product(self.b, add(self.a, i), Kind::Open));
            }
        } else if self.round == 2 {
            let mut sum = Show::new(Kind::Keep);
            sum.plus(add(self.ab, mul(3, self.b)));
            out.push(Show::product(self.ab, self.b, Kind::Open));
            out.push(sum);
        }
        out
    }
    fn take(&mut self, outs: &[Out]) {
        if self.round == 1 {
            self.ab = outs[0].point();
        }
    }
}

/// Helpers m, corrupt helpers h and lanes k.
type Cell = (usize, usize, usize);
/// The cell of a test that names no other, with 43 pairs, which the check folds twice.
const CELL: Cell = (9, 2, 3);
const MORE: usize = 20;
const TASK: [u8; 32] = [9; 32];
const KID: Digest = [1; 64];

/// The pair key of helpers i and j.
fn key(i: usize, j: usize) -> [u8; 32] {
    hash::short(b"gyre-helped/test", &[&[i.min(j) as u8, i.max(j) as u8]])
}

fn keys(m: usize, i: usize) -> Vec<[u8; 32]> {
    (0..m).map(|j| key(i, j)).collect()
}

/// A batch that runs round by round, with the messages that are due and a record of the rounds so far.
struct Batch {
    geo: Geometry,
    helpers: Vec<Helper<Toy>>,
    due: Vec<Vec<u8>>,
    results: Vec<Result<(), Abort>>,
    /// The messages that each helper has answered.
    answered: Vec<usize>,
    /// For each round: helper 0's step before it, all messages, all replies, and helper 0's digest after it.
    steps: Vec<Step>,
    messages: Vec<Vec<Vec<u8>>>,
    replies: Vec<Vec<Vec<u8>>>,
    digests: Vec<Digest>,
}

impl Batch {
    /// A batch before its first message, under the given kid and seeds.
    fn with((m, h, k): Cell, kid: Digest, seed: impl Fn(usize) -> u8, toy: impl Fn() -> Toy) -> Batch {
        let geo = Geometry::new(m, h, k).unwrap();
        let helpers =
            (0..m).map(|i| Helper::new(&geo, i, keys(m, i), kid, TASK, &[seed(i); 32], toy())).collect();
        Batch {
            geo,
            helpers,
            due: vec![TASK.to_vec(); m],
            results: vec![Ok(()); m],
            answered: vec![0; m],
            steps: Vec::new(),
            messages: Vec::new(),
            replies: Vec::new(),
            digests: Vec::new(),
        }
    }

    /// A batch after its first rounds.
    fn after(cell: Cell, more: usize, rounds: usize) -> Batch {
        let mut batch = Batch::with(cell, KID, |i| i as u8, || Toy::new(more));
        batch.go(rounds);
        batch
    }

    /// A whole honest batch.
    fn honest(cell: Cell, more: usize) -> Batch {
        let batch = Batch::after(cell, more, usize::MAX);
        assert!(batch.passed(), "{:?}", batch.results);
        batch
    }

    fn passed(&self) -> bool {
        self.helpers.iter().all(|x| x.step() == Step::Passed)
    }

    /// Runs until this many rounds are made, a helper refuses or all have passed.
    fn go(&mut self, rounds: usize) {
        while self.steps.len() < rounds && !self.passed() && self.results.iter().all(|r| r.is_ok()) {
            self.steps.push(self.helpers[0].step());
            let mut replies = vec![Vec::new(); self.geo.m];
            for i in 0..self.geo.m {
                match self.helpers[i].round(&self.geo, &self.due[i]) {
                    Ok(reply) => (replies[i], self.answered[i]) = (reply, self.answered[i] + 1),
                    Err(e) => self.results[i] = Err(e),
                }
            }
            self.messages.push(self.due.clone());
            self.digests.push(self.helpers[0].digest());
            if !self.passed() && self.results.iter().all(|r| r.is_ok()) {
                self.due = match relay(&self.geo, &replies).unwrap() {
                    Relay::All(b) => vec![b; self.geo.m],
                    Relay::Each(v) => v,
                };
            }
            self.replies.push(replies);
        }
    }

    /// Runs to the end, and gives each helper's result.
    fn end(&mut self) -> Vec<Result<(), Abort>> {
        self.go(usize::MAX);
        self.results.clone()
    }

    /// The rounds whose message came at a step of the given kind.
    fn rounds(&self, at: impl Fn(Step) -> bool) -> Vec<usize> {
        (0..self.steps.len()).filter(|&r| at(self.steps[r])).collect()
    }

    /// Adds to values of the broadcast of lanes that is due, alike for all helpers.
    fn lie(&mut self, lies: &[(usize, u32)]) {
        let mut lanes = list(&self.due[0]);
        for &(at, by) in lies {
            lanes[at] = add(lanes[at], by);
        }
        let mut w = Writer::new();
        w.values(&lanes);
        self.due = vec![w.finish(); self.geo.m];
    }
}

/// The one list of a message.
fn list(bytes: &[u8]) -> Vec<u32> {
    Reader::new(bytes).list(1 << 20).unwrap()
}

/// The m lists of a broadcast of openings.
fn lists(bytes: &[u8]) -> Vec<Vec<u32>> {
    let mut r = Reader::new(bytes);
    let m = r.number(128).unwrap();
    (0..m).map(|_| r.list(1 << 20).unwrap()).collect()
}

/// A list and a MAC for each of m helpers, as a delivery holds them, and a routed reply after its tag and count.
fn parts(bytes: &[u8], m: usize) -> (Vec<Vec<u32>>, Vec<[u8; 32]>) {
    let mut r = Reader::new(bytes);
    (0..m).map(|_| (r.list(1 << 20).unwrap(), r.short().unwrap())).unzip()
}

/// The same delivery with other MACs.
fn with_macs(bytes: &[u8], macs: &[[u8; 32]]) -> Vec<u8> {
    let (values, _) = parts(bytes, macs.len());
    let mut w = Writer::new();
    for i in 0..macs.len() {
        w.values(&values[i]);
        w.bytes(&macs[i]);
    }
    w.finish()
}

/// Column c of a list for each helper.
fn column(all: &[Vec<u32>], c: usize) -> Vec<u32> {
    all.iter().map(|l| l[c]).collect()
}

/// The stage of the echo that a helper tests at this step, as section 6 of the specification numbers it.
fn stage(step: Step) -> Option<u32> {
    match step {
        Step::Echo => Some(0),
        Step::Dealt => Some(u32::MAX - 2),
        Step::FoldEcho(f) => Some(1 + f as u32),
        Step::Sealed => Some(u32::MAX - 1),
        Step::Last => Some(u32::MAX),
        _ => None,
    }
}

// A helper stops at its first refusal. At each step it refuses a message that is one byte short, and then the true
// message too. It gives out its program at no step before it has passed, and not after a refusal. The twin takes the
// true message first, and gives out its program at the end.
#[test]
fn a_helper_stops_at_its_first_refusal_and_gives_outputs_only_once_it_has_passed() {
    let given = |x: &mut Helper<Toy>| (x.program().is_some(), x.program_mut().is_some());
    let mut honest = Batch::honest(CELL, MORE);
    assert!(honest.helpers.iter_mut().all(|x| given(x) == (true, true)));
    for r in 0..honest.steps.len() {
        let mut batch = Batch::after(CELL, MORE, r);
        let Batch { geo, helpers, due, .. } = &mut batch;
        assert!(helpers.iter_mut().all(|x| given(x) == (false, false)), "outputs at {:?}", honest.steps[r]);
        assert!(helpers[0].round(geo, &due[0][..due[0].len() - 1]).is_err());
        assert_eq!(helpers[0].round(geo, &due[0]), Err(Abort::Step), "at {:?}", honest.steps[r]);
        assert_eq!((helpers[0].step(), given(&mut helpers[0])), (Step::Failed, (false, false)));
        assert!(helpers[1].round(geo, &due[1]).is_ok(), "the twin at {:?}", honest.steps[r]);
    }
}

// Each of the six echoes is the MAC that the specification states: under the pair key, on rid, the sender, the
// receiver, the stage and the digest. The control reads it in the other direction.
#[test]
fn each_echo_is_a_mac_on_the_batch_the_direction_the_stage_and_the_digest() {
    let batch = Batch::honest(CELL, MORE);
    let (m, rid, echoes) = (CELL.0, batch.helpers[0].rid(), batch.rounds(|s| stage(s).is_some()));
    assert_eq!(echoes.len(), 6);
    for r in echoes {
        let stage = stage(batch.steps[r]).unwrap().to_le_bytes();
        let mac = |i: usize, j: usize| {
            let (a, b) = ((i as u32).to_le_bytes(), (j as u32).to_le_bytes());
            hash::short(b"gyre-helped/echo", &[&key(i, j), &rid, &a, &b, &stage, &batch.digests[r - 1]])
        };
        for j in 0..m {
            let (_, macs) = parts(&batch.messages[r][j], m);
            for i in (0..m).filter(|&i| i != j) {
                assert!(macs[i] == mac(i, j) && macs[i] != mac(j, i), "{:?}, {i} to {j}", batch.steps[r]);
            }
        }
    }
}

// At each echo a helper tests the MAC of each other helper in each byte, and sends nothing if one is false: no point
// of a coin and no last opening leaves. The twin changes no bit.
#[test]
fn a_false_mac_of_any_helper_stops_each_echo() {
    let (m, honest) = (CELL.0, Batch::honest(CELL, MORE));
    let mut bytes = BTreeSet::new();
    for (n, r) in honest.rounds(|s| stage(s).is_some()).into_iter().enumerate() {
        for (from, flip) in (1..m).map(|i| (i, 1)).chain([(1, 0)]) {
            let mut batch = Batch::after(CELL, MORE, r);
            let (_, mut macs) = parts(&batch.due[0], m);
            let at = (8 * n + from) % 32;
            macs[from][at] ^= flip;
            bytes.insert(at);
            batch.due[0] = with_macs(&batch.due[0], &macs);
            let want = if flip == 1 { (Err(Abort::Echo), r) } else { (Ok(()), honest.steps.len()) };
            assert_eq!((batch.end()[0], batch.answered[0]), want, "{:?}, helper {from}", honest.steps[r]);
        }
    }
    assert_eq!(bytes.len(), 32, "each byte was tried");
}

// No other MACs stand for an echo: not the helper's own sent back, not those of the echo before, and not those of
// the same echo in another batch under the same keys and task. The twin takes those of a replay on the same seeds.
#[test]
fn an_echo_sent_back_or_replayed_is_refused() {
    let (m, honest) = (CELL.0, Batch::honest(CELL, MORE));
    let mut other = Batch::with(CELL, KID, |i| 100 + i as u8, || Toy::new(MORE));
    assert!(other.end().iter().all(|r| r.is_ok()));
    let echoes = honest.rounds(|s| stage(s).is_some());
    for (n, &r) in echoes.iter().enumerate() {
        let macs = |batch: &Batch, r: usize| parts(&batch.messages[r][0], m).1;
        let mut cases = vec![
            ("sent back", parts(&honest.replies[r - 1][0][5..], m).1, Err(Abort::Echo)),
            ("another batch", macs(&other, r), Err(Abort::Echo)),
            ("the twin", macs(&honest, r), Ok(())),
        ];
        if n > 0 {
            cases.push(("the echo before", macs(&honest, echoes[n - 1]), Err(Abort::Echo)));
        }
        for (what, macs, want) in cases {
            let mut batch = Batch::after(CELL, MORE, r);
            batch.due[0] = with_macs(&batch.due[0], &macs);
            assert_eq!(batch.end()[0], want, "{what} at {:?}", honest.steps[r]);
            assert_eq!(batch.answered[0] == r, want.is_err());
        }
    }
}

// The check finds a false lane that all helpers got alike: in each lane, in kept and opened shows of both rounds, and
// in the shows of each fold, whether the check folds once, twice or three times. The twin writes the lanes anew.
#[test]
fn a_false_lane_is_caught_in_each_lane_of_each_kind_of_show() {
    let (m, k) = (CELL.0, CELL.2);
    for (more, folds) in [(2, 1), (MORE, 2), (140, 3)] {
        let honest = Batch::honest(CELL, more);
        assert_eq!(honest.rounds(|s| matches!(s, Step::Folded(_))).len(), folds);
        for r in honest.rounds(|s| matches!(s, Step::Run | Step::Folded(_))) {
            let shows = list(&honest.messages[r][0]).len() / k;
            for show in BTreeSet::from([0, 1, shows - 2, shows - 1]) {
                for (lane, by) in (0..k).map(|s| (s, 1)).chain([(0, 0)]) {
                    let mut batch = Batch::after(CELL, more, r);
                    batch.lie(&[(k * show + lane, by)]);
                    let want = if by == 1 { Err(Abort::Check) } else { Ok(()) };
                    assert_eq!(batch.end(), vec![want; m], "round {r}, show {show}, lane {lane}");
                }
            }
        }
    }
}

// Each show takes its own power of the coin, and each lane has its own test, so two lies that sum to zero do not
// cancel: in two kept shows, two opened ones, one of each, the first and last of a round, two lanes of a show, or two
// rounds. The twin lies by 0.
#[test]
fn lies_that_sum_to_zero_do_not_cancel() {
    let (m, k) = (CELL.0, CELL.2);
    let first = Batch::honest(CELL, MORE).rounds(|s| s == Step::Run)[0];
    let last = 2 * MORE + 1;
    for by in [1, 0] {
        let want = vec![if by == 1 { Err(Abort::Check) } else { Ok(()) }; m];
        for (x, y) in
            [(2 * k, 4 * k), (3 * k, 5 * k), (2 * k + 1, 3 * k + 1), (2, last * k + 2), (3 * k, 3 * k + 1)]
        {
            let mut batch = Batch::after(CELL, MORE, first);
            batch.lie(&[(x, by), (y, neg(by))]);
            assert_eq!(batch.end(), want, "values {x} and {y}");
        }
        let mut batch = Batch::after(CELL, MORE, first);
        batch.lie(&[(k, by)]);
        batch.go(first + 1);
        batch.lie(&[(0, neg(by))]);
        assert_eq!(batch.end(), want, "two rounds");
    }
}

// Each column of each opening must fit degree d itself. The coordinator adds to one column, in its message to helper
// 0, a polynomial of degree d + 1 that is zero at that helper's place, so that its own point stands. In the twin the
// polynomial has degree d, the points fit, and another test refuses them.
#[test]
fn an_opened_column_of_degree_d_plus_one_does_not_fit() {
    let honest = Batch::honest(CELL, MORE);
    let (m, d) = (CELL.0, honest.geo.d as u32);
    let openings = honest.rounds(|s| matches!(s, Step::Coin(_) | Step::Final));
    assert_eq!(openings.len(), 4);
    for r in openings {
        let truth = lists(&honest.messages[r][0]);
        for c in 0..truth[0].len() {
            for degree in [d + 1, d] {
                let mut w = Writer::new();
                w.number(m);
                for a in 0..m {
                    let mut values = truth[a].clone();
                    values[c] = add(values[c], mul(sub(point(a), point(0)), pow(point(a), degree - 1)));
                    w.values(&values);
                }
                let mut batch = Batch::after(CELL, MORE, r);
                batch.due[0] = w.finish();
                let result = batch.end()[0];
                if degree > d {
                    assert_eq!((result, batch.answered[0]), (Err(Abort::Fit), r), "round {r}, column {c}");
                } else {
                    let product = honest.steps[r] == Step::Final && c < 48;
                    assert_eq!(result, Err(if product { Abort::Check } else { Abort::Echo }), "the twin");
                }
            }
        }
    }
}

// Each show leaves under a cover of its own. With eleven helpers and 2d = 8 the points of a bare product fit degree 8
// (the control). What the helpers send for a show, of the program or of a fold, misses that fit at both further
// points, and by other amounts for each show.
#[test]
fn each_show_leaves_under_a_cover_of_its_own() {
    let batch = Batch::honest((11, 2, 3), MORE);
    let rows = weights(&(0..9).map(point).collect::<Vec<_>>(), &[point(9), point(10)]);
    let miss = |points: &[u32]| [0, 1].map(|r| sub(dot(&rows[r], &points[..9]), points[9 + r]));
    let toys: Vec<&Toy> = batch.helpers.iter().map(|x| x.program().unwrap()).collect();
    assert_eq!(miss(&toys.iter().map(|t| mul(t.a, t.b)).collect::<Vec<_>>()), [0, 0]);
    let (mut seen, mut shows) = (BTreeSet::new(), 0);
    for replies in batch.replies.iter().filter(|r| r[0].first() == Some(&(Tag::Show as u8))) {
        let sent: Vec<Vec<u32>> = replies.iter().map(|r| list(&r[1..])).collect();
        for c in 0..sent[0].len() {
            let miss = miss(&column(&sent, c));
            assert!(miss[0] != 0 && miss[1] != 0 && seen.insert(miss), "show {shows}");
            shows += 1;
        }
    }
    assert_eq!(shows, 2 * (MORE + 2) + check_counts(3, 2 * MORE + 3).1);
}

/// The lanes of the random sharings that a phase of dealing gives, which the pair keys open: lane s of sharing u at
/// [s][u].
fn random_lanes(geo: &Geometry, rid: &Digest, phase: u8, counts: (usize, usize)) -> Vec<Vec<u32>> {
    let (m, dr, dc) = (geo.m, deal::dealings(geo, counts.0), deal::dealings(geo, counts.1));
    let dealt: Vec<_> = (0..m).map(|i| deal::deal(geo, i, &keys(m, i), rid, phase, dr, dc)).collect();
    let points: Vec<Vec<u32>> = (0..m)
        .map(|j| {
            let incoming: Vec<Vec<u32>> = dealt.iter().map(|d| d.0[j].clone()).collect();
            deal::receive(geo, j, &keys(m, j), rid, phase, &incoming, &dealt[j].1, counts).0
        })
        .collect();
    let lanes: Vec<Vec<u32>> = (0..counts.0).map(|u| geo.lanes(&column(&points, u))).collect();
    (0..geo.k).map(|s| column(&lanes, s)).collect()
}

/// 16 values of a stream.
fn element(label: &[u8], parts: &[&[u8]]) -> F16 {
    F16::at(&hash::values(label, parts, 16), 0)
}

/// Asserts that the seen values are the bare ones plus the masks, and that no bare value shows.
fn masked(what: &str, seen: &[u32], bare: &[u32], masks: &[u32]) {
    assert!(seen.len() == bare.len() && seen.len() == masks.len());
    for i in 0..seen.len() {
        assert_ne!(seen[i], bare[i], "{what}: value {i} opens bare");
        assert_eq!(seen[i], add(bare[i], masks[i]), "{what}: value {i} under its mask");
    }
}

// What the coordinator reads in a batch hides the lanes. The test opens both dealings with the pair keys and follows
// each lane in the clear. Kept shows, the shows of each fold, both sides of the last pair and the test of degree
// open under random sharings, each used once, and the coins open others.
#[test]
fn a_batch_opens_only_masked_values() {
    let batch = Batch::honest(CELL, MORE);
    let (geo, k, rid, pairs) = (&batch.geo, CELL.2, batch.helpers[0].rid(), 2 * MORE + 3);
    let first = random_lanes(geo, &rid, 1, (2 + MORE + 2, 2 * (MORE + 2)));
    let second = random_lanes(geo, &rid, 2, check_counts(k, pairs));
    let at = |step: Step| batch.rounds(|s| s == step)[0];
    // Lane s of each value of a broadcast of lanes, and of each column of an opening.
    let shown =
        |r: usize, s: usize| Vec::from_iter(list(&batch.messages[r][0]).into_iter().skip(s).step_by(k));
    let opened = |r: usize| {
        let all = lists(&batch.messages[r][0]);
        Vec::from_iter((0..all[0].len()).map(|c| geo.lanes(&column(&all, c))))
    };
    let coin = |n: usize| {
        let (r, index) = (at(Step::Coin(n as u8)), (n as u32).to_le_bytes());
        element(b"gyre-helped/coin", &[&batch.digests[r], &index, &hash::bytes_of(&opened(r).concat())])
    };
    let (gamma, rho) = (coin(0), [coin(1), coin(2)]);
    let delta =
        element(b"gyre-helped/degree", &[&batch.digests[at(Step::Sealed)], &hash::bytes_of(&rho[1].0)]);
    let flat = |v: &[F16]| Vec::from_iter(v.iter().flat_map(|e| e.0));
    let minus = |v: &[u32]| Vec::from_iter(v.iter().map(|x| neg(*x)));
    for s in 0..k {
        let (mut toy, mut fresh, mut log) =
            (Toy::new(MORE), Fresh::of(first[s][..2].to_vec()), Log::default());
        let mut masks = first[s][2..].iter();
        for r in batch.rounds(|s| s == Step::Run) {
            let (shows, seen, mut outs) = (toy.ask(&mut fresh), shown(r, s), Vec::new());
            for (t, show) in shows.iter().enumerate() {
                let v = show.value();
                if show.kind == Kind::Keep {
                    masked("a kept show", &[seen[t]], &[v], &[neg(*masks.next().unwrap())]);
                } else {
                    assert_eq!(seen[t], v, "an opened show");
                }
                log.record(show, v);
                outs.push(Out::Kept(v));
            }
            toy.take(&outs);
        }
        let mut left = &second[s][..];
        let mut take = |n: usize| {
            let (taken, rest) = left.split_at(n);
            left = rest;
            taken
        };
        let n = coin_sharings(k);
        assert_eq!(column(&opened(at(Step::Coin(0))), s), take(n), "the first coin");
        let fold = Fold::new(16, pairs, false);
        let h = check::first_products(&fold, &log, gamma);
        masked("the first fold", &shown(at(Step::Folded(0)), s), &flat(&h), &minus(take(16 * h.len())));
        assert_eq!(column(&opened(at(Step::Coin(1))), s), take(n), "the coin of the first fold");
        let lambda = check::lagrange_at(&Vec::from_iter(1..17), rho[0]);
        let u = check::first_at_coin(&fold, &log, gamma, &lambda);
        let v = check::at_coin(&fold, check::first_right(&log), &lambda, 0u32);
        let (fold, chunk) = (Fold::new(3, 3, true), [F16::at(take(16), 0), F16::at(take(16), 0)]);
        let h = check::products(&fold, &u, &v, (chunk[0], chunk[1]));
        masked("the last fold", &shown(at(Step::Folded(1)), s), &flat(&h), &minus(take(16 * h.len())));
        assert_eq!(column(&opened(at(Step::Coin(2))), s), take(n), "the coin of the last fold");
        let (lambda, last) = (check::lagrange_at(&[0, 1, 2, 3], rho[1]), column(&opened(at(Step::Final)), s));
        for (side, w) in [&u, &v].into_iter().enumerate() {
            let bare = check::at_coin(&fold, w, &lambda, F16::ZERO)[0];
            masked(
                "the last pair",
                &last[16 * side..16 * side + 16],
                &bare.0,
                &chunk[side].times(lambda[0]).0,
            );
        }
        let (mut sum, mut power) = (F16::ZERO, delta);
        for r in &first[s] {
            (sum, power) = (sum.plus(power.scale(*r)), power.times(delta));
        }
        masked("the test of degree", &last[48..], &sum.0, take(16));
        assert!(left.is_empty());
    }
}

// The batch's name hashes kid and the nonce of each helper, so that one honest seed makes a new name, and with it
// new dealings at every helper. The control repeats the batch and finds both again.
#[test]
fn the_name_of_a_batch_reads_kid_and_each_nonce() {
    let m = CELL.0;
    let start = |kid: Digest, changed: usize| {
        let mut batch = Batch::with(CELL, kid, |i| i as u8 + 100 * (i == changed) as u8, || Toy::new(MORE));
        batch.go(2);
        (batch.helpers[0].rid(), batch.replies.remove(1))
    };
    let (rid, dealings) = start(KID, m);
    assert!(start(KID, m) == (rid, dealings.clone()), "the control");
    let others = (0..m).map(|j| start(KID, j)).chain([start([2; 64], m)]);
    for (j, (other, dealt)) in others.enumerate() {
        assert!(other != rid && (0..m).all(|i| dealt[i] != dealings[i]), "case {j}");
    }
}

// A dealer's points travel under pads. At nine helpers and d = 2 each dealer sends five points of each random sharing
// and one of each cover. As sent, or less the pads of another key, the five do not fit degree d and the one is not
// the point that clears the cover's lanes. Less the pads of the pair keys both hold.
#[test]
fn a_dealing_opens_under_the_pair_keys_alone() {
    let batch = Batch::after((9, 1, 2), MORE, 2);
    let (geo, m, rid) = (&batch.geo, 9, batch.helpers[0].rid());
    let (dr, dc) = (deal::dealings(geo, MORE + 4), deal::dealings(geo, 2 * MORE + 4));
    for i in 0..m {
        let (sent, _) = parts(&batch.replies[1][i][5..], m);
        let stream = |key: &[u8; 32], what: Use, j: usize, n: usize| {
            hash::uniforms(&mut pair_stream(key, &rid, 1, what, i, j), n)
        };
        let to: Vec<usize> = (0..m).filter(|&j| j != i && !geo.seeded[i].contains(&j)).collect();
        let rows = weights(&[point(to[0]), point(to[1]), point(to[2])], &[point(to[3]), point(to[4])]);
        let (next, solved) = ((i + 1) % m, &geo.solved[i]);
        let drawn: Vec<Vec<u32>> = (0..m)
            .map(|j| if solved.contains(&j) { vec![0; dc] } else { stream(&key(i, j), Use::Cover, j, dc) })
            .collect();
        assert!(to.len() == 5 && solved[1] == next && sent[next].len() == dc);
        for keys in [None, Some(false), Some(true)] {
            let less = |j: usize| match keys {
                None => sent[j].clone(),
                Some(own) => {
                    let pads = stream(&if own { key(i, j) } else { key(m, m) }, Use::Pad, j, sent[j].len());
                    (0..pads.len()).map(|u| sub(sent[j][u], pads[u])).collect()
                }
            };
            let (points, cover) = (Vec::from_iter(to.iter().map(|&j| less(j))), less(next));
            for u in 0..dr {
                let p = column(&points, u);
                let fit = [0, 1].map(|r| dot(&rows[r], &p[..3]) == p[3 + r]);
                assert_eq!(fit, [keys == Some(true); 2], "dealer {i}, sharing {u}, keys {keys:?}");
            }
            for u in 0..dc {
                let clears = cover[u] == dot(&geo.cover[i][1], &column(&drawn, u));
                assert_eq!(clears, keys == Some(true), "dealer {i}, cover {u}, keys {keys:?}");
            }
        }
    }
}

// The streams of a dealing differ by key, batch, phase, use, dealer and receiver. The control repeats one.
#[test]
fn the_streams_of_a_dealing_differ_by_each_input() {
    let first = |key: u8, rid: u8, phase: u8, what: Use, i: usize, j: usize| {
        hash::uniforms(&mut pair_stream(&[key; 32], &[rid; 64], phase, what, i, j), 4)
    };
    let all = [
        first(1, 1, 1, Use::Random, 0, 1),
        first(2, 1, 1, Use::Random, 0, 1),
        first(1, 2, 1, Use::Random, 0, 1),
        first(1, 1, 2, Use::Random, 0, 1),
        first(1, 1, 1, Use::Cover, 0, 1),
        first(1, 1, 1, Use::Pad, 0, 1),
        first(1, 1, 1, Use::Random, 1, 0),
        first(1, 1, 1, Use::Random, 2, 1),
        first(1, 1, 1, Use::Random, 0, 2),
    ];
    assert_eq!(BTreeSet::from_iter(all.concat()).len(), 4 * all.len());
    assert_eq!(first(1, 1, 1, Use::Random, 0, 1), all[0]);
}

// The m - h outputs of a dealing are uniform whichever h dealers are corrupt: the weights on any m - h dealers form
// an invertible matrix. The control repeats a row.
#[test]
fn any_honest_dealers_make_the_outputs_uniform() {
    for (m, h, k) in [(5, 2, 1), CELL, (11, 3, 3)] {
        let geo = Geometry::new(m, h, k).unwrap();
        assert!(geo.extract.len() == m - h && deal::dealings(&geo, 3 * (m - h) + 1) == 4);
        for set in (0..1u32 << m).filter(|set| set.count_ones() as usize == m - h) {
            let on = |row: &Vec<u32>| Vec::from_iter((0..m).filter(|i| set >> i & 1 == 1).map(|i| row[i]));
            let mut square: Vec<Vec<u32>> = geo.extract.iter().map(on).collect();
            assert!(invert(&square).is_some(), "{m} helpers, set {set:b}");
            square[1] = square[0].clone();
            assert!(invert(&square).is_none());
        }
    }
}

// A program that makes one kept or one opened show more than it declared has no mask or cover left for it: the round
// is refused and nothing of it leaves. The twin declares all its shows.
#[test]
fn a_program_with_more_shows_than_it_declared_is_refused() {
    let (m, all) = (CELL.0, MORE + 2);
    // A kept show that is declared as opened has a cover and lacks a mask.
    for (declared, want) in
        [([all - 1, all + 1], Err(Abort::Rule)), ([all, all - 1], Err(Abort::Rule)), ([all, all], Ok(()))]
    {
        let mut batch = Batch::with(CELL, KID, |i| i as u8, || Toy { declared, ..Toy::new(MORE) });
        assert_eq!(batch.end(), vec![want; m], "{declared:?}");
        if want.is_err() {
            assert_eq!(batch.answered, vec![3; m], "the second round of shows left");
        }
    }
}
