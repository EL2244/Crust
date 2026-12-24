//! The engine and its batch check on a small program: a true batch passes and leaves sharings that fit, and each
//! kind of lie is refused beside a twin that passes.
use gyre_helped::engine::{Helper, Relay, Step, relay};
use gyre_helped::field::{Q, add, mul};
use gyre_helped::pack::Geometry;
use gyre_helped::shows::{Fresh, Kind, Out, Program, Show};
use gyre_helped::wire::{Abort, Reader, Writer, same};

/// a b kept, a^2 opened, then (a b) b opened and (a b) + 3 b kept, for fresh a and b in each lane.
struct Toy {
    round: usize,
    a: u32,
    b: u32,
    ab: u32,
    last: u32,
    squares: Vec<u32>,
}

impl Toy {
    fn new() -> Toy {
        Toy { round: 0, a: 0, b: 0, ab: 0, last: 0, squares: Vec::new() }
    }
}

impl Program for Toy {
    fn fresh(&self) -> usize {
        2
    }
    fn shows(&self) -> [usize; 2] {
        [2 + 20, 2 + 20]
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.round += 1;
        match self.round {
            1 => {
                self.a = fresh.take();
                self.b = fresh.take();
                let mut out = vec![
                    Show::product(self.a, self.b, Kind::Keep),
                    Show::product(self.a, self.a, Kind::Open),
                ];
                // Padding shows, so that the check folds more than once.
                for i in 0..20 {
                    out.push(Show::product(self.a, add(self.b, i), Kind::Keep));
                    out.push(Show::product(self.b, add(self.a, i), Kind::Open));
                }
                out
            }
            2 => {
                let last = Show::product(self.ab, self.b, Kind::Open);
                let mut keep = Show::new(Kind::Keep);
                keep.plus(add(self.ab, mul(3, self.b)));
                vec![last, keep]
            }
            _ => Vec::new(),
        }
    }
    fn take(&mut self, outs: &[Out]) {
        if self.round == 1 {
            self.ab = outs[0].point();
            self.squares = outs[1].lanes().to_vec();
        } else {
            self.last = outs[1].point();
        }
    }
}

type Tamper = dyn FnMut(usize, usize, Vec<u8>) -> Vec<u8>;

/// Runs one batch with m helpers; reply may change helper i's reply at round r, and message may change the
/// coordinator's message to helper i at round r. Gives the helpers and each helper's result.
fn batch(
    m: usize,
    h: usize,
    k: usize,
    reply: &mut Tamper,
    message: &mut Tamper,
) -> (Vec<Helper<Toy>>, Vec<Result<(), Abort>>) {
    batch_beside((m, h, k), reply, message, None)
}

/// The same, where helper 0 may be given another geometry at one round.
fn batch_beside(
    (m, h, k): (usize, usize, usize),
    reply: &mut Tamper,
    message: &mut Tamper,
    other: Option<(usize, &Geometry)>,
) -> (Vec<Helper<Toy>>, Vec<Result<(), Abort>>) {
    let geo = Geometry::new(m, h, k).unwrap();
    let key = |a: usize, b: usize| {
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        let mut key = [0u8; 32];
        key[0] = lo as u8;
        key[1] = hi as u8;
        key[2] = 1;
        key
    };
    let task = [9u8; 32];
    let mut helpers: Vec<Helper<Toy>> = (0..m)
        .map(|i| {
            let keys = (0..m).map(|j| key(i, j)).collect();
            Helper::new(&geo, i, keys, [1; 64], task, &[i as u8 + 50; 32], Toy::new())
        })
        .collect();
    let mut results: Vec<Result<(), Abort>> = vec![Ok(()); m];
    let mut to: Vec<Vec<u8>> = vec![task.to_vec(); m];
    for round in 0..200 {
        let mut replies = Vec::with_capacity(m);
        for i in 0..m {
            let msg = message(i, round, to[i].clone());
            let given = match other {
                Some((at, g)) if i == 0 && at == round => g,
                _ => &geo,
            };
            match helpers[i].round(given, &msg) {
                Ok(r) => replies.push(reply(i, round, r)),
                Err(e) => {
                    results[i] = Err(e);
                    replies.push(Vec::new());
                }
            }
        }
        if helpers.iter().all(|x| x.step() == Step::Passed) || results.iter().any(|r| r.is_err()) {
            break;
        }
        match relay(&geo, &replies) {
            Ok(Relay::All(b)) => to = vec![b; m],
            Ok(Relay::Each(v)) => to = v,
            Err(e) => {
                results = vec![Err(e); m];
                break;
            }
        }
    }
    (helpers, results)
}

fn honest() -> Box<Tamper> {
    Box::new(|_, _, b| b)
}

/// Adds 1 to one value of a list that starts after the tag byte.
fn bump(mut bytes: Vec<u8>, at: usize) -> Vec<u8> {
    let tag = bytes.remove(0);
    let mut r = Reader::new(&bytes);
    let mut v = r.list(1 << 26).unwrap();
    v[at] = add(v[at], 1);
    let mut w = Writer::new();
    w.bytes(&[tag]);
    w.values(&v);
    w.finish()
}

fn points(helpers: &[Helper<Toy>], of: impl Fn(&Toy) -> u32) -> Vec<u32> {
    helpers.iter().map(|x| of(x.program().unwrap())).collect()
}

#[test]
fn a_true_batch_passes_and_its_kept_values_fit() {
    for (m, h, k) in [(5, 2, 1), (9, 2, 3), (13, 4, 3)] {
        let geo = Geometry::new(m, h, k).unwrap();
        let (helpers, results) = batch(m, h, k, &mut *honest(), &mut *honest());
        assert!(results.iter().all(|r| r.is_ok()), "{results:?}");
        assert!(helpers.iter().all(|x| x.step() == Step::Passed));
        let (a, b, ab, last) = (
            geo.lanes(&points(&helpers, |t| t.a)),
            geo.lanes(&points(&helpers, |t| t.b)),
            points(&helpers, |t| t.ab),
            points(&helpers, |t| t.last),
        );
        assert!(geo.fits(&ab, geo.d) && geo.fits(&last, geo.d));
        let (ab, last) = (geo.lanes(&ab), geo.lanes(&last));
        let squares = &helpers[0].program().unwrap().squares;
        for s in 0..k {
            assert_eq!(ab[s], mul(a[s], b[s]));
            assert_eq!(last[s], add(ab[s], mul(3, b[s])));
            assert_eq!(squares[s], mul(a[s], a[s]));
        }
    }
}

/// The round of the program's first shows: nonces, dealings, then shows.
const SHOWS: usize = 2;

#[test]
fn a_false_show_from_one_helper_is_caught() {
    let (m, h, k) = (9, 2, 3);
    for at in [0usize, 1, 7, 40] {
        let mut lie: Box<Tamper> =
            Box::new(move |i, r, b| if i == 4 && r == SHOWS { bump(b, at) } else { b });
        let (_, results) = batch(m, h, k, &mut *lie, &mut *honest());
        assert!(results.contains(&Err(Abort::Check)), "show {at}: {results:?}");
    }
    // The twin: the same helper sends its true reply.
    assert!(batch(m, h, k, &mut *honest(), &mut *honest()).1.iter().all(|r| r.is_ok()));
}

#[test]
fn a_false_lane_from_the_coordinator_is_caught() {
    let (m, h, k) = (9, 2, 3);
    // Every helper gets the same false lane: the check refuses it.
    let mut same: Box<Tamper> = Box::new(|_, r, b| if r == SHOWS + 1 { bump_lane(b, 2) } else { b });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *same);
    assert!(results.iter().all(|r| *r == Err(Abort::Check)), "{results:?}");
    // One helper gets another lane than the rest: the echo refuses it.
    let mut one: Box<Tamper> = Box::new(|i, r, b| if r == SHOWS + 1 && i == 3 { bump_lane(b, 2) } else { b });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *one);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
}

/// Adds 1 to one value in a broadcast of lanes.
fn bump_lane(bytes: Vec<u8>, at: usize) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let mut v = r.list(1 << 26).unwrap();
    v[at] = add(v[at], 1);
    let mut w = Writer::new();
    w.values(&v);
    w.finish()
}

#[test]
fn a_dealing_off_degree_is_caught() {
    let (m, h, k) = (9, 2, 3);
    // Dealer 5 adds 1 to the first value that it sends to helper 2 (which takes its points of dealer 5's random
    // sharings from messages, not streams), so that a random sharing leaves degree d.
    let mut off: Box<Tamper> = Box::new(|i, r, b| if i == 5 && r == 1 { bump_route(b, 2) } else { b });
    let (_, results) = batch(m, h, k, &mut *off, &mut *honest());
    assert!(results.iter().all(|r| *r == Err(Abort::Fit)), "{results:?}");
    // The twin takes the same reply through the same decoding and encoding with no change, and the batch passes.
    let mut none: Box<Tamper> = Box::new(|i, r, b| if i == 5 && r == 1 { keep_route(b) } else { b });
    assert!(batch(m, h, k, &mut *none, &mut *honest()).1.iter().all(|r| r.is_ok()));
}

/// Decodes and encodes a routed reply unchanged, the twin of bump_route.
fn keep_route(bytes: Vec<u8>) -> Vec<u8> {
    let mut r = Reader::new(&bytes[1..]);
    let m = r.number(64).unwrap();
    let mut w = Writer::new();
    w.bytes(&[bytes[0]]);
    w.number(m);
    for _ in 0..m {
        let v = r.list(1 << 26).unwrap();
        w.values(&v);
        w.bytes(&r.short().unwrap());
    }
    w.finish()
}

/// Adds 1 to the first value routed to helper j.
fn bump_route(bytes: Vec<u8>, j: usize) -> Vec<u8> {
    bump_route_at(bytes, j, 0)
}

/// Adds 1 to value at of those routed to helper j.
fn bump_route_at(bytes: Vec<u8>, j: usize, at: usize) -> Vec<u8> {
    let mut r = Reader::new(&bytes[1..]);
    let m = r.number(64).unwrap();
    let mut parts = Vec::new();
    for _ in 0..m {
        let v = r.list(1 << 26).unwrap();
        parts.push((v, r.short().unwrap()));
    }
    parts[j].0[at] = (parts[j].0[at] + 1) % Q;
    let mut w = Writer::new();
    w.bytes(&[bytes[0]]);
    w.number(m);
    for (v, mac) in &parts {
        w.values(v);
        w.bytes(mac);
    }
    w.finish()
}

#[test]
fn malformed_messages_are_refused_without_panic() {
    let (m, h, k) = (5, 2, 1);
    for round in 0..12 {
        for cut in [0usize, 1, 5] {
            let mut short: Box<Tamper> =
                Box::new(
                    move |_, r, b: Vec<u8>| {
                        if r == round { b[..b.len().saturating_sub(cut + 1)].to_vec() } else { b }
                    },
                );
            let (_, results) = batch(m, h, k, &mut *honest(), &mut *short);
            assert!(results.iter().any(|r| r.is_err()), "round {round} cut {cut}");
        }
    }
}

/// Rounds of a batch of the toy program at (9, 2, 3), counted by the messages to a helper: 0 the task, 1 the
/// nonces, 2 the dealings, 3 and 4 the lanes of the program's two rounds, 5 the echo with the check's dealings, 6
/// the echo that all have taken them, 7 the first coin, 8 the lanes of the first fold's shows. A helper's reply in
/// round r answers message r, so its points of the first coin leave in reply 6. A coin opens 6 sharings at k = 3.
const COIN_REPLY: usize = 6;
const FOLD_LANES: usize = 8;

#[test]
fn a_task_or_nonce_that_the_coordinator_changes_is_refused() {
    let (m, h, k) = (9, 2, 3);
    let mut task: Box<Tamper> = Box::new(|i, r, mut b| {
        if r == 0 && i == 1 {
            b[0] ^= 1;
        }
        b
    });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *task);
    assert_eq!(results[1], Err(Abort::Rule));
    let mut nonce: Box<Tamper> = Box::new(|i, r, mut b| {
        if r == 1 && i == 1 {
            // Helper 1's own nonce, the second of 64 bytes.
            b[64] ^= 1;
        }
        b
    });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *nonce);
    assert_eq!(results[1], Err(Abort::Rule));
    // The twin: a change of another helper's nonce reaches helper 1 alone, which then derives another batch name
    // and fails the first echo, not the rule on its own nonce.
    let mut other: Box<Tamper> = Box::new(|i, r, mut b| {
        if r == 1 && i == 1 {
            b[0] ^= 1;
        }
        b
    });
    let seen = watched(&mut *other);
    assert_eq!((seen.results, seen.last), (vec![Err(Abort::Echo); m], vec![FIRST_ECHO - 1; m]));
}

#[test]
fn a_false_coin_point_does_not_fit() {
    let (m, h, k) = (9, 2, 3);
    // Helper 6's coin point is changed on its way, as a corrupt helper's would be: the others find that the
    // points do not fit, and helper 6 itself that its own point is not as it sent it.
    let mut lie: Box<Tamper> = Box::new(|i, r, b| if i == 6 && r == COIN_REPLY { bump(b, 0) } else { b });
    let (_, results) = batch(m, h, k, &mut *lie, &mut *honest());
    for (i, r) in results.iter().enumerate() {
        assert_eq!(*r, Err(if i == 6 { Abort::Echo } else { Abort::Fit }), "{results:?}");
    }
}

/// The first echo comes with the check's dealings, and the echo that all have taken them comes next.
const FIRST_ECHO: usize = 5;
const DEALT_ECHO: usize = 6;

/// What a batch at (9, 2, 3) showed: each helper's result, the last message that it answered, and its openings.
struct Watched {
    results: Vec<Result<(), Abort>>,
    last: Vec<usize>,
    openings: Vec<usize>,
}

/// Runs a batch at (9, 2, 3) in which message may change what the coordinator sends, and watches the replies.
fn watched(message: &mut Tamper) -> Watched {
    let m = 9;
    let seen = std::rc::Rc::new(std::cell::RefCell::new((vec![0usize; m], vec![0usize; m])));
    let s = seen.clone();
    let mut watch: Box<Tamper> = Box::new(move |i, r, b| {
        let mut s = s.borrow_mut();
        s.0[i] = r;
        s.1[i] += (b.first() == Some(&4)) as usize;
        b
    });
    let (_, results) = batch(m, 2, 3, &mut *watch, message);
    let (last, openings) = seen.borrow().clone();
    Watched { results, last, openings }
}

/// Reads a broadcast of lanes and writes it back unchanged, the twin of bump_lane.
fn same_lanes(bytes: Vec<u8>) -> Vec<u8> {
    let mut w = Writer::new();
    w.values(&Reader::new(&bytes).list(1 << 26).unwrap());
    w.finish()
}

// A split view of the program is refused at the first echo itself. The next echo covers the same digest and also
// comes before the coin, so the test names the round: no helper answers the first echo, and none opens a point.
#[test]
fn a_split_view_of_the_program_fails_the_first_echo() {
    for round in [SHOWS + 1, SHOWS + 2] {
        let mut split: Box<Tamper> =
            Box::new(move |i, r, b| if i == 3 && r == round { bump_lane(b, 0) } else { b });
        let seen = watched(&mut *split);
        assert!(seen.results.iter().all(|r| *r == Err(Abort::Echo)), "{round}: {:?}", seen.results);
        assert_eq!(seen.last, vec![FIRST_ECHO - 1; 9], "{round}: no helper answers the first echo");
        assert_eq!(seen.openings, vec![0; 9], "{round}: no point of a coin leaves");
        // The twin takes the same message through the same reading and writing, passes, and opens points.
        let mut same: Box<Tamper> =
            Box::new(move |i, r, b| if i == 3 && r == round { same_lanes(b) } else { b });
        let seen = watched(&mut *same);
        assert!(seen.results.iter().all(|r| r.is_ok()), "{round}: {:?}", seen.results);
        assert!(seen.openings.iter().all(|&n| n > 0), "the watch sees openings");
    }
}

// Each of the two echoes before the first coin is tested on its own: one false MAC, in a batch that is true
// otherwise, stops the helper that gets it before it opens a point.
#[test]
fn a_false_mac_in_an_echo_before_the_first_coin_is_refused() {
    for round in [FIRST_ECHO, DEALT_ECHO] {
        for flip in [1u8, 0] {
            // The last byte of a delivery is a byte of helper 8's MAC.
            let mut changed: Box<Tamper> = Box::new(move |i, r, mut b| {
                if i == 0 && r == round {
                    let end = b.len() - 1;
                    b[end] ^= flip;
                }
                b
            });
            let seen = watched(&mut *changed);
            if flip == 1 {
                assert_eq!(seen.results[0], Err(Abort::Echo), "{round}: {:?}", seen.results);
                assert_eq!((seen.last[0], seen.openings[0]), (round - 1, 0), "{round}");
                assert!(seen.results[1..].iter().all(|r| r.is_ok()), "{round}: {:?}", seen.results);
            } else {
                assert!(seen.results.iter().all(|r| r.is_ok()), "the twin at {round}: {:?}", seen.results);
            }
        }
    }
}

/// The MACs of a delivery to one of m helpers, written as a delivery with no values.
fn macs_alone(bytes: &[u8], m: usize) -> Vec<u8> {
    let mut r = Reader::new(bytes);
    let mut w = Writer::new();
    for _ in 0..m {
        r.list(1 << 26).unwrap();
        w.values(&[]);
        w.bytes(&r.short().unwrap());
    }
    w.finish()
}

// The two echoes cover one digest, so a coordinator that wants a coin early could send the first echo's MACs again
// in place of the second's. The stage under the MAC refuses them.
#[test]
fn the_first_echo_does_not_stand_for_the_next() {
    for from in [FIRST_ECHO, DEALT_ECHO] {
        let mut kept = Vec::new();
        let mut again: Box<Tamper> = Box::new(move |i, r, b| {
            if i == 0 && r == from {
                kept = macs_alone(&b, 9);
            }
            if i == 0 && r == DEALT_ECHO { kept.clone() } else { b }
        });
        let seen = watched(&mut *again);
        if from == FIRST_ECHO {
            assert_eq!(seen.results[0], Err(Abort::Echo), "{:?}", seen.results);
            assert_eq!((seen.last[0], seen.openings[0]), (FIRST_ECHO, 0));
        } else {
            // The twin writes the second echo's own MACs the same way, and passes.
            assert!(seen.results.iter().all(|r| r.is_ok()), "{:?}", seen.results);
        }
    }
}

// A split view of a fold's shows is refused at the echo before that fold's coin. A later echo would refuse it too, so
// the test names the round: no helper answers that echo, and no point of the fold's coin leaves.
#[test]
fn a_split_view_in_a_fold_fails_the_echo_before_its_coin() {
    // A fold takes three rounds (lanes, echo, coin), and f + 1 coins open before fold f.
    for f in 0..2 {
        let round = FOLD_LANES + 3 * f;
        let mut split: Box<Tamper> =
            Box::new(move |i, r, b| if i == 3 && r == round { bump_lane(b, 0) } else { b });
        let seen = watched(&mut *split);
        assert_eq!(seen.results, vec![Err(Abort::Echo); 9], "fold {f}");
        assert_eq!((seen.last, seen.openings), (vec![round; 9], vec![f + 1; 9]), "fold {f}");
        // The twin writes the same lanes anew, passes, and opens three coins and the last points.
        let mut same: Box<Tamper> =
            Box::new(move |i, r, b| if i == 3 && r == round { same_lanes(b) } else { b });
        let seen = watched(&mut *same);
        assert_eq!((seen.results, seen.openings), (vec![Ok(()); 9], vec![4; 9]), "fold {f}");
    }
}

#[test]
fn a_false_point_in_the_last_opening_does_not_fit() {
    let (m, h, k) = (9, 2, 3);
    // The last opening is the reply whose list holds 64 values.
    let mut lie: Box<Tamper> =
        Box::new(|i, _, b| if i == 2 && is_last_opening(&b) { bump(b, 40) } else { b });
    let (_, results) = batch(m, h, k, &mut *lie, &mut *honest());
    for (i, r) in results.iter().enumerate() {
        assert_eq!(*r, Err(if i == 2 { Abort::Echo } else { Abort::Fit }), "{results:?}");
    }
}

/// Whether a reply is an opening of 64 values.
fn is_last_opening(b: &[u8]) -> bool {
    b.len() > 5 && b[0] == 4 && Reader::new(&b[1..]).number(1 << 20) == Ok(64)
}

/// The toy program, which also takes 200 fresh values that it never shows.
struct Untouched {
    toy: Toy,
    extra: Vec<u32>,
}

impl Program for Untouched {
    fn fresh(&self) -> usize {
        2 + 200
    }
    fn shows(&self) -> [usize; 2] {
        self.toy.shows()
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let shows = self.toy.ask(fresh);
        if self.toy.round == 1 {
            for _ in 0..200 {
                self.extra.push(fresh.take());
            }
        }
        shows
    }
    fn take(&mut self, outs: &[Out]) {
        self.toy.take(outs)
    }
}

#[test]
fn a_fresh_value_that_no_show_reads_is_still_tested_for_degree() {
    let (m, h, k) = (9, 2, 3);
    let geo = Geometry::new(m, h, k).unwrap();
    // With 7 outputs a dealing, dealing 5 gives fresh values 35 to 41, which no show reads. Dealer 5 sends helper 2
    // one value for each random dealing, so value 5 of that list is its point of dealing 5.
    for (lie, want) in [(true, Err(Abort::Fit)), (false, Ok(()))] {
        let key = |a: usize, b: usize| [(a.min(b) * 31 + a.max(b)) as u8; 32];
        let task = [4u8; 32];
        let mut helpers: Vec<Helper<Untouched>> = (0..m)
            .map(|i| {
                let keys = (0..m).map(|j| key(i, j)).collect();
                Helper::new(
                    &geo,
                    i,
                    keys,
                    [1; 64],
                    task,
                    &[i as u8; 32],
                    Untouched { toy: Toy::new(), extra: Vec::new() },
                )
            })
            .collect();
        let mut to: Vec<Vec<u8>> = vec![task.to_vec(); m];
        let mut result = Ok(());
        for round in 0..200 {
            let mut replies = Vec::new();
            for i in 0..m {
                match helpers[i].round(&geo, &to[i]) {
                    Ok(r) => {
                        replies.push(if lie && i == 5 && round == 1 { bump_route_at(r, 2, 5) } else { r })
                    }
                    Err(e) => result = Err(e),
                }
            }
            if result.is_err() || helpers.iter().all(|x| x.step() == Step::Passed) {
                break;
            }
            match relay(&geo, &replies).unwrap() {
                Relay::All(b) => to = vec![b; m],
                Relay::Each(v) => to = v,
            }
        }
        assert_eq!(result, want);
    }
}

#[test]
fn programs_side_by_side_pass_as_one_batch() {
    use gyre_helped::shows::Many;
    let (m, h, k) = (9, 2, 3);
    let geo = Geometry::new(m, h, k).unwrap();
    let key = |a: usize, b: usize| [(a.min(b) * 17 + a.max(b)) as u8; 32];
    let task = [6u8; 32];
    let mut helpers: Vec<Helper<Many<Toy>>> = (0..m)
        .map(|i| {
            let keys = (0..m).map(|j| key(i, j)).collect();
            Helper::new(
                &geo,
                i,
                keys,
                [1; 64],
                task,
                &[i as u8; 32],
                Many::of(vec![Toy::new(), Toy::new(), Toy::new()]),
            )
        })
        .collect();
    let mut to: Vec<Vec<u8>> = vec![task.to_vec(); m];
    for _ in 0..200 {
        let replies: Vec<Vec<u8>> = (0..m).map(|i| helpers[i].round(&geo, &to[i]).unwrap()).collect();
        if helpers.iter().all(|x| x.step() == Step::Passed) {
            break;
        }
        match relay(&geo, &replies).unwrap() {
            Relay::All(b) => to = vec![b; m],
            Relay::Each(v) => to = v,
        }
    }
    for p in 0..3 {
        let of = |f: &dyn Fn(&Toy) -> u32| {
            helpers.iter().map(|x| f(&x.program().unwrap().parts[p])).collect::<Vec<u32>>()
        };
        let (a, b, ab) = (geo.lanes(&of(&|t| t.a)), geo.lanes(&of(&|t| t.b)), of(&|t| t.ab));
        assert!(geo.fits(&ab, geo.d));
        let ab = geo.lanes(&ab);
        for s in 0..k {
            assert_eq!(ab[s], mul(a[s], b[s]));
        }
    }
}

/// Replaces every list of a broadcast of openings by zeros of its length.
fn zero_lists(bytes: Vec<u8>) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let m = r.number(1 << 10).unwrap();
    let mut w = Writer::new();
    w.number(m);
    for _ in 0..m {
        let v = r.list(1 << 20).unwrap();
        w.values(&vec![0; v.len()]);
    }
    w.finish()
}

/// Whether a broadcast of openings holds lists of n values.
fn opening_of(bytes: &[u8], n: usize) -> bool {
    let mut r = Reader::new(bytes);
    r.number(1 << 10).is_ok() && r.number(1 << 20) == Ok(n)
}

#[test]
fn a_coordinator_that_replaces_an_opening_is_refused() {
    let (m, h, k) = (9, 2, 3);
    // The last opening (64 values a helper) replaced by zeros, which fit any degree and hold f g = h: every helper
    // must refuse, since its own points are not there. Without the test of its own points, all would pass on the
    // false lane that the first message plants.
    let mut zeros: Box<Tamper> = Box::new(|_, r, b| {
        if r == SHOWS + 1 {
            bump_lane(b, 2)
        } else if opening_of(&b, 64) {
            zero_lists(b)
        } else {
            b
        }
    });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *zeros);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
    // The twin takes the same broadcasts through the same reading and writing with no change, and passes.
    let mut same: Box<Tamper> =
        Box::new(|_, _, b| if opening_of(&b, 64) || opening_of(&b, 6) { same_lists(b) } else { b });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *same);
    assert!(results.iter().all(|r| r.is_ok()), "{results:?}");
    // A coin's opening replaced alike is refused at once.
    let mut coin: Box<Tamper> = Box::new(|_, _, b| if opening_of(&b, 6) { zero_lists(b) } else { b });
    let (_, results) = batch(m, h, k, &mut *honest(), &mut *coin);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
}

/// Reads a broadcast of openings and writes it back unchanged, the twin of zero_lists.
fn same_lists(bytes: Vec<u8>) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let m = r.number(1 << 10).unwrap();
    let mut w = Writer::new();
    w.number(m);
    for _ in 0..m {
        w.values(&r.list(1 << 20).unwrap());
    }
    w.finish()
}

/// Gives helper i its own copy of a broadcast of openings: columns from..to of every list move by
/// (1 + i)(x_a - x_i), a polynomial of degree 1 that is zero at helper i. So the copy still holds helper i's own
/// points, still fits, and differs from every other helper's copy.
fn split_lists(bytes: Vec<u8>, i: usize, from: usize, to: usize) -> Vec<u8> {
    let mut r = Reader::new(&bytes);
    let m = r.number(1 << 10).unwrap();
    let mut w = Writer::new();
    w.number(m);
    for a in 0..m {
        let mut v = r.list(1 << 20).unwrap();
        let shift = mul(1 + i as u32, (a as u32 + Q - i as u32) % Q);
        for c in from..to.min(v.len()) {
            v[c] = add(v[c], shift);
        }
        w.values(&v);
    }
    w.finish()
}

#[test]
fn a_coordinator_that_gives_each_helper_its_own_opening_fails_the_echo() {
    let (m, h, k) = (9, 2, 3);
    // The last opening: each helper gets a list that holds its true points and fits, with the columns of the test
    // of degree moved apart, so that every local test passes; the last echo must catch it before any helper passes.
    let mut last: Box<Tamper> =
        Box::new(|i, _, b| if opening_of(&b, 64) { split_lists(b, i, 48, 64) } else { b });
    let (helpers, results) = batch(m, h, k, &mut *honest(), &mut *last);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
    assert!(helpers.iter().all(|x| x.step() != Step::Passed));
    // The first coin's sharings alike: the helpers draw different coins, and the echo before the next coin fails.
    let mut coin: Box<Tamper> =
        Box::new(|i, _, b| if opening_of(&b, 6) { split_lists(b, i, 0, 1) } else { b });
    let (helpers, results) = batch(m, h, k, &mut *honest(), &mut *coin);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
    assert!(helpers.iter().all(|x| x.step() != Step::Passed));
    // The twin: the same copies with no move (i plays no part) pass.
    let mut same: Box<Tamper> = Box::new(|_, _, b| if opening_of(&b, 64) { same_lists(b) } else { b });
    assert!(batch(m, h, k, &mut *honest(), &mut *same).1.iter().all(|r| r.is_ok()));
}

/// A program that declares more shows than a batch may hold; it never gets to ask for them.
struct Huge(usize);

impl Program for Huge {
    fn fresh(&self) -> usize {
        2
    }
    fn shows(&self) -> [usize; 2] {
        [self.0, self.0]
    }
    fn ask(&mut self, _: &mut Fresh) -> Vec<Show> {
        Vec::new()
    }
    fn take(&mut self, _: &[Out]) {}
}

#[test]
fn a_batch_past_the_cap_on_relations_is_refused() {
    use gyre_helped::engine::{MOST_RELATIONS, within_cap};
    // Fresh values, kept masks and covers: 2 + n + 2 n against the cap, at the boundary and one past it.
    let at = (MOST_RELATIONS - 2) / 3;
    assert!(within_cap(2, [at, at]) && !within_cap(2, [at + 1, at + 1]));
    // A helper with a program past the cap refuses at its dealing, before it deals anything.
    let geo = Geometry::new(5, 2, 1).unwrap();
    let task = [2u8; 32];
    let mut h = Helper::new(&geo, 0, vec![[1; 32]; 5], [1; 64], task, &[3; 32], Huge(at + 1));
    let reply = h.round(&geo, &task).unwrap();
    let mut nonces = reply[1..].to_vec();
    for j in 1..5 {
        nonces.extend_from_slice(&[j as u8; 64]);
    }
    assert_eq!(h.round(&geo, &nonces), Err(Abort::Rule));
}

#[test]
fn a_split_last_coin_is_caught_before_any_helper_opens_its_last_points() {
    let (m, h, k) = (9, 2, 3);
    let coins = gyre_helped::engine::coin_sharings(k);
    // Count the coins that each helper is sent; the last is the coin of the fold that ends the check.
    let seen = std::rc::Rc::new(std::cell::RefCell::new(vec![0usize; m]));
    // The toy's check folds twice: the first coin and one coin for each fold.
    let last_coin = 3;
    let s = seen.clone();
    let mut split: Box<Tamper> = Box::new(move |i, _, b| {
        if opening_of(&b, coins) {
            s.borrow_mut()[i] += 1;
            if s.borrow()[i] == last_coin {
                return split_lists(b, i, 0, 1);
            }
        }
        b
    });
    let opened = std::rc::Rc::new(std::cell::RefCell::new(0usize));
    let o = opened.clone();
    let mut watch: Box<Tamper> = Box::new(move |_, _, b| {
        if b.len() > 5 && b[0] == 4 && Reader::new(&b[1..]).number(1 << 20) == Ok(64) {
            *o.borrow_mut() += 1;
        }
        b
    });
    let (_, results) = batch(m, h, k, &mut *watch, &mut *split);
    assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
    assert_eq!(*opened.borrow(), 0, "no helper sent its last opening");
    assert!(seen.borrow().iter().all(|&c| c == last_coin));
    // The twin: the same counting with no split passes, and every helper opens its last points.
    let seen = std::rc::Rc::new(std::cell::RefCell::new(vec![0usize; m]));
    let s = seen.clone();
    let mut count: Box<Tamper> = Box::new(move |i, _, b| {
        if opening_of(&b, coins) {
            s.borrow_mut()[i] += 1;
        }
        b
    });
    let opened = std::rc::Rc::new(std::cell::RefCell::new(0usize));
    let o = opened.clone();
    let mut watch: Box<Tamper> = Box::new(move |_, _, b| {
        if b.len() > 5 && b[0] == 4 && Reader::new(&b[1..]).number(1 << 20) == Ok(64) {
            *o.borrow_mut() += 1;
        }
        b
    });
    let (_, results) = batch(m, h, k, &mut *watch, &mut *count);
    assert!(results.iter().all(|r| r.is_ok()), "{results:?}");
    assert!(seen.borrow().iter().all(|&c| c == last_coin));
    assert_eq!(*opened.borrow(), m, "every helper sent its last opening, which the detector saw");
}

/// The toy program, which takes one fresh value more than it declares.
struct Greedy(Toy);

impl Program for Greedy {
    fn fresh(&self) -> usize {
        1
    }
    fn shows(&self) -> [usize; 2] {
        self.0.shows()
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.0.ask(fresh)
    }
    fn take(&mut self, outs: &[Out]) {
        self.0.take(outs)
    }
}

#[test]
fn bad_arguments_and_an_overdrawn_program_are_refused() {
    // Geometry needs two helpers.
    assert!(Geometry::new(1, 0, 1).is_none() && Geometry::new(3, 0, 1).is_some());
    let geo = Geometry::new(5, 2, 1).unwrap();
    let task = [2u8; 32];
    // A helper number past the geometry, or too few keys: the helper fails at its first round, with no panic.
    for (id, keys) in [(5, 5), (0, 4)] {
        let mut h = Helper::new(&geo, id, vec![[1; 32]; keys], [1; 64], task, &[3; 32], Toy::new());
        assert!(h.round(&geo, &task).is_err(), "{id} {keys}");
    }
    let mut twin = Helper::new(&geo, 4, vec![[1; 32]; 5], [1; 64], task, &[3; 32], Toy::new());
    assert!(twin.round(&geo, &task).is_ok());
    // A length near the top of usize is refused, not wrapped.
    let mut r = Reader::new(&[0u8; 8]);
    r.bytes(4).unwrap();
    assert_eq!(r.bytes(usize::MAX - 1), Err(Abort::Malformed));
    // A program that takes one fresh value more than it declares shows nothing: its first shows are refused.
    let (m, h, k) = (5, 2, 1);
    let geo = Geometry::new(m, h, k).unwrap();
    let mut helpers: Vec<Helper<Greedy>> = (0..m)
        .map(|i| {
            Helper::new(&geo, i, vec![[i as u8; 32]; m], [1; 64], task, &[i as u8; 32], Greedy(Toy::new()))
        })
        .collect();
    let mut to = vec![task.to_vec(); m];
    let mut refused = None;
    for _ in 0..=SHOWS {
        let mut replies = Vec::new();
        for i in 0..m {
            match helpers[i].round(&geo, &to[i]) {
                Ok(b) => replies.push(b),
                Err(e) => refused = Some(e),
            }
        }
        if refused.is_some() {
            break;
        }
        match relay(&geo, &replies).unwrap() {
            Relay::All(b) => to = vec![b; m],
            Relay::Each(v) => to = v,
        }
    }
    assert_eq!(refused, Some(Abort::Rule));
}

#[test]
fn no_coin_opens_before_every_helper_has_taken_the_checks_dealings() {
    let (m, h, k) = (9, 2, 3);
    for flip in [true, false] {
        // The echo on the check's dealings reaches each helper (message COIN_REPLY) with one bit of a MAC changed on
        // the way: each helper must refuse it and send no point of the first coin.
        let coins = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let seen = coins.clone();
        let mut replies: Box<Tamper> = Box::new(move |_, r, b| {
            if r == COIN_REPLY && !b.is_empty() {
                seen.set(seen.get() + 1);
            }
            b
        });
        let mut messages: Box<Tamper> = Box::new(move |_, r, mut b| {
            if flip && r == COIN_REPLY {
                // The delivery holds one entry of equal length for each helper in order, an empty list and a MAC: a bit
                // of the MACs of the last two is changed, so that each helper finds at least one MAC of another helper
                // wrong (its own entry is not tested).
                let (last, entry) = (b.len() - 1, b.len() / m);
                b[last] ^= 1;
                b[last - entry] ^= 1;
            }
            b
        });
        let (_, results) = batch(m, h, k, &mut *replies, &mut *messages);
        if flip {
            assert_eq!(coins.get(), 0, "a coin point left before the echo held");
            assert!(results.iter().all(|r| *r == Err(Abort::Echo)), "{results:?}");
        } else {
            // The twin: every helper sends its coin points and passes.
            assert_eq!(coins.get(), m);
            assert!(results.iter().all(|r| r.is_ok()), "{results:?}");
        }
    }
}

// A helper runs each round on the shape that it was given at the start, which shape reports. Another geometry is
// refused at the first round and at a later one, with no panic. The twin has the same shape, built anew.
#[test]
fn a_round_on_another_geometry_is_refused() {
    let (geo, task) = (Geometry::new(9, 3, 2).unwrap(), [2u8; 32]);
    for (shape, want) in [
        ([9, 1, 2], Some(Abort::Rule)),
        ([9, 3, 1], Some(Abort::Rule)),
        ([11, 3, 2], Some(Abort::Rule)),
        ([9, 3, 2], None),
    ] {
        let other = Geometry::new(shape[0], shape[1], shape[2]).unwrap();
        let helper = || Helper::new(&geo, 0, vec![[1; 32]; 9], [1; 64], task, &[3; 32], Toy::new());
        assert_eq!(helper().round(&other, &task).err(), want, "{shape:?} at the task");
        let mut late = helper();
        let mut nonces = late.round(&geo, &task).unwrap()[1..].to_vec();
        nonces.resize(64 * 9, 7);
        assert_eq!(late.round(&other, &nonces).err(), want, "{shape:?} at the dealing");
        assert_eq!((late.step() == Step::Failed, late.shape()), (want.is_some(), [9, 3, 2]));
    }
}

// Another geometry is refused at each round of a batch. The twin has the same shape, built anew, and passes.
#[test]
fn another_geometry_is_refused_at_each_round() {
    let rounds = std::rc::Rc::new(std::cell::Cell::new(0usize));
    let seen = rounds.clone();
    let mut count: Box<Tamper> = Box::new(move |_, r, b| {
        seen.set(r + 1);
        b
    });
    batch(7, 2, 2, &mut *honest(), &mut *count);
    assert!(rounds.get() > 12);
    let (other, same) = (Geometry::new(7, 1, 2).unwrap(), Geometry::new(7, 2, 2).unwrap());
    for at in 0..rounds.get() {
        let (_, results) = batch_beside((7, 2, 2), &mut *honest(), &mut *honest(), Some((at, &other)));
        assert_eq!(results[0], Err(Abort::Rule), "round {at}");
        let (helpers, _) = batch_beside((7, 2, 2), &mut *honest(), &mut *honest(), Some((at, &same)));
        assert!(helpers.iter().all(|x| x.step() == Step::Passed), "the twin at round {at}");
    }
}

// A geometry has at most h + 1 lanes and 128 helpers. Each refusal stands beside the largest case that passes.
#[test]
fn a_geometry_keeps_its_bounds() {
    assert!(Geometry::new(11, 2, 4).is_none() && Geometry::new(11, 2, 3).is_some());
    assert!(Geometry::new(129, 1, 1).is_none() && Geometry::new(128, 1, 1).is_some());
}

// The comparison of MACs sees each byte, and equal errors in two bytes do not cancel.
#[test]
fn same_sees_each_byte_and_errors_do_not_cancel() {
    let a = [5u8; 32];
    assert!(same(&a, &a) && !same(&a, &a[..31]));
    for i in 0..32 {
        let mut b = a;
        b[i] ^= 0x80;
        assert!(!same(&a, &b), "byte {i}");
        b[(i + 1) % 32] ^= 0x80;
        assert!(!same(&a, &b), "bytes {i} and the next");
    }
}

// A message after the last echo is refused and leaves the program. In the twin it comes in place of the last echo,
// and stops the batch.
#[test]
fn a_stray_message_after_the_pass_leaves_the_program() {
    let geo = Geometry::new(5, 2, 1).unwrap();
    let (mut helpers, _) = batch(5, 2, 1, &mut *honest(), &mut *honest());
    assert_eq!((helpers[0].round(&geo, &[]), helpers[0].step()), (Err(Abort::Step), Step::Passed));
    assert!(helpers[0].program().is_some());
    let mut opened = false;
    let mut cut: Box<Tamper> = Box::new(move |i, _, b| {
        let last = i == 0 && opened;
        opened |= i == 0 && opening_of(&b, 64);
        if last { Vec::new() } else { b }
    });
    let (helpers, results) = batch(5, 2, 1, &mut *honest(), &mut *cut);
    assert_eq!((results[0], helpers[0].step()), (Err(Abort::Malformed), Step::Failed));
    assert!(helpers[0].program().is_none() && helpers[1].program().is_some());
}
