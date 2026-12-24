//! A batch and its hand-off run on one helper's own key. Three slips of a host each give s1 in one attempt when the
//! engine and the sender are put together by hand, which only the feature testing allows: one key for the outputs of
//! two helpers, the pair keys of another key, and a geometry with a lower bound. Preparer leaves room for none of
//! them, since a key refuses public data other than its own.
mod common;

use common::{Dealt, Shape, deal, prepare, request, round, shape_of, shown_of};
use gyre_helped::circuit::{Attempts, Ready};
use gyre_helped::engine::{Helper, Relay, Step, relay, within_cap};
use gyre_helped::extension::F16;
use gyre_helped::field::{add, inverse, mul, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Sender, collect, shown, width};
use gyre_helped::hash::{Digest, short};
use gyre_helped::key::{HelperKey, N1, Public, SET};
use gyre_helped::pack::{Geometry, point, weights};
use gyre_helped::prepare::{MOST_GROUPS, Preparer};
use gyre_helped::shows::{Many, Program, View};
use gyre_helped::sign::formatted;
use gyre_helped::wire::{Abort, Reader, Writer};
use mldsa::ring::{intt, ntt};

const TASK: [u8; 32] = [5; 32];
/// Setting B: 2 of 3 holders, and three helpers of which one may be corrupt.
const THREE: Shape = Shape { t: 2, n: 3, m: 3, h: 1, k: 1, same: false };

type Bare = Helper<Many<Attempts>>;

/// The hand-off of group 0 by the named senders to holders 0 and 1, and two rounds of signing. xi gets the messages of
/// all senders and names a guess of the nonce. The result counts the coefficients of s1 that round 2 then shows.
fn found(
    dealt: &Dealt,
    (rid, open): (&Digest, &[u8]),
    senders: &mut [Sender],
    named: &[u32],
    xi: impl Fn(&[Vec<u8>]) -> Vec<u32>,
) -> usize {
    let (public, mut signers, m) = (&dealt.public, dealt.signers(), formatted(b"", b"one").unwrap());
    let bytes = request(dealt, &mut signers, &[0], &[0, 1], named, "found", 0).encode();
    let all: Vec<Vec<u8>> = senders.iter_mut().map(|a| a.hand_off(public, &bytes).unwrap()).collect();
    let sent: Vec<Vec<u8>> = named.iter().map(|&a| all[a as usize].clone()).collect();
    let handed = collect(public, rid, open, &bytes, &sent).unwrap();
    (0..2).for_each(|q| assert_eq!(signers[q].take(public, &handed.takes[q]), Ok(1)));
    let (mut session, one) = Session::open(public, &handed, 0, 0, &m).unwrap();
    let first = round(&mut signers, &[0, 1], |x| x.round1_among(public, &[0, 1], &m, &one)).unwrap();
    let two = session.round_two(&first).unwrap();
    let second = round(&mut signers, &[0, 1], |x| x.round2(public, &two)).unwrap();
    let (psi, xi) = (session.sum_two(public, &second).unwrap().0, xi(&all));
    let mut c = mldsa::sample::challenge(SET, &session.c_tilde());
    ntt(&mut c);
    // psi - xi = 8 c s1.
    let mut count = 0;
    for i in 0..5 {
        let mut p: [u32; 256] = std::array::from_fn(|j| sub(psi[256 * i + j], xi[256 * i + j]));
        ntt(&mut p);
        (0..256).for_each(|j| p[j] = mul(p[j], inverse(mul(8, c[j]))));
        intt(&mut p);
        count += (0..256).filter(|&j| p[j] == dealt.s1[256 * i + j]).count();
    }
    count
}

/// The message of a relay for party j.
fn part(to: &Relay, j: usize) -> &[u8] {
    match to {
        Relay::All(message) => message,
        Relay::Each(messages) => &messages[j],
    }
}

/// An honest relay of a batch, from the task to the last echo or the first refusal.
fn batch(geo: &Geometry, mut round: impl FnMut(usize, &[u8]) -> Result<Vec<u8>, Abort>) -> Result<(), Abort> {
    let mut to = Relay::All(TASK.to_vec());
    loop {
        let replies = (0..geo.m).map(|j| round(j, part(&to, j))).collect::<Result<Vec<_>, _>>()?;
        if replies.iter().all(Vec::is_empty) {
            return Ok(());
        }
        to = relay(geo, &replies)?;
    }
}

/// An engine of one group put together by hand: the true kid and program, and any pair keys.
fn bare(dealt: &Dealt, geo: &Geometry, a: usize, keys: Vec<[u8; 32]>, seed: u8) -> Bare {
    let parts = vec![Attempts::for_key(View::of(geo.to_points[a].clone()), &dealt.public)];
    Helper::new(geo, a, keys, dealt.public.kid(), TASK, &[seed; 32], Many::of(parts))
}

fn outputs(helper: &mut Bare) -> Ready {
    helper.program_mut().unwrap().parts[0].ready()
}

fn keyed(public: &Public, key: HelperKey, seed: u8) -> Option<Preparer> {
    Preparer::for_key(public, key, TASK, &[seed; 32], 1)
}

// A host runs helpers 0 and 1 of one key and looks the key up by kid, so that both get the key of helper 1. By hand,
// both senders use the same masks, and the difference of their messages with one corrupt point gives the nonce.
#[test]
fn one_key_serves_the_outputs_of_one_helper() {
    let by_hand = |shape: Shape, slip: bool| {
        let dealt = deal(shape, "two senders");
        let (public, mut batch) = (&dealt.public, prepare(&dealt, "two senders", 1));
        let corrupt = batch.groups[3][0].xi.clone();
        let sender = |(a, groups): (usize, Vec<Ready>)| {
            let key = dealt.helper(if slip && a == 0 { 1 } else { a });
            Sender::from_parts(public, key, public.kid(), batch.rid, shape_of(public), groups).unwrap()
        };
        let groups = std::mem::take(&mut batch.groups);
        let mut senders: Vec<Sender> = groups.into_iter().enumerate().map(sender).collect();
        let named: &[u32] = if slip { &[1, 2, 3] } else { &[0, 1, 2, 3] };
        found(&dealt, (&batch.rid, &shown_of(&batch, &[0])), &mut senders, named, |all| {
            let [v0, v1] = [0, 1].map(|a| Reader::new(&all[a]).values(width(2)).unwrap());
            (0..N1).map(|c| add(corrupt[c], mul(4, sub(v0[c], v1[c])))).collect()
        })
    };
    for shape in [Shape::a(2, 4, 1), Shape { m: 4, ..THREE }] {
        assert_eq!((by_hand(shape, true), by_hand(shape, false)), (N1, 0), "{shape:?}");
        let (dealt, geo) = (deal(shape, "two senders"), Geometry::new(4, 1, 1).unwrap());
        let run = |slip: bool| {
            let key = |a: usize| dealt.helper(if slip && a == 0 { 1 } else { a });
            let mut helpers: Vec<_> =
                (0..4).map(|a| keyed(&dealt.public, key(a), a as u8).unwrap()).collect();
            let end = batch(&geo, |j, message| helpers[j].round(message));
            (end, helpers.into_iter().filter_map(|h| h.sender(&dealt.public)).count())
        };
        // The helper in place 0 runs as helper 1 from the start, and does not find its nonce there.
        assert_eq!(run(true), (Err(Abort::Rule), 0), "{shape:?}");
        assert_eq!(run(false), (Ok(()), 4), "{shape:?}");
    }
}

/// A batch of three engines on the pair keys of links, from the nonces on. With copy, the coordinator repeats the
/// broadcasts of another batch, fits the last opening through each point and forges the last echo.
fn world(
    geo: &Geometry,
    helpers: &mut [Bare],
    links: &Dealt,
    nonces: &[u8],
    copy: Option<&[Vec<u8>]>,
) -> Result<Vec<Vec<u8>>, Abort> {
    let (mut to, mut seen) = (Relay::All(nonces.to_vec()), Vec::new());
    loop {
        let step = helpers[0].step();
        if step == Step::Run {
            let message = copy.map_or(part(&to, 0), |c| &c[seen.len()]).to_vec();
            seen.push(message.clone());
            to = Relay::All(message);
        }
        if step == Step::Final && copy.is_some() {
            let mut r = Reader::new(part(&to, 0));
            r.number(3).unwrap();
            let lists: Vec<Vec<u32>> = (0..3).map(|_| r.values(64).unwrap()).collect();
            let lanes: Vec<u32> =
                (0..32).map(|c| geo.lanes(&[lists[0][c], lists[1][c], lists[2][c]])[0]).collect();
            let product = F16::at(&lanes, 0).times(F16::at(&lanes, 16));
            let fitted = |j: usize| {
                let w = weights(&[0, point(j)], &[point(0), point(1), point(2)]);
                let mut out = Writer::new();
                out.number(3);
                for a in 0..3 {
                    let mut list = lists[a].clone();
                    for c in 0..16 {
                        list[32 + c] = add(mul(w[a][0], product.0[c]), mul(w[a][1], lists[j][32 + c]));
                    }
                    out.values(&list);
                }
                out.finish()
            };
            to = Relay::Each((0..3).map(fitted).collect());
        }
        if step == Step::Last && copy.is_some() {
            let forged = |j: usize| {
                let (rid, dg, mut out) = (helpers[j].rid(), helpers[j].digest(), Writer::new());
                for i in 0..3 {
                    let [from, at, stage] = [i as u32, j as u32, u32::MAX].map(u32::to_le_bytes);
                    let key = links.helper_pair_keys(j)[i];
                    out.values(&[]);
                    out.bytes(&short(b"gyre-helped/echo", &[&key, &rid, &from, &at, &stage, &dg]));
                }
                out.finish()
            };
            to = Relay::Each((0..3).map(forged).collect());
        }
        let replies = (0..3).map(|j| helpers[j].round(geo, part(&to, j))).collect::<Result<Vec<_>, _>>()?;
        if step == Step::Last {
            return Ok(seen);
        }
        to = relay(geo, &replies)?;
    }
}

// Honest helpers 0 and 1 take kid, program and sender key from the true key, and their pair keys from two other keys
// whose other helpers are corrupt. The adversary plays these in two batches with one rid and one public part.
#[test]
fn a_batch_runs_on_the_pair_keys_of_its_own_key() {
    let (dealt, two, three) = (deal(THREE, "true"), deal(THREE, "unfit two"), deal(THREE, "unfit three"));
    let (public, geo) = (&dealt.public, Geometry::new(3, 1, 1).unwrap());
    let by_hand = |slip: bool| {
        let on = |links: &Dealt, a: usize, seed: u8| bare(&dealt, &geo, a, links.helper_pair_keys(a), seed);
        let mut first = [on(if slip { &two } else { &dealt }, 0, 1), on(&two, 1, 2), on(&two, 2, 3)];
        let mut second = [on(&three, 0, 4), on(&three, 1, 5), on(&three, 2, 6)];
        let start = |h: &mut Bare| -> Digest { h.round(&geo, &TASK).unwrap()[1..].try_into().unwrap() };
        let nonces: Vec<Digest> = first.iter_mut().chain(second.iter_mut()).map(start).collect();
        let list = [nonces[0], nonces[4], nonces[2]];
        first[1].pick_nonce(list[1]);
        second[0].pick_nonce(list[0]);
        second[2].pick_nonce(list[2]);
        let seen = world(&geo, &mut first, &two, &list.concat(), None)?;
        world(&geo, &mut second, &three, &list.concat(), Some(&seen))?;
        // Its own points give the adversary the honest points, and so the nonce that the hand-off interpolates.
        let (x1, y1) = (outputs(&mut first[1]), outputs(&mut first[2]));
        let (x2, y2) = (outputs(&mut second[0]), outputs(&mut second[2]));
        let to_a = &weights(&[point(1), point(2)], &[point(0)])[0];
        let to_b = &weights(&[point(0), point(2)], &[point(1)])[0];
        let to_lane = &weights(&[point(0), point(1), point(2)], &[0])[0];
        let value = |c: usize| {
            let a = add(mul(to_a[0], x1.xi[c]), mul(to_a[1], y1.xi[c]));
            let b = add(mul(to_b[0], x2.xi[c]), mul(to_b[1], y2.xi[c]));
            add(add(mul(to_lane[0], a), mul(to_lane[1], b)), mul(to_lane[2], y1.xi[c]))
        };
        let xi: Vec<u32> = (0..N1).map(value).collect();
        let (rid, open) = (first[0].rid(), shown(&y1));
        let sender = |(a, group): (usize, Ready)| {
            Sender::from_parts(public, dealt.helper(a), public.kid(), rid, [3, 1, 1], vec![group]).unwrap()
        };
        let groups = [outputs(&mut first[0]), outputs(&mut second[1]), y1];
        let mut senders: Vec<Sender> = groups.into_iter().enumerate().map(sender).collect();
        Ok(found(&dealt, (&rid, &open), &mut senders, &[0, 1, 2], |_| xi.clone()))
    };
    assert_eq!((by_hand(true), by_hand(false)), (Ok(N1), Err(Abort::Echo)));
    // The record of another key makes no helper under this key, and a helper of another key no sender under this one.
    assert!(keyed(public, two.helper(0), 1).is_none());
    let mut others: Vec<_> = (0..3).map(|a| keyed(&two.public, two.helper(a), a as u8).unwrap()).collect();
    batch(&geo, |j, message| others[j].round(message)).unwrap();
    assert!(others.pop().unwrap().sender(public).is_none());
    assert!(others.pop().unwrap().sender(&two.public).is_some());
    // A helper on its own key stops among the helpers of another key, and passes among its own.
    for (links, end) in [(&two, Err(Abort::Echo)), (&dealt, Ok(()))] {
        let mut me = keyed(public, dealt.helper(0), 1).unwrap();
        let mut rest = [1, 2].map(|a| bare(&dealt, &geo, a, links.helper_pair_keys(a), a as u8 + 1));
        let got = batch(&geo, |j, message| match j {
            0 => me.round(message),
            _ => rest[j - 1].round(&geo, message),
        });
        assert_eq!(
            (got, me.step() == Step::Passed, me.sender(public).is_some()),
            (end, end.is_ok(), end.is_ok())
        );
    }
}

// A batch runs at h = 0 under a key with h = 1, and the host names the key's shape for its sender. By hand, the point of
// one corrupt helper is the nonce.
#[test]
fn a_batch_runs_on_the_geometry_of_its_key() {
    let (dealt, low) = (deal(THREE, "geometry"), Geometry::new(3, 0, 1).unwrap());
    let public = &dealt.public;
    let mut helpers = [0, 1, 2].map(|a| bare(&dealt, &low, a, dealt.helper_pair_keys(a), a as u8));
    batch(&low, |j, message| helpers[j].round(&low, message)).unwrap();
    let groups = helpers.each_mut().map(outputs);
    let (rid, xi, open) = (helpers[0].rid(), groups[2].xi.clone(), shown(&groups[2]));
    let sender = |(a, group): (usize, Ready), rid: Digest| {
        Sender::from_parts(public, dealt.helper(a), public.kid(), rid, shape_of(public), vec![group]).unwrap()
    };
    let mut senders: Vec<Sender> = groups.into_iter().enumerate().map(|g| sender(g, rid)).collect();
    assert_eq!(found(&dealt, (&rid, &open), &mut senders, &[0, 1, 2], |_| xi.clone()), N1);
    // Helpers 0 and 1 on their own keys run on the geometry of the public data, whatever the relay and helper 2 use.
    let run = |under: &Public, geo: &Geometry| {
        let mut honest = [0, 1].map(|a| keyed(under, dealt.helper(a), a as u8).unwrap());
        let mut corrupt = bare(&dealt, geo, 2, dealt.helper_pair_keys(2), 2);
        batch(geo, |j, message| if j < 2 { honest[j].round(message) } else { corrupt.round(geo, message) })?;
        let group = outputs(&mut corrupt);
        let (rid, xi, open) = (corrupt.rid(), group.xi.clone(), shown(&group));
        let [first, second] = honest.map(|h| h.sender(under).unwrap().0);
        let mut senders = [first, second, sender((2, group), rid)];
        Ok(found(&dealt, (&rid, &open), &mut senders, &[0, 1, 2], |_| xi.clone()))
    };
    let geo = Geometry::new(3, 1, 1).unwrap();
    assert_eq!((run(public, &low), run(public, &geo)), (Err(Abort::Malformed), Ok(0)));
    // Public data with the lower bound under the true kid would start the same batch. A key refuses it.
    let false_shape = Public::new(public.rho(), public.t(), &public.kid(), [3, 2, 3, 0, 1, 1]).unwrap();
    assert!(keyed(&false_shape, dealt.helper(0), 0).is_none());
    // A key whose number lies past the helpers of the public data, as a record with a false shape can give it.
    let more = Public::new(public.rho(), public.t(), &public.kid(), [3, 2, 4, 1, 1, 1]).unwrap();
    let (k, holders) = (dealt.helper(0).k().to_vec(), dealt.helper(0).holders().to_vec());
    let past = HelperKey::from_parts(&more, 3, k, holders, vec![[1; 32]; 4]).unwrap();
    assert!(keyed(public, past, 0).is_none());
}

// The sender comes once the batch has passed, with the public part of each group in order, and signers take its
// hand-off under the batch's rid.
#[test]
fn a_passed_batch_gives_its_sender_and_public_part() {
    let (dealt, geo) = (deal(THREE, "passed"), Geometry::new(3, 1, 1).unwrap());
    let public = &dealt.public;
    let new = |a: usize| Preparer::for_key(public, dealt.helper(a), TASK, &[a as u8; 32], 2).unwrap();
    assert!(new(0).sender(public).is_none());
    let mut helpers = [0, 1, 2].map(new);
    batch(&geo, |j, message| helpers[j].round(message)).unwrap();
    // The twin: engines by hand on the same keys and seeds.
    let twin = |a: usize| {
        let parts = (0..2).map(|_| Attempts::for_key(View::of(geo.to_points[a].clone()), public)).collect();
        let keys = dealt.helper_pair_keys(a);
        Helper::new(&geo, a, keys, public.kid(), TASK, &[a as u8; 32], Many::of(parts))
    };
    let mut twins = [0, 1, 2].map(twin);
    batch(&geo, |j, message| twins[j].round(&geo, message)).unwrap();
    let parts = &mut twins[0].program_mut().unwrap().parts;
    let due = [shown(&parts[0].ready()), shown(&parts[1].ready())];
    let rid = helpers[0].rid();
    let (mut senders, open): (Vec<_>, Vec<_>) =
        helpers.map(|h| h.sender(public).unwrap()).into_iter().unzip();
    assert!(rid == twins[0].rid() && due[0] != due[1] && open.iter().all(|o| *o == due.concat()));
    assert_eq!(found(&dealt, (&rid, &due[0]), &mut senders, &[0, 1, 2], |_| vec![0; N1]), 0);
}

// A number of groups that no batch holds makes no preparer, and no memory is asked for it. The twin is the largest
// number that fits the cap of a batch, at one lane.
#[test]
fn more_groups_than_a_batch_holds_are_refused() {
    let dealt = deal(THREE, "groups");
    let new = |groups| Preparer::for_key(&dealt.public, dealt.helper(0), TASK, &[0; 32], groups).is_some();
    assert_eq!([MOST_GROUPS, MOST_GROUPS + 1, 1 << 40, usize::MAX].map(new), [true, false, false, false]);
    for (lanes, most) in [(1, MOST_GROUPS), (2, 61)] {
        let one = Attempts::for_key(View::of(vec![1; lanes]), &dealt.public);
        let fits = |groups: usize| within_cap(groups * one.fresh(), one.shows().map(|n| groups * n));
        assert!(fits(most) && !fits(most + 1), "{lanes} lanes");
    }
}
