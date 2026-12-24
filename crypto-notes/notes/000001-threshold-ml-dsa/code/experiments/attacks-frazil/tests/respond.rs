//! Frazil with the index first: a copy of one signer answers the list of a true run on a false coin, and is shown the
//! accept key that this run has opened. Its rest lies under the keys that cover a whole body in the form with no lever.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod replay;

use attacks_frazil::{each, forges, inverse, outcome, solve};
use common::World;
use common::play::Play;
use frazil::coordinator::{entry, xor};
use frazil::items::Order;
use frazil::levers::INDEX;
use frazil::profile::Form;
use frazil::view::{self, RESPOND};
use frazil::{Abort, Party};
use harness::seed::fixed;
use mldsa::{Poly, Q, Set::MlDsa65, ring};
use replay::{Cell, generated, name, record, row};
use seed_engine::hash::Digest;
use seed_engine::large::Six;
use seed_engine::wire;

/// A challenge with the point of one holder on the response.
type Point = (Poly, Vec<u32>);

fn respond(x: &mut Party, list: &Play, key: &[u8]) -> Result<Vec<u8>, Abort> {
    x.sign(None, &entry(RESPOND, &list.coin, &[&[0], key]))
}

fn challenge(w: &World, list: &Play, coin: &[u8]) -> Option<Poly> {
    let named = w.coordinator.challenge((&list.mu, coin, &list.first), 0, &list.positions[0].0);
    (!named.is_empty()).then(|| mldsa::sample::challenge(MlDsa65, &named[..48]))
}

/// The point in the rest of holder j, under this chain and accept key, or zeros if these give no residues.
fn point(w: &World, list: &Play, (j, rest): (usize, &[u8]), (chain, accept): (&Digest, &[u8])) -> Point {
    let head = view::body_bytes(&w.p) + 8 - rest.len();
    let mut whole = [&vec![0; head], rest].concat();
    view::wrap(&list.d, 0, chain, &mut whole);
    view::lock(&list.d, 0, j, accept, &mut whole[head - 8..]);
    let point = wire::take_residues(&whole[head..], w.p.bundles()).unwrap_or(vec![0; w.p.bundles()]);
    (challenge(w, list, &list.shown).unwrap(), point)
}

/// Whether the points of holder j, less the first one, give the key beside the shares of the cheaters. A point packs
/// T - f coefficients of the response, and two points differ by the gap of the challenges times points of s_1.
fn key(w: &World, j: usize, cheaters: &[usize], points: &[Point]) -> bool {
    let (p, lanes, mut m, mut b) = (w.p, w.p.lanes(), Vec::new(), Vec::new());
    // In each lane the point of j is a multiple of s_1 plus a known vector.
    let lane = |s: usize| {
        let nodes: Vec<_> =
            [Q - 1 - s as u32].into_iter().chain(cheaters.iter().map(|&l| l as u32 + 1)).collect();
        let weight = |i: usize| {
            let factor = |&y: &u32| ring::mul(ring::sub(j as u32 + 1, y), inverse(ring::sub(nodes[i], y)));
            nodes.iter().filter(|&&y| y != nodes[i]).map(factor).fold(view::lane_weight(&p, s, j), ring::mul)
        };
        let mut known = vec![0; 1280];
        for (i, &l) in cheaters.iter().enumerate() {
            let (by, own) = (weight(i + 1), &w.parties[l].secrets().0.points().0[s]);
            (0..1280).for_each(|a| known[a] = ring::add(known[a], ring::mul(by, own[a])));
        }
        (weight(0), known)
    };
    let (parts, (first, rest)): (Vec<_>, _) = ((0..lanes).map(lane).collect(), points.split_first().unwrap());
    for (t, (c, z)) in (0..p.bundles()).flat_map(|t| rest.iter().map(move |x| (t, x))) {
        let (mut factors, mut sum) = (vec![0; 1280], ring::sub(z[t], first.1[t]));
        for (at, a) in (lanes * t..1280.min(lanes * (t + 1))).flat_map(|at| (0..256).map(move |a| (at, a))) {
            let (r, gap) = (at % 256, |i: usize| ring::sub(c[i], first.0[i]));
            let y = if a <= r { gap(r - a) } else { ring::sub(0, gap(256 + r - a)) };
            let (to, part) = (at - r + a, &parts[at % lanes]);
            factors[to] = ring::add(factors[to], ring::mul(part.0, y));
            sum = ring::sub(sum, ring::mul(y, part.1[to]));
        }
        m.push(factors);
        b.push(sum);
    }
    let g = w.parties[0].group();
    m.len() >= 1280 && solve(m, b).is_some_and(|s| forges(g.pk(), g.t(), &s))
}

fn play(&(form, cell): &(Form, Cell)) -> String {
    let (p, three) = (row(form, cell).with_levers(INDEX), form == Form::Three);
    let (mut w, j, cheaters): (_, _, Vec<_>) = (generated(&p), p.f, (0..p.f).collect());
    // Lists of one position on true replies, until one passes.
    let (x, first, told) = loop {
        let x =
            record(&mut w, Order { attempts: 1, kits: three as usize, coins: 1, short: true, turn: 0 }, 0);
        let signers = w.signers(0);
        let mut list = Play::fresh(&mut w, signers, b"approved", 1).formed(true);
        list.round(&mut w).unwrap();
        list.go(&mut w, 1).unwrap();
        let told = list.reply.clone();
        if three {
            list.go(&mut w, 0).unwrap();
        }
        if list.passed().is_some() {
            break (x, list, told);
        }
    };
    // The keys that have shown. In three rounds the copied signer is a keeper.
    let (answers, at): (Vec<_>, _) =
        (first.answers.iter().flatten().cloned().collect(), 32 * p.t + Six::BYTES * j);
    let chain = |coin: &[u8]| {
        let (start, mut keeper) = (view::chain(&first.first, j, coin), Vec::new());
        if !three {
            return start;
        }
        let term = |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap();
        answers.iter().fold(Six::default(), |s, a| s.plus(&term(a))).encode(&mut keeper);
        view::kept(&start, &keeper)
    };
    let (shown, hidden, accept) =
        (chain(&xor(&answers, 32 * j, 32)), chain(&[0; 32]), &first.opened[0].0[1][j]);
    let rest = respond(&mut w.parties[j], &first, accept).unwrap();
    let (base, again) =
        (point(&w, &first, (j, &rest), (&shown, accept)), respond(&mut w.parties[j], &first, accept));
    // Each copy is from before List, and takes an approval.
    let resume = |number: u64, key: &[u8]| {
        let mut copy = x.passed(&w, j, &fixed("resumed", number));
        let mut list =
            Play::new(&w, first.signers, &first.message, first.coin, &first.positions).formed(true);
        copy.sign(list.approval(&w), &list.out).unwrap();
        let mut coins = (0..).map(|i| fixed::<64>("false coin", 1000 * number + i));
        list.step(&w, 1, &coins.find(|k| challenge(&w, &list, k).is_some()).unwrap());
        copy.sign(None, &list.out).unwrap();
        if three {
            list.step(&w, 0, &told);
            copy.sign(None, &list.out).unwrap();
        }
        respond(&mut copy, &list, key).map(|rest| (list, rest))
    };
    let rests: Vec<_> = (0..=p.lanes() as u64).map(|i| resume(i, accept).unwrap()).collect();
    let points = |chain: &Digest| -> Vec<_> {
        let each = rests.iter().map(|(list, rest)| point(&w, list, (j, rest), (chain, accept)));
        [base.clone()].into_iter().chain(each).collect()
    };
    let (opened, word) = (points(&shown), |found| if found { "the key" } else { "no key" });
    let least = (1..opened.len()).find(|&n| key(&w, j, &cheaters, &opened[..=n]));
    let end = |x: Option<Abort>| match x {
        Some(Abort::Test) => "refused as false",
        Some(Abort::Used) => "refused as used",
        _ => "not refused in these ways",
    };
    format!(
        "{}, index first, T - f = {}, a copy beside f cheaters: {}, with one approval each. Controls: beside f - 1 \
         cheaters, {}; without the key of the coin, {}; a false accept key is {}; a second showing with no copy is {}",
        name(&p),
        p.lanes(),
        least.map_or("no key".into(), |n| format!("the key after {n} resumptions")),
        word(key(&w, j, &cheaters[1..], &opened)),
        word(key(&w, j, &cheaters, &points(&hidden))),
        end(resume(0, &vec![0; accept.len()]).err()),
        end(again.err())
    )
}

#[test]
fn respond_at_a_copy_shows_what_a_body_shows() {
    let all = [(3, 3, 1), (3, 4, 1), (5, 7, 2)].map(|cell| [(Form::Three, cell), (Form::Two, cell)]);
    outcome("respond-copy", &each(&all.concat(), play));
}
