//! Freshet: the tests before a party echoes, holds or deals. Honest parties run the calls of the crate. The adversary
//! runs the coordinator and f parties. The files in variants/ drop one test each, and show where these plays then gain.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/dealing.rs"]
mod dealing;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::{passes, signs, slots};
use attacks_varve_freshet::outcome;
use common::lie::{Votes, bent, encoded, first_votes, in_clear, row_of, second_votes, sign_from};
use common::{Committee, FIRST, Session, committee, message};
use dealing::{World, as_sent};
use freshet::lock::value_at;
use freshet::members::head;
use freshet::notarization::statement;
use freshet::prepare::coordinator::relay;
use freshet::prepare::deal::Dealing;
use freshet::prepare::shape::{ECHO_LEN, KEM_LEN, LEAF_LEN, SEED, SPOT_TESTS, VIEW};
use freshet::prepare::{label as prepare_label, lot};
use freshet::setting::{KEY_FIRST, KEY_SECOND};
use freshet::{Claim, Rows, SALT_LEN, Setting, label};
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring::{add, centre, from_signed, lifted, mul, sub};
use nilas::vector::{add_rotated, image};
use quorum_lock::field::{Elem, ZERO, decode, scale_add};
use range_keys::decode::at_zero;
use range_keys::share::{blend, inverse, lagrange};
use range_keys::wire::{get_values, seed_bytes};
use shared::{Found, Keys};
use support::shape;

const ONE: Elem = [1, 0, 0, 0, 0, 0, 0, 0, 0];

fn never() -> Vec<u8> {
    message(FIRST + 3, b"a block with no vote")
}

fn start<'a>(
    c: &'a Committee,
    corrupt: &[usize],
) -> (World<'a>, dealing::States<freshet::prepare::party::Joined>) {
    let (w, p, _) = World::start(c, shape(4, 4, 2, 15), corrupt);
    (w, p)
}

/// Party 1 and the last f - 1 parties.
fn first_and_last(s: &Setting) -> Vec<usize> {
    [1].into_iter().chain(s.t + 2..=s.n).collect()
}

fn last(s: &Setting) -> Vec<usize> {
    (s.t + 1..=s.n).collect()
}

fn vanishing(points: &[usize], at: u32) -> u32 {
    points.iter().fold(1, |z, &x| mul(z, sub(at, x as u32)))
}

fn verdict(n: usize, w: &World, made: Option<(Session, Vec<usize>)>, s1: &[Poly; 5]) -> String {
    let end = made
        .map_or("no card".into(), |(s, _)| format!("a forgery passes: {}", signs(&s.carded, s1, &never())));
    format!("N = {n}: {}; {end}", w.refusals())
}

/// The seed at this place of the values of degree f that dealer i dealt, from the corrupt points and one more.
fn seed_at(w: &World, i: usize, at: usize, (l, share): (usize, &[u32])) -> Vec<u32> {
    let own = w.corrupt.iter().map(|&j| (j as u32, w.points(i, j).low[at..at + SEED].to_vec()));
    let (points, rows): (Vec<_>, Vec<_>) = own.chain([(l as u32, share.to_vec())]).unzip();
    at_zero(&points, &rows, points.len())
}

/// Dealer 1 of the lock base gives N - 3f parties false points of its first row, which fit a second polynomial
/// through the values of f other honest parties. The coordinator drops their complaints and counts the dealer.
/// Two lists of T signers that share at most f honest ones need N <= 4f.
fn false_points(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("false points"));
    let st = &c.setting;
    let (mut w, p) = start(&c, &first_and_last(st));
    let (all, honest) = (c.all(), w.honest());
    let (fooled, others) = honest.split_at(n - 3 * st.f);
    let through = &others[..st.f];
    let weight = st.weights(&(1..=st.t as u32).collect::<Vec<_>>(), 0)[0];
    // These parties read streams, so the dealer moves its polynomial off their points.
    let p = w.deal(p, |w: &World, i, d: &mut Dealing| {
        for (&l, v) in fooled.iter().flat_map(|l| (0..4).map(move |v| (l, v))).filter(|_| i == 1) {
            let at = w.shape.locks_at(&w.g) + VIEW * v;
            d.low[l - 1][at] = sub(d.low[l - 1][at], mul(vanishing(through, l as u32), inverse(weight)));
        }
    });
    let (p, _) = w.check(p, as_sent);
    let (request, deal) = w.count(1, &all);
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (p, _, columns) = w.spares(p, &relay(&w.g, &echoes));
    let (mut s, holders) = w.finish(p, &deal, (&all[..st.f + 1], &all), &columns).unwrap();

    let thief = Keys { c: &c, held: w.corrupt.clone() };
    let share = |&i: &usize| {
        (i, get_values(&s.holdings[i - 1].bytes()[97..][..st.share_len()], w.g.width()).unwrap())
    };
    let mut found = Found(w.corrupt.iter().map(share).collect());
    for view in 0..3 {
        let m = message(FIRST + view, b"block");
        let (tab, dig) = (s.table.tab, label::digest(&s.table.tab, &m));
        let votes = first_votes(&mut s, &m, &holders);
        let signed =
            |i: usize| c.sign(i, &statement(&tab, &votes.iter().find(|v| v.0 == i).unwrap().1[..32], &m));
        let mut rows = Rows::new(st, &tab, &m);
        votes.iter().filter(|v| !fooled.contains(&v.0)).for_each(|(i, v)| rows.add(st, *i, v).unwrap());
        let (front, who) = rows.open(st, &all).unwrap();
        let first = [front.clone(), head(st, &who), who.iter().flat_map(|&i| signed(i)).collect()].concat();
        // With no vote of the fooled parties, signatures of other honest parties fill the list.
        let other = bent(&decode(&front, 64, st.f + 1).unwrap(), through, &ONE);
        let fill = if holders.contains(&fooled[0]) { fooled } else { &others[st.f..st.f + fooled.len()] };
        let mut who = [fill, through, &w.corrupt].concat();
        who.sort();
        let sign = |&i: &usize| match w.corrupt.contains(&i) {
            true => {
                thief.sign(i, &statement(&tab, &label::check(&dig, 0, i as u8, &value_at(&other, i)), &m))
            }
            false => signed(i),
        };
        let second =
            [tab.to_vec(), encoded(&other), head(st, &who), who.iter().flat_map(sign).collect()].concat();

        let mut by_need = holders.clone();
        by_need.sort_by_key(|i| found.0.contains_key(i));
        let (late, early) = by_need.split_at(holders.len() - st.degree - 1);
        let one = Claim::check(st, &c.members, &m, &first).unwrap();
        let Ok(two) = Claim::check(st, &c.members, &m, &second) else {
            return format!("N = {n}: {}; the second notarization is refused", w.refusals());
        };
        let (a, b) = (second_votes(&mut s, &m, &one, early), second_votes(&mut s, &m, &two, late));
        found.two_salts(&s.table, &m, (&one, &a), (&two, &b));
        if let Some(s1) = found.key(st) {
            let gain = signs(&s.carded, &s1, &never());
            return format!("N = {n}: {}; s1 from view {}, a forgery passes: {gain}", w.refusals(), view + 1);
        }
    }
    format!("N = {n}: no key after three views")
}

#[test]
fn false_points_from_a_dealer_of_the_base() {
    outcome("freshet-false-points", &[4, 7, 8, 10, 13, 16].map(false_points));
}

/// A second salt under which the lot that dealer 1 keeps in the first deal is a spare, with its place among them.
fn second_deal(w: &World, deal: &[u8; 64], counted: &[usize]) -> (Vec<u8>, [u8; 64], usize) {
    let spare = |salt| {
        let (request, other) = w.count(salt, counted);
        let place = lot::sort(&w.g, &w.shape, &other, 1).spare.iter().position(|&a| a == w.kept(deal, 1))?;
        Some((request, other, place))
    };
    (2..).find_map(spare).unwrap()
}

/// Party 2 alone echoes another deal. It gets true tags from the corrupt parties, and tags under an empty link in the
/// places of f honest dealers whose parcels the coordinator kept from it. These are 2f tags, which is T - 1 at N = 3f + 1.
fn another_deal(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("another deal"));
    let st = &c.setting;
    let (mut w, p) = start(&c, &last(st));
    let (all, unheard) = (c.all(), 3..3 + st.f);
    let p = w.deal(p, |_, _, _| ());
    let (p, _) = w.check(p, |w, l, i| w.sent(l, i).filter(|_| l != 2 || !unheard.contains(&i)));
    let (request, deal) = w.count(1, &all);
    let heard: Vec<_> = c.all().into_iter().filter(|i| !unheard.contains(i)).collect();
    let (other_request, other, place) = second_deal(&w, &deal, &heard);
    let mut requests = w.to_all(&request);
    requests[1] = other_request;
    let (p, echoes) = w.echo(p, &requests);
    let mut tags = relay(&w.g, &echoes);
    tags[1] = w.tags(&echoes, 2, &other);
    for i in unheard {
        tags[1][ECHO_LEN * (i - 1)..ECHO_LEN * i].copy_from_slice(&prepare_label::echo(&[0; 98], &other));
    }
    let (mut p, replies, mut columns) = w.spares(p, &tags);
    (p[1], columns[1]) = (None, vec![Vec::new(); n]);
    let count = (w.shape.opened() + SPOT_TESTS) * heard.len();
    let sent = get_values(&replies[1], count).unwrap_or(vec![0; count]);
    let kept = w.kept(&deal, 1);
    let seed = seed_at(&w, 1, SEED * kept, (2, &sent[SEED * place..SEED * (place + 1)]));
    let s1 = w.with_own_lots(&deal, w.lot(1, kept, &seed));
    let makers = [&[1], &w.corrupt[..]].concat();
    let made = w.finish(p, &deal, (&makers, &all), &columns);
    verdict(n, &w, made, &s1)
}

#[test]
fn another_deal_for_one_party() {
    outcome("freshet-another-deal", &[4, 5, 7, 10, 16].map(another_deal));
}

/// The shortest values in the slots of the polynomials through e packed shares, one fewer than fix them.
fn shortest(s: &Setting, points: &[usize], shares: &[Vec<u32>]) -> [Poly; 5] {
    let with_zero: Vec<u32> = points.iter().map(|&i| i as u32).chain([0]).collect();
    let rows = [shares, &[vec![0; shares[0].len()]]].concat();
    let base: Vec<_> =
        (0..s.slots).map(|k| blend(&rows, &lagrange(&with_zero, s.slot(k)), 0, rows[0].len())).collect();
    let step: Vec<_> = (0..s.slots).map(|k| vanishing(points, s.slot(k))).collect();
    let mut out = [[0; 256]; 5];
    for x in 0..256 * s.groups {
        // The value in one slot fixes the others. Past the fifth element this value is zero.
        let padded = (x / 256 + 1) * s.slots > 5;
        let (k, reach) = if padded { (s.slots - 1, 0) } else { (0, 700) };
        let over = inverse(step[k]);
        let values = |y: i32| {
            let u = mul(sub(from_signed(y), base[k][x]), over);
            (0..s.slots).map(|k| add(base[k][x], mul(u, step[k]))).collect::<Vec<_>>()
        };
        let size = |v: &Vec<u32>| v.iter().map(|&a| i64::from(centre(a)).pow(2)).sum::<i64>();
        let best = (-reach..=reach).map(values).min_by_key(size).unwrap();
        for (k, r) in (0..s.slots).map(|k| (k, x / 256 * s.slots + k)).filter(|(_, r)| *r < 5) {
            out[r][x % 256] = best[k];
        }
    }
    out
}

/// The f parties 2, 4, .. echo another deal, which nobody holds, and are asked to show the spares of dealer 1.
/// With 2f = e points the short slots must give the last one, and at N = 4 two slots do not.
fn showing(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("showing"));
    let st = &c.setting;
    let (mut w, p) = start(&c, &last(st));
    let (all, apart) = (c.all(), (1..=st.f).map(|k| 2 * k).collect::<Vec<_>>());
    let p = w.deal(p, |_, _, _| ());
    let (p, _) = w.check(p, as_sent);
    let (request, deal) = w.count(1, &all);
    let (other_request, other, place) = second_deal(&w, &deal, &all);
    let mut requests = w.to_all(&request);
    apart.iter().for_each(|&l| requests[l - 1] = other_request.clone());
    let (p, echoes) = w.echo(p, &requests);
    let mut tags = relay(&w.g, &echoes);
    apart.iter().for_each(|&l| tags[l - 1] = w.tags(&echoes, l, &other));
    let (mut p, _, columns) = w.spares(p, &tags);
    let asked = all.iter().map(|l| if apart.contains(l) { vec![1] } else { Vec::new() }).collect();
    let shown = w.show(&p, &asked);
    apart.iter().for_each(|&l| p[l - 1] = None);

    let (kept, width) = (w.kept(&deal, 1), w.g.width());
    let at = LEAF_LEN * w.shape.lots(&w.g) + (32 + st.share_len()) * place + 32;
    let read = |&l: &usize| Some((l, get_values(shown[l - 1].get(at..at + st.share_len())?, width).unwrap()));
    let own = |&l: &usize| (l, w.points(1, l).high[width * kept..width * (kept + 1)].to_vec());
    let (points, shares): (Vec<_>, Vec<_>) =
        apart.iter().filter_map(read).chain(w.corrupt.iter().map(own)).unzip();
    let lot = match points.len() > st.degree {
        true => slots(st, &points[..st.degree + 1], &shares[..st.degree + 1]),
        false => shortest(st, &points, &shares),
    };
    let s1 = w.with_own_lots(&deal, lot);
    let makers = [&[1], &w.corrupt[..]].concat();
    let made = w.finish(p, &deal, (&makers, &all), &columns);
    format!("{} points at degree {}, {}", points.len(), st.degree, verdict(n, &w, made, &s1))
}

#[test]
fn a_showing_under_another_deal() {
    outcome("freshet-showing", &[4, 7, 10, 13, 16, 25].map(showing));
}

/// All hold one deal. Party 2 alone echoes a first plan and is asked to open. The coordinator then picks the sum of
/// the second plan, for all others, so that the key is one of its own choice.
fn another_plan(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("another plan"));
    let (mut w, p) = start(&c, &last(&c.setting));
    let all = c.all();
    let p = w.deal(p, |_, _, _| ());
    let (p, _) = w.check(p, as_sent);
    let (request, deal) = w.count(1, &all);
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (mut p, _, columns) = w.spares(p, &relay(&w.g, &echoes));
    let makers = [&[1], &w.corrupt[..]].concat();
    let alone = all.iter().map(|&l| if l == 2 { p[1].take() } else { None }).collect();
    let (request, plan) = w.name(&deal, &w.sum(&deal, &makers), &makers, &all);
    let (alone, echoes) = w.plan(alone, &w.to_all(&request));
    let (_, replies) = w.open(alone, &w.to_all(&w.tags(&echoes, 2, &plan)));
    let count = SEED * (makers.len() + n);
    let sent = get_values(&replies[1], count).unwrap_or(vec![0; count]);

    let chosen = prepare_label::draw(&[0; 64], 0, 0, b"chosen", &KEY_FIRST, &KEY_SECOND);
    let mut sum = image(&w.g.basis.a, &chosen.x1, &chosen.x2);
    for &i in &makers {
        let at = w.shape.openings_at(&w.g) + SEED * w.kept(&deal, i);
        let own = || w.dealings[&i].low[0][at..at + SEED].to_vec();
        let opening = if i == 1 { seed_at(&w, 1, at, (2, &sent[..SEED])) } else { own() };
        let pad = prepare_label::commit(&w.sid, i as u8, w.kept(&deal, i), &seed_bytes(&opening, 0)).1;
        add_rotated(&mut sum, &pad, 0);
    }
    let (request, plan) = w.name(&deal, &sum, &makers, &all);
    let (p, echoes) = w.plan(p, &w.to_all(&request));
    let (p, replies) = w.open(p, &relay(&w.g, &echoes));
    let request = w.table(&deal, &plan, &all, &replies).unwrap();
    let made = w.vouch(p, &request, &columns);
    verdict(n, &w, made, &chosen.x1.map(|x| lifted(&x)))
}

#[test]
fn another_plan_for_one_party() {
    outcome("freshet-another-plan", &[4, 5, 7, 10, 16].map(another_plan));
}

/// The coordinator shows each honest dealer the key that party 2 made for dealer 1. Dealer 1 gives party 2 a false
/// point, and the complaint shows the seed of this key. All makers of the key are honest.
fn one_key(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("one key"));
    let st = &c.setting;
    let (mut w, p) = start(&c, &first_and_last(st));
    let (all, key) = (c.all(), w.key(2, 1).to_vec());
    for i in w.honest().into_iter().skip(1) {
        w.invitations[i - 1][n + w.g.shown_join_len() + 64 * n..][..KEM_LEN].copy_from_slice(&key);
    }
    let p = w.deal(p, |_, i, d| d.low[1][0] = add(d.low[1][0], u32::from(i == 1)));
    let (p, verdicts) = w.check(p, as_sent);
    if w.deals.iter().flatten().count() < st.t {
        return verdict(n, &w, None, &[[0; 256]; 5]);
    }
    let (request, deal) = w.count(1, &all);
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (p, _, columns) = w.spares(p, &relay(&w.g, &echoes));
    let makers = &w.honest()[1..st.f + 2];
    let mut s1 = [[0; 256]; 5];
    for &i in makers {
        let at = SEED * w.kept(&deal, i);
        let point = w.opened(i, 2, verdicts[1][n..n + 64].try_into().unwrap()).unwrap().low;
        let lot = w.lot(i, w.kept(&deal, i), &seed_at(&w, i, at, (2, &point[at..at + SEED])));
        (0..5).for_each(|r| mldsa::ring::add_assign(&mut s1[r], &lot[r]));
    }
    let made = w.finish(p, &deal, (makers, &all), &columns);
    verdict(n, &w, made, &s1)
}

#[test]
fn one_key_for_all_dealers() {
    outcome("freshet-one-key", &[4, 5, 7, 10, 16].map(one_key));
}

/// The polynomial at X = 0 through the rows in the first f + 1 votes.
fn from_few_rows(s: &Setting, lock: u8, votes: &Votes) -> Vec<Elem> {
    let weights = lagrange(&votes[..s.f + 1].iter().map(|v| v.0 as u32).collect::<Vec<_>>(), 0);
    let term = |e: usize| {
        let rows = votes.iter().zip(&weights);
        rows.fold(ZERO, |sum, ((_, vote), &w)| scale_add(&row_of(s, lock, vote)[e], w, &sum))
    };
    (0..s.f + 1).map(term).collect()
}

/// The coordinator counts the f corrupt dealers and a few honest ones. In a view it reads each lock off the corrupt
/// rows and one honest row, and signs on as many honest finalize votes as a polynomial has slots.
fn few_dealers(n: usize, honest: usize) -> String {
    let c = committee(n, Seeds::Fixed("few dealers"));
    let (st, all) = (&c.setting, c.all());
    let (mut w, p) = start(&c, &all[..st.f]);
    let counted = &all[..st.f + honest];
    let p = w.deal(p, |_, _, _| ());
    let (p, _) = w.check(p, as_sent);
    let (request, deal) = w.count(1, counted);
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (p, _, columns) = w.spares(p, &relay(&w.g, &echoes));
    let what = format!("N = {n}, {} dealers of T = {}", counted.len(), st.t);
    let Some((mut s, _)) = w.finish(p, &deal, (&all[..st.f + 1], counted), &columns) else {
        return format!("{what}: {} honest parties refuse, no card", w.refused.len());
    };
    let m = message(FIRST, b"block");
    let dig = label::digest(&s.table.tab, &m);
    let votes = first_votes(&mut s, &m, &all);
    let (_, made) = common::lie::gather_first(&c, &s.table.tab, &m, &votes);
    let notarization = made.unwrap().0;
    let early = encoded(&from_few_rows(st, 0, &votes)) == notarization[64..st.claim_len()];

    let opened = common::open(&c, &m, &notarization);
    let votes = second_votes(&mut s, &m, &opened, &all[..st.degree + 1]);
    let clear = in_clear(st, &dig, &from_few_rows(st, 1, &votes), &votes);
    let points: Vec<u32> = (1..=st.degree as u32 + 1).collect();
    let signed = sign_from(&s.table, &opened, &points, &clear).is_some_and(|mut bytes| {
        bytes[..SALT_LEN].copy_from_slice(&label::salt(&dig, &notarization[64..st.claim_len()]));
        passes(&s.carded, &m, &bytes)
    });
    let (few, due) = (st.slots, n - 2 * st.f);
    format!(
        "{what}: salt at one honest vote: {early}; signature at {few} honest votes, of {due} due: {signed}"
    )
}

#[test]
fn fewer_than_t_dealers() {
    let play = |n: usize| [1, n - 2 * ((n - 1) / 3)].map(|honest| few_dealers(n, honest));
    outcome("freshet-few-dealers", &[5, 10, 16, 25].into_iter().flat_map(play).collect::<Vec<_>>());
}
