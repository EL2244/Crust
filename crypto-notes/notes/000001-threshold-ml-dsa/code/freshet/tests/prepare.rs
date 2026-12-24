//! The preparation, from the first message to views that stock verifiers accept.
mod common;
mod support;
use common::*;
use freshet::prepare::coordinator::{Checking, Fault, lives};
use freshet::prepare::deal::Dealing;
use freshet::prepare::party::{COMPLAINT, Deal, Dealt, GOOD, hello};
use freshet::prepare::shape::{KEM_LEN, LEAF_LEN, SEAL_LEN, SEED, SEED_LEN, SPOT_TESTS, VIEW};
use freshet::prepare::{Group, Shape, deal, label, lot, spares};
use freshet::table::{ENTRY_LEN, NONE};
use freshet::{Abort, Setting, Terms};
use harness::Meter;
use harness::meter::Hop;
use harness::seed::Seeds;
use mldsa::Q;
use mldsa::ring::{add, mul, sub};
use nilas::certificate::Identity;
use range_keys::share::lagrange;
use range_keys::wire::{get_values, put_values};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use support::*;

/// Runs all views that have a nonce on these voters, and gives the numbers of signed and of spoiled ones.
fn run_views(c: &Committee, s: &mut Session, voters: &[usize]) -> (usize, usize) {
    let (mut signed, mut spoiled) = (0, 0);
    for place in 0..s.table.terms.views {
        if s.table.nonce(place) == NONE {
            continue;
        }
        let m = message(FIRST + place as u64, b"block");
        let (notarization, read) = notarize(c, s, &m, voters, |_, _| ()).unwrap();
        assert_eq!(read, c.setting.t);
        match finalize(c, s, &m, &open(c, &m, &notarization), voters, |_, _| ()) {
            Some(made) => {
                assert_final(s, &m, &made.bytes);
                signed += 1;
            }
            None => spoiled += 1,
        }
    }
    (signed, spoiled)
}

#[test]
fn honest_sessions_sign_all_views() {
    for (n, views, span) in [(4, 8, 8), (5, 6, 3), (7, 9, 4), (10, 10, 10), (13, 6, 6), (25, 12, 6)] {
        let c = committee(n, Seeds::Fixed("honest"));
        let made = prepare(&mut Meter::new(n), &c, &Run::new(&c, shape(views, span, 3, 2))).unwrap();
        assert!(made.named.is_empty() && REFUSALS.take().is_empty());
        let (mut s, mut holders) = made.session(&c);
        assert_eq!(holders.len(), n);
        holders.reverse();
        assert_eq!(run_views(&c, &mut s, &holders), (views, 0));
    }
}

/// What a run shows: the named parties, the holders, the refusals and the signed and spoiled views.
#[derive(Debug, PartialEq)]
struct Outcome {
    named: Vec<u8>,
    counted: usize,
    holders: usize,
    refused: Vec<(usize, Abort)>,
    views: (usize, usize),
}

fn outcome(
    c: &Committee,
    run: &Run,
    tamper: impl FnMut(Hop, Vec<u8>) -> Vec<u8> + 'static,
) -> Result<Outcome, Fault> {
    let (mut meter, mut tamper) = (Meter::new(c.setting.n), tamper);
    meter.tamper(move |hop, message| Some(tamper(hop, message)));
    let made = prepare(&mut meter, c, run)?;
    let (mut named, counted) = (made.named.clone(), made.counted.len());
    named.sort();
    let (mut s, mut holders) = made.session(c);
    // The last parties read their rows from columns, so they vote first.
    holders.reverse();
    let views = run_views(c, &mut s, &holders);
    Ok(Outcome { named, counted, holders: holders.len(), refused: REFUSALS.take(), views })
}

fn seven() -> Committee {
    committee(7, Seeds::Fixed("seven"))
}

fn small(c: &Committee) -> Run<'static> {
    Run { shifts: 4, ..Run::new(c, shape(7, 4, 2, 1)) }
}

fn untouched(_: Hop, message: Vec<u8>) -> Vec<u8> {
    message
}

/// Changes one part of the message at this step, from or to the listed parties.
fn on_part(
    step: usize,
    from_party: bool,
    parties: &[usize],
    parts: usize,
    mut change: impl FnMut(usize, &mut [Vec<u8>]) + 'static,
) -> impl FnMut(Hop, Vec<u8>) -> Vec<u8> + 'static {
    let parties = parties.to_vec();
    move |hop, message| {
        if hop.step != step || hop.from_party != from_party || !parties.contains(&(hop.party + 1)) {
            return message;
        }
        if parts == 0 {
            let mut whole = [message];
            change(hop.party + 1, &mut whole);
            return whole.concat();
        }
        let mut all = split(&message, parts);
        change(hop.party + 1, &mut all);
        join(&all.iter().map(|p| &p[..]).collect::<Vec<_>>())
    }
}

fn bump(bytes: &mut Vec<u8>, count: usize, place: usize, delta: u32) {
    let mut values = get_values(bytes, count).unwrap();
    values[place] = add(values[place], delta);
    bytes.clear();
    put_values(bytes, &values);
}

#[test]
fn f_absent_parties_are_borne_and_one_more_is_not() {
    let c = seven();
    let found = outcome(&c, &Run { present: vec![1, 3, 4, 6, 7], ..small(&c) }, untouched).unwrap();
    assert_eq!(found, Outcome { named: vec![], counted: 5, holders: 5, refused: vec![], views: (5, 0) });
    assert_eq!(outcome(&c, &Run { present: vec![1, 3, 4, 6], ..small(&c) }, untouched), Err(Fault::TooFew));
}

/// Dealer 1 moves one point of party 5. Its own echo is then on another header, so it drops out where it is counted.
fn moved_point(place: impl Fn(&Forge) -> usize + Sync, delta: u32, hide: bool) -> Outcome {
    let c = seven();
    let forge = |forge: &Forge, deal: &mut Deal| {
        if forge.i == 1 {
            forge.shift(deal, 5, place(forge), delta);
            forge.reseal(deal);
        }
    };
    let quiet = on_part(CHECK, true, &[5][..usize::from(hide)], 0, |_, m| m[0] = vec![GOOD; 7]);
    outcome(&c, &Run { forge: &forge, ..small(&c) }, quiet).unwrap()
}

#[test]
fn a_point_off_its_polynomial_convicts_the_dealer_at_both_degrees() {
    let seed = |_: &Forge| 0usize;
    let lock = |forge: &Forge| forge.shape.locks_at(forge.g) + VIEW + 3;
    let share = |forge: &Forge| forge.shape.low(forge.g) + 5 * forge.g.width() + 9;
    for place in [&seed as &(dyn Fn(&Forge) -> usize + Sync), &lock, &share] {
        let found = moved_point(place, 1, false);
        assert_eq!((found.named, found.counted, found.holders, found.views), (vec![1], 6, 7, (6, 0)));
        let twin = moved_point(place, 0, false);
        assert_eq!((twin.named, twin.counted, twin.holders, twin.views), (vec![], 7, 7, (7, 0)));
    }
}

#[test]
fn a_party_that_found_a_counted_dealer_bad_takes_no_further_step() {
    let found = moved_point(|forge| forge.shape.locks_at(forge.g), 1, true);
    assert_eq!((found.counted, found.holders), (7, 5));
    assert_eq!(found.refused, [(5, Abort::Dealers), (1, Abort::Quorum)]);
    assert_eq!(moved_point(|forge| forge.shape.locks_at(forge.g), 0, true).refused, []);
}

#[test]
fn a_false_root_convicts_the_dealer() {
    let c = seven();
    for (flip, named) in [(1, vec![2]), (0, vec![])] {
        let forge = |forge: &Forge, deal: &mut Deal| {
            if forge.i == 2 {
                deal.front[forge.g.roots_at() + LEAF_LEN * 2] ^= flip;
                forge.reseal(deal);
            }
        };
        assert_eq!(outcome(&c, &Run { forge: &forge, ..small(&c) }, untouched).unwrap().named, named);
    }
}

#[test]
fn a_false_complaint_names_its_sender() {
    let c = seven();
    let (run, name) = (small(&c), group(&c).name());
    let (shape, seeds) = (run.shape.encode(), c.seeds);
    let (mut sid, mut parcel) = ([0; 64], Vec::new());
    let tamper = move |hop: Hop, mut m: Vec<u8>| {
        match (hop.step, hop.from_party, hop.party) {
            (1, false, _) => sid = label::session(&name, &m, &shape),
            (CHECK, false, 3) => parcel = split(&m, 14)[1].clone(),
            (CHECK, true, 3) => {
                m[0] = COMPLAINT;
                m.extend(label::kem_seed(
                    &seeds.get("prepare", 4, 2),
                    &seeds.get("lasting", 4, 0),
                    &sid,
                    4,
                    1,
                ));
                m.extend(&parcel);
            }
            _ => (),
        }
        m
    };
    let found = outcome(&c, &run, tamper).unwrap();
    assert_eq!((found.named, found.counted, found.views), (vec![4], 7, (7, 0)));
}

/// The product of the gaps from x to parties 2, 3 and 4.
fn vanishing(x: u32) -> u32 {
    [2, 3, 4].into_iter().fold(1, |z, l| mul(z, sub(x, l)))
}

/// Dealer 1 moves its slots by scale times a polynomial that vanishes at f + 1 honest points. It and party 7 move
/// their sums back by that polynomial. It gives the outcome and the parties that had to show.
fn moved_slots(scale: u32, slip: Option<(&'static str, &Group)>) -> (Result<Outcome, Fault>, Vec<usize>) {
    moved_beside(scale, slip, 0)
}

/// The same, with one party that sends no sums.
fn moved_beside(
    scale: u32,
    slip: Option<(&'static str, &Group)>,
    silent: usize,
) -> (Result<Outcome, Fault>, Vec<usize>) {
    let c = seven();
    let cheat = |g: &Group, i: usize, d: &mut Dealing| {
        for s in 0..g.setting.slots * usize::from(i == 1) {
            let (delta, len) = (mul(scale, vanishing(Q - 1 - s as u32)), d.high[s].len() - 10);
            d.high[s][..len].iter_mut().for_each(|x| *x = add(*x, delta));
        }
    };
    let run = Run { cheat: &cheat, slip, ..small(&c) };
    let (g, shape) = (group(&c), run.shape.clone());
    let (mut sid, mut headers, mut deal) = ([0; 64], Vec::new(), [0; 64]);
    let asked = Rc::new(RefCell::new(Vec::new()));
    let log = asked.clone();
    let tamper = move |hop: Hop, m: Vec<u8>| {
        let l = hop.party + 1;
        match (hop.step, hop.from_party) {
            (1, false) => sid = label::session(&g.name(), &m, &shape.encode()),
            (DEAL, true) => headers.extend(label::header(&sid, l as u8, &split(&m, 1)[0][..g.header_len()])),
            (ECHO, false) => deal = label::deal(&sid, &m, &headers),
            (SPARES, true) if l == 1 || l == 7 => {
                let (mut parts, mut back) = (split(&m, 8), Vec::new());
                let ones = vec![1; g.width() * shape.spares()];
                spares::sums(&g, &ones, &spares::weights(&g, &shape, &deal, 1), &mut back);
                let seeds = 7 * shape.opened();
                for r in 0..SPOT_TESTS {
                    bump(&mut parts[0], seeds + 14, seeds + r, sub(0, mul(vanishing(l as u32), back[r])));
                }
                return join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>());
            }
            (SPARES, true) if l == silent => {
                let parts = split(&m, 8);
                return join(
                    &[&[][..]].into_iter().chain(parts[1..].iter().map(|p| &p[..])).collect::<Vec<_>>(),
                );
            }
            (SHOW, false) => log.borrow_mut().push(l),
            _ => (),
        }
        m
    };
    (outcome(&c, &run, tamper), asked.take())
}

#[test]
fn moved_slots_fit_a_quorum_of_sums_and_fail_on_the_shown_points() {
    let (found, asked) = moved_slots(1, None);
    let found = found.unwrap();
    assert_eq!(asked, [5, 6]);
    assert_eq!((found.named, found.views), (vec![1], (6, 0)));
    let (twin, asked) = moved_slots(0, None);
    let twin = twin.unwrap();
    assert_eq!(asked, [1, 7]);
    assert_eq!((twin.named, twin.views), (vec![1, 7], (7, 0)));
}

#[test]
fn a_showing_of_other_points_names_its_sender() {
    let c = seven();
    let run = small(&c);
    let count = 7 * (run.shape.opened() + SPOT_TESTS);
    let mut sums = on_part(SPARES, true, &[6], 8, move |_, m| bump(&mut m[0], count, count - 1, 1));
    let mut points = on_part(SHOW, true, &[6], 0, |_, m| *m[0].last_mut().unwrap() ^= 1);
    let found = outcome(&c, &run, move |hop, m| points(hop, sums(hop, m))).unwrap();
    assert_eq!((found.named, found.views), (vec![6], (7, 0)));
}

/// Party 6 moves one point of dealer 7 and its sums with it, so that only the leaf or the root shows the lie.
#[test]
fn a_showing_that_fits_false_sums_names_its_sender() {
    for new_leaf in [false, true] {
        let c = seven();
        let run = small(&c);
        let (g, shape) = (group(&c), run.shape.clone());
        let (mut sid, mut headers, mut deal) = ([0; 64], Vec::new(), [0; 64]);
        let tamper = move |hop: Hop, mut m: Vec<u8>| {
            let l = hop.party + 1;
            match (hop.step, hop.from_party) {
                (1, false) => sid = label::session(&g.name(), &m, &shape.encode()),
                (DEAL, true) => {
                    headers.extend(label::header(&sid, l as u8, &split(&m, 1)[0][..g.header_len()]))
                }
                (ECHO, false) => deal = label::deal(&sid, &m, &headers),
                (SPARES, true) if l == 6 => {
                    let (mut parts, mut moved) = (split(&m, 8), Vec::new());
                    let mut point = vec![0; g.width() * shape.spares()];
                    point[0] = 1;
                    spares::sums(&g, &point, &spares::weights(&g, &shape, &deal, 7), &mut moved);
                    let count = 7 * (shape.opened() + SPOT_TESTS);
                    for r in 0..SPOT_TESTS {
                        bump(&mut parts[0], count, count - SPOT_TESTS + r, moved[r]);
                    }
                    return join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>());
                }
                (SHOW, true) if l == 6 => {
                    let (at, len) = (LEAF_LEN * shape.lots(&g), 32 + g.setting.share_len());
                    let mut points = m[at + 32..at + len].to_vec();
                    bump(&mut points, g.width(), 0, 1);
                    m[at + 32..at + len].copy_from_slice(&points);
                    if new_leaf {
                        let leaf = label::leaf(&label::pair(&sid, 7, 6), &m[at..at + len]);
                        let spare = lot::sort(&g, &shape, &deal, 7).spare[0];
                        m[LEAF_LEN * spare..][..LEAF_LEN].copy_from_slice(&leaf);
                    }
                }
                _ => (),
            }
            m
        };
        let found = outcome(&c, &run, tamper).unwrap();
        assert_eq!((found.named, found.views), (vec![6], (7, 0)));
    }
}

/// The liars move one value of their columns and tag them again, or leave the tag as it is.
fn false_columns(liars: &'static [usize], tagged: bool) -> Outcome {
    let c = seven();
    let (run, name, seeds) = (small(&c), group(&c).name(), c.seeds);
    let (shape, mut sid, mut links) = (run.shape.encode(), [0; 64], std::collections::BTreeMap::new());
    let tamper = move |hop: Hop, m: Vec<u8>| {
        let l = hop.party + 1;
        match (hop.step, hop.from_party) {
            (1, false) => sid = label::session(&name, &m, &shape),
            (DEAL, true) => {
                for j in [6, 7].into_iter().filter(|j| *j != l) {
                    let lasting = seeds.get("lasting", j, 0);
                    let seed = label::kem_seed(&seeds.get("prepare", j, 2), &lasting, &sid, j as u8, l as u8);
                    let secret = kem::decapsulate(kem::Set::MlKem1024, &seed, &split(&m, 9)[j + 1][..1568]);
                    links.insert((l, j), label::link(&sid, l as u8, j as u8, &secret.unwrap()));
                }
            }
            (SPARES, true) if liars.contains(&l) => {
                let mut parts = split(&m, 8);
                for j in [6, 7] {
                    let end = parts[j].len() - 32;
                    let old = parts[j].split_off(end);
                    bump(&mut parts[j], 7 * VIEW, l, 1);
                    let new = label::stamp(&links[&(l, j)], &parts[j]);
                    parts[j].extend(if tagged { &new[..] } else { &old });
                }
                return join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>());
            }
            _ => (),
        }
        m
    };
    outcome(&c, &run, tamper).unwrap()
}

#[test]
fn f_false_columns_are_borne_and_one_more_is_not() {
    for tagged in [true, false] {
        let found = false_columns(&[1, 4], tagged);
        assert_eq!((found.holders, found.refused, found.views), (7, vec![], (7, 0)));
        let found = false_columns(&[1, 2, 4], tagged);
        assert_eq!((found.holders, found.refused), (5, vec![(6, Abort::Columns), (7, Abort::Columns)]));
    }
}

#[test]
fn false_dealt_openings_of_key_lots_fail_on_the_spares() {
    let c = seven();
    let run = small(&c);
    let at = run.shape.openings_at(&group(&c));
    let cheat = |_: &Group, i: usize, d: &mut Dealing| {
        (0..4).for_each(|a| d.low[0][at + SEED * a] = add(d.low[0][at + SEED * a], u32::from(i == 3)))
    };
    let found = outcome(&c, &Run { cheat: &cheat, ..run }, untouched).unwrap();
    assert_eq!((found.named, found.views), (vec![3], (6, 0)));
}

#[test]
fn false_shares_of_seeds_openings_and_masters_name_their_senders() {
    let c = seven();
    let mut seeds = on_part(SPARES, true, &[2], 8, |_, m| m[0][0] ^= 1);
    let mut openings = on_part(OPEN, true, &[5], 0, |_, m| m[0][0] ^= 1);
    let found = outcome(&c, &small(&c), move |hop, m| openings(hop, seeds(hop, m))).unwrap();
    assert_eq!((found.named, found.views), (vec![2, 5], (7, 0)));
    // Six openings stand before the seven masters.
    let masters = on_part(OPEN, true, &[1], 0, |_, m| bump(&mut m[0], SEED * (6 + 7), SEED * 6, 1));
    let found = outcome(&c, &small(&c), masters).unwrap();
    assert_eq!((found.named, found.views), (vec![1], (7, 0)));
}

#[test]
fn a_false_master_names_the_dealer_and_drops_its_nonces() {
    let c = seven();
    let run = small(&c);
    let at = run.shape.master_at(&group(&c));
    let cheat = |_: &Group, i: usize, d: &mut Dealing| d.low[0][at] = add(d.low[0][at], u32::from(i == 3));
    let found = outcome(&c, &Run { cheat: &cheat, ..run }, untouched).unwrap();
    assert_eq!((found.named, found.views), (vec![3], (4, 0)));
}

#[test]
fn a_false_lot_is_caught_as_a_spare_or_spoils_one_view() {
    let c = seven();
    let (mut caught, mut passed) = (0, 0);
    for case in 0..15 {
        let run = small(&c);
        let at = run.shape.body_at(&group(&c), run.shape.key_lots() + case % 5) + 13 * case;
        let cheat = |_: &Group, i: usize, d: &mut Dealing| d.back[at + 1] ^= 16 * u8::from(i == 3);
        let found = outcome(&c, &Run { cheat: &cheat, ..run }, untouched).unwrap();
        caught += usize::from(found.views == (6, 0) && found.named == [3]);
        passed += usize::from(found.views == (6, 1));
    }
    assert!(caught > 0 && passed > 0 && caught + passed == 15);
}

#[test]
fn a_false_digest_of_a_kept_key_lot_ends_the_session() {
    let c = committee(4, Seeds::Fixed("four"));
    let cheat = |_: &Group, i: usize, d: &mut Dealing| d.digests[0] ^= u8::from(i != 1);
    let bare = Run { cheat: &cheat, ..Run::new(&c, shape(2, 2, 1, 0)) };
    assert!(matches!(outcome(&c, &bare, untouched), Err(Fault::BadLot(_))));
    assert!(outcome(&c, &Run::new(&c, shape(2, 2, 1, 0)), untouched).is_ok());
}

#[test]
fn the_names_of_round_8_stand_beside_a_false_lot() {
    let c = committee(10, Seeds::Fixed("ten"));
    let bare = || Run { shifts: 1, ..Run::new(&c, shape(4, 4, 1, 0)) };
    let at = bare().shape.master_at(&group(&c));
    // Dealer 3 lists falsely, party 6 sends a false row, and one more dealer gives a false digest.
    let run = |bad: usize| {
        let cheat = |_: &Group, i: usize, d: &mut Dealing| {
            d.low[0][at] = add(d.low[0][at], u32::from(i == 3));
            d.digests[0] ^= u8::from(i == bad);
        };
        let lie = on_part(OPEN, true, &[6], 0, |_, m| m[0][0] ^= 1);
        (outcome(&c, &Run { cheat: &cheat, ..bare() }, lie).map(|o| o.named), BESIDE.take())
    };
    assert_eq!(run(0), (Ok(vec![3, 6]), None));
    let mut ended = 0;
    for bad in [1, 2, 4, 5, 7, 8, 9, 10] {
        let found = run(bad);
        let stop = (Err(Fault::BadLot(bad as u8)), Some(vec![3, 6]));
        assert!(found == stop || found == (Ok(vec![3, 6]), None), "{found:?}");
        ended += usize::from(found == stop);
    }
    assert!(ended >= 2);
    // An empty list stands beside the other faults.
    let silent = on_part(OPEN, true, &[1, 2, 3, 4], 0, |_, m| m[0].clear());
    assert_eq!((outcome(&c, &bare(), silent), BESIDE.take()), (Err(Fault::TooFew), Some(vec![])));
    let other = group(&committee(10, Seeds::Fixed("others")));
    let slip = Run { slip: Some(("open", &other)), ..bare() };
    assert_eq!((outcome(&c, &slip, untouched), BESIDE.take()), (Err(Fault::Request), Some(vec![])));
}

#[test]
fn the_coordinator_answers_numbers_out_of_range_with_nothing() {
    let c = seven();
    let seen = AtomicUsize::new(0);
    let look = |g: &Group, stage: Stage| {
        seen.fetch_add(1, SeqCst);
        match stage {
            Stage::Taken(checking) => {
                for i in [0, 8, 257, usize::MAX] {
                    checking.leave_out(i);
                    assert!(!checking.joined(i) && checking.front(i).is_empty());
                }
                assert!((1..=7).all(|i| checking.joined(i) && !checking.front(i).is_empty()));
            }
            Stage::Examined(judging, _) => {
                let other = group(&committee(7, Seeds::Fixed("others")));
                judging.expose(&other, 0, &vec![vec![0; shape(7, 4, 2, 1).showing_len(g)]; 7]);
                for j in [7, 8, usize::MAX] {
                    judging.expose(g, j, &vec![vec![0; shape(7, 4, 2, 1).showing_len(g)]; 7]);
                    let none = [judging.examine(g, j)];
                    assert!((1..=7).all(|l| judging.disputes(&none, l).is_empty()));
                }
            }
            Stage::Opened(tabling) => {
                assert_eq!(tabling.nonces(g), 7);
                for (v, shifts) in [(7, 1), (8, 1), (99, 1), (usize::MAX, 1), (6, 17), (0, u16::MAX)] {
                    assert!(tabling.entry(g, v, shifts).is_empty());
                }
                assert_eq!(tabling.entry(g, 6, 16).len(), ENTRY_LEN);
            }
        }
    };
    let found = outcome(&c, &Run { look: &look, ..small(&c) }, untouched).unwrap();
    assert_eq!((found.named, found.counted, found.views, seen.load(SeqCst)), (vec![], 7, (7, 0), 3));
    // Party 7 gives a false sum for dealer 6, and no number beyond N reads as 7.
    let count = 7 * (small(&c).shape.opened() + SPOT_TESTS);
    let sums = on_part(SPARES, true, &[7], 8, move |_, m| bump(&mut m[0], count, count - 3, 1));
    let asked = |_: &Group, stage: Stage| {
        if let Stage::Examined(judging, examined) = stage {
            let lists = [0, 7, 8, 263, usize::MAX - 248].map(|l| judging.disputes(examined, l));
            assert_eq!(lists, [vec![], vec![6], vec![], vec![], vec![]]);
        }
    };
    assert_eq!(outcome(&c, &Run { look: &asked, ..small(&c) }, sums).unwrap().named, [7]);
    // The first and the last dealer can be left out, which leaves five dealers and five nonces. A result from past the
    // end gives no plan.
    let ends = |g: &Group, stage: Stage| match stage {
        Stage::Taken(checking) => [1, 7].into_iter().for_each(|i| checking.leave_out(i)),
        Stage::Examined(judging, _) => {
            let none = [5, 6].map(|j| judging.examine(g, j));
            assert!(judging.dealers() == 5 && (1..=7).all(|l| judging.disputes(&none, l).is_empty()));
        }
        Stage::Opened(tabling) => {
            let lengths = [4, 5, 6].map(|v| tabling.entry(g, v, 1).len());
            assert_eq!((tabling.nonces(g), lengths), (5, [ENTRY_LEN, 0, 0]));
        }
    };
    assert_eq!(outcome(&c, &Run { look: &ends, ..small(&c) }, untouched).unwrap().counted, 5);
    // A party with a number above the count of dealers still has its disputes.
    let count = 5 * (small(&c).shape.opened() + SPOT_TESTS);
    let sums = on_part(SPARES, true, &[7], 8, move |_, m| bump(&mut m[0], count, count - 3, 1));
    assert_eq!(outcome(&c, &Run { look: &ends, ..small(&c) }, sums).unwrap().named, [7]);
    let past = |g: &Group, stage: Stage| {
        if let Stage::Examined(judging, examined) = stage {
            examined[6] = judging.examine(g, 7);
        }
    };
    let found = outcome(&c, &Run { look: &past, ..small(&c) }, untouched);
    assert_eq!((found, NAMED.take()), (Err(Fault::Request), vec![]));
}

/// The refusal of party 2 when its last request is changed.
fn last_request(present: usize, change: impl Fn(&mut [u8], &mut [u8]) + 'static) -> Vec<(usize, Abort)> {
    let c = seven();
    let tamper = on_part(VOUCH, false, &[2], 8, move |_, m| {
        let (openings, entries) = m[0].split_at_mut(6 * SEED_LEN);
        change(openings, entries)
    });
    let mut meter = Meter::new(7);
    let mut tamper = tamper;
    meter.tamper(move |hop, m| Some(tamper(hop, m)));
    let _ = prepare(&mut meter, &c, &Run { present: (1..=present).collect(), ..small(&c) });
    REFUSALS.take()
}

#[test]
fn a_party_refuses_false_openings_and_false_numbers_of_nonces() {
    let set = |place: usize, nonce: u32| {
        move |_: &mut [u8], entries: &mut [u8]| {
            entries[ENTRY_LEN * place..][..4].copy_from_slice(&nonce.to_be_bytes())
        }
    };
    assert_eq!(last_request(7, |openings, _| openings[0] ^= 1), [(2, Abort::Opening)]);
    assert_eq!(last_request(7, set(1, 0)), [(2, Abort::Nonces)]);
    assert_eq!(last_request(7, set(3, 4)), [(2, Abort::Nonces)]);
    assert_eq!(last_request(6, set(6, 6)), [(2, Abort::Nonces)]);
    assert_eq!(last_request(7, set(6, 6)), []);
    assert_eq!(last_request(7, set(1, NONE)), []);
}

#[test]
fn two_deals_or_two_plans_are_not_both_held() {
    let c = seven();
    let salt = on_part(ECHO, false, &[1, 2, 3], 0, |_, m| m[0][0] ^= 1);
    let all: Vec<_> = (1..=7).map(|i| (i, Abort::Quorum)).collect();
    assert_eq!(outcome(&c, &small(&c), salt), Err(Fault::TooFew));
    assert_eq!(REFUSALS.take(), all);
    let order = |parties: &'static [usize]| {
        on_part(PLAN, false, parties, 0, |_, m| {
            let end = m[0].len();
            m[0].swap(end - 1, end - 2)
        })
    };
    assert_eq!(outcome(&c, &small(&c), order(&[1, 2, 3])), Err(Fault::TooFew));
    assert_eq!(REFUSALS.take(), all);
    let found = outcome(&c, &small(&c), order(&[1, 2])).unwrap();
    assert_eq!((found.refused, found.views), (vec![(1, Abort::Quorum), (2, Abort::Quorum)], (7, 0)));
}

#[test]
fn a_deal_needs_a_quorum_of_dealers_and_a_plan_needs_distinct_counted_ones() {
    let c = seven();
    let refusal = |step, change: fn(&mut Vec<u8>)| {
        outcome(&c, &small(&c), on_part(step, false, &[2], 0, move |_, m| change(&mut m[0]))).unwrap().refused
    };
    assert_eq!(refusal(ECHO, |m| m.truncate(32 + 4)), [(2, Abort::Dealers)]);
    assert_eq!(refusal(ECHO, |m| m.truncate(32 + 5)), [(2, Abort::Quorum)]);
    assert_eq!(refusal(PLAN, |m| m.push(*m.last().unwrap())), [(2, Abort::Dealers)]);
    assert_eq!(refusal(PLAN, |m| m.push(8)), [(2, Abort::Dealers)]);
    assert_eq!(refusal(ECHO, |m| m[33] = m[32]), [(2, Abort::Dealers)]);
    assert_eq!(refusal(ECHO, |m| m[34] = m[32]), [(2, Abort::Dealers)]);
    // A plan ends in three makers and seven passing dealers.
    for twice in [9, 8] {
        let change = on_part(PLAN, false, &[2], 0, move |_, m| {
            let end = m[0].len();
            m[0][end - twice] = m[0][end - 10]
        });
        assert_eq!(outcome(&c, &small(&c), change).unwrap().refused, [(2, Abort::Dealers)]);
    }
    let without = |m: &mut Vec<u8>, maker: bool| {
        let (makers, passing) = (m[m.len() - 10..m.len() - 7].to_vec(), m.split_off(m.len() - 7));
        let gone = *passing.iter().find(|i| makers.contains(i) == maker).unwrap();
        m.extend(passing.into_iter().filter(|i| *i != gone));
    };
    for (maker, why) in [(true, Abort::Dealers), (false, Abort::Quorum)] {
        let change = on_part(PLAN, false, &[2], 0, move |_, m| without(&mut m[0], maker));
        assert_eq!(outcome(&c, &small(&c), change).unwrap().refused, [(2, why)]);
    }
    assert_eq!(refusal(DEAL, |m| *m.last_mut().unwrap() ^= 1), [(2, Abort::Signature)]);
    assert_eq!(refusal(1, |m| m[64] ^= 1), [(2, Abort::Session)]);
}

/// What a reader of all seeds learns up to the deal: the session, each dealer's header, and its link to one party.
#[derive(Default)]
struct Seen {
    sid: Vec<u8>,
    headers: Vec<u8>,
    links: Vec<[u8; 98]>,
}

impl Seen {
    fn read(&mut self, c: &Committee, shape: &[u8], to: usize, hop: Hop, m: &[u8]) {
        let (g, l) = (group(c), hop.party + 1);
        if (hop.step, hop.from_party) == (1, false) {
            self.sid = label::session(&g.name(), m, shape).to_vec();
            (self.headers, self.links) = (vec![0; 64 * 7], vec![[0; 98]; 7]);
        } else if (hop.step, hop.from_party) == (DEAL, true) {
            let (sid, parts) = (self.sid[..].try_into().unwrap(), split(m, 9));
            let header = label::header(&sid, l as u8, &parts[0][..g.header_len()]);
            self.headers[64 * (l - 1)..64 * l].copy_from_slice(&header);
            if l != to {
                let seed = kem_seed(c, &sid, to, l);
                let secret = kem::decapsulate(kem::Set::MlKem1024, &seed, &parts[to + 1][..KEM_LEN]).unwrap();
                self.links[l - 1] = label::link(&sid, l as u8, to as u8, &secret);
            }
        }
    }
}

/// The refusals of a run among the first parties.
fn refusals(
    present: usize,
    mut tamper: impl FnMut(Hop, Vec<u8>) -> Vec<u8> + 'static,
) -> Vec<(usize, Abort)> {
    let (c, mut meter) = (seven(), Meter::new(7));
    meter.tamper(move |hop, m| Some(tamper(hop, m)));
    let _ = prepare(&mut meter, &c, &Run { present: (1..=present).collect(), ..small(&c) });
    REFUSALS.take()
}

/// The link of a dealer that a party did not take is zero, so anyone can tag under it.
#[test]
fn echoes_of_dealers_that_were_not_heard_count_for_nothing() {
    for (places, refused) in [([6, 7], vec![(2, Abort::Quorum)]), ([4, 5], vec![])] {
        let (c, mut seen, mut deal) = (seven(), Seen::default(), [0; 64]);
        let shape = small(&c).shape.encode();
        let found = refusals(5, move |hop, mut m| {
            seen.read(&c, &shape, 2, hop, &m);
            if (hop.step, hop.from_party) == (ECHO, false) {
                deal = label::deal(&seen.sid[..].try_into().unwrap(), &m, &seen.headers[..64 * 5]);
            } else if (hop.step, hop.from_party, hop.party) == (SPARES, false, 1) {
                m[32 * 3..].fill(0);
                for l in places {
                    m[32 * (l - 1)..32 * l].copy_from_slice(&label::echo(&seen.links[l - 1], &deal));
                }
            }
            m
        });
        assert_eq!(found, refused);
    }
}

/// Party 6 loses two columns, and gets true values again under the link of party 5 or of the absent party 7.
#[test]
fn a_column_of_a_dealer_that_was_not_heard_counts_for_nothing() {
    for (from, refused) in [(7, vec![(6, Abort::Columns)]), (5, vec![])] {
        let (c, mut seen) = (seven(), Seen::default());
        let shape = small(&c).shape.encode();
        let found = refusals(6, move |hop, m| {
            seen.read(&c, &shape, 6, hop, &m);
            if (hop.step, hop.from_party, hop.party) != (VOUCH, false, 5) {
                return m;
            }
            let (mut parts, count) = (split(&m, 8), 7 * VIEW);
            let mut values = label::column(&seen.links[from - 1], count);
            for (l, weight) in (1..).zip(lagrange(&[1, 2, 3], from as u32)) {
                let sent = get_values(&parts[l][..parts[l].len() - 32], count).unwrap();
                let pad = label::column(&seen.links[l - 1], count);
                (0..count).for_each(|x| values[x] = add(values[x], mul(weight, sub(sent[x], pad[x]))));
            }
            (parts[4], parts[5]) = (Vec::new(), Vec::new());
            put_values(&mut parts[from], &values);
            let stamp = label::stamp(&seen.links[from - 1], &parts[from]);
            parts[from].extend(stamp);
            join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>())
        });
        assert_eq!(found, refused);
    }
}

/// A complaint shows the seed of one key, so a key that served two dealers would open both parcels.
#[test]
fn a_dealer_refuses_the_key_that_a_receiver_made_for_another_dealer() {
    let c = seven();
    let refusal = |dealer: usize| {
        let mut join_of_seven = Vec::new();
        let shown = move |hop: Hop, mut message: Vec<u8>| {
            if hop.step == 1 && hop.from_party && hop.party + 1 == 7 {
                join_of_seven = message.clone();
            }
            if hop.step == DEAL && !hop.from_party && hop.party + 1 == 2 {
                let key = |i: usize| &join_of_seven[KEM_LEN * (i - 1)..KEM_LEN * i];
                let at = message.windows(KEM_LEN).position(|part| part == key(2)).unwrap();
                message[at..at + KEM_LEN].copy_from_slice(key(dealer));
            }
            message
        };
        outcome(&c, &small(&c), shown).unwrap().refused
    };
    assert_eq!(refusal(2), []);
    assert_eq!(refusal(1), [(2, Abort::Signature)]);
    assert_eq!(refusal(3), [(2, Abort::Signature)]);
}

#[test]
fn each_lot_serves_once_and_each_nonce_has_distinct_dealers() {
    let c = committee(10, Seeds::Fixed("ten"));
    let (g, shape, passing) = (group(&c), shape(40, 20, 5, 3), [9, 2, 5, 1, 7, 10, 3]);
    let sorted = lot::sort_all(&g, &shape, &[3; 64], &passing);
    let mut seen = std::collections::BTreeSet::new();
    for v in 0..shape.nonces(&g, passing.len()) {
        let lots: Vec<_> = (0..4).map(|j| lot::place(&g, &sorted, &passing, v, j)).collect();
        assert_eq!(lots.iter().map(|x| x.0).collect::<std::collections::BTreeSet<_>>().len(), 4);
        assert!(lots.iter().all(|x| seen.insert(*x) && !sorted[x.0 as usize - 1].spare.contains(&x.1)));
    }
    assert_eq!(seen.len(), 4 * 28);
}

#[test]
fn a_shape_needs_a_note_and_the_attempt_enters_the_session() {
    let (g, good) = (group(&seven()), shape(7, 4, 2, 1));
    assert_eq!(good.fits(&g), Ok(()));
    assert_eq!(Shape { note: Vec::new(), ..good.clone() }.fits(&g), Err(Abort::Malformed));
    assert_eq!(Shape { note: vec![1; 256], ..good.clone() }.fits(&g), Err(Abort::Malformed));
    assert_eq!(Shape { note: vec![1; 255], ..good.clone() }.fits(&g), Ok(()));
    assert_ne!(Shape { attempt: 1, ..good.clone() }.encode(), good.encode());
    let terms = |note: &[u8]| Shape { note: note.to_vec(), ..good.clone() }.terms(vec![0; 2 * 1952]).encode();
    assert!(
        Terms::decode(&g.setting, &terms(b"x"), 0).is_ok()
            && Terms::decode(&g.setting, &terms(b""), 0).is_err()
    );
}

#[test]
fn a_relay_cannot_move_all_columns_of_a_party() {
    let c = seven();
    let (run, name) = (small(&c), group(&c).name());
    let (shape, mut sid) = (run.shape.encode(), [0; 64]);
    let tamper = move |hop: Hop, m: Vec<u8>| match (hop.step, hop.from_party, hop.party) {
        (1, false, _) => {
            sid = label::session(&name, &m, &shape);
            m
        }
        (VOUCH, false, 6) => {
            let mut parts = split(&m, 8);
            for l in 1..7 {
                let (end, mut guess) = (parts[l].len() - 32, [0; 98]);
                guess[..66].copy_from_slice(&label::pair(&sid, l as u8, 7));
                parts[l].truncate(end);
                bump(&mut parts[l], 7 * VIEW, 0, 1);
                let stamp = label::stamp(&guess, &parts[l]);
                parts[l].extend(stamp);
            }
            join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>())
        }
        _ => m,
    };
    assert_eq!(outcome(&c, &run, tamper).unwrap().refused, [(7, Abort::Columns)]);
}

#[test]
fn one_seed_gives_another_dealing_under_another_request() {
    let draw = |request: &[u8]| label::dealer(&[1; 64], &[2; 32], &[3; 64], request, 32, 4);
    assert!(draw(b"a") == draw(b"a") && draw(b"a").0 != draw(b"b").0 && draw(b"a").1 != draw(b"b").1);
}

#[test]
fn results_in_another_order_name_nobody() {
    let (found, asked) = moved_slots(1, Some(("order", &group(&seven()))));
    assert_eq!((found, asked, NAMED.take()), (Err(Fault::Request), vec![5, 6], vec![]));
}

#[test]
fn the_coordinator_refuses_another_group() {
    let c = seven();
    let members = || group(&c).members;
    let others = [
        Group::new(&c.setting, members(), &DOMAIN.map(|b| b ^ 1)),
        group(&committee(7, Seeds::Fixed("others"))),
        group(&committee(10, Seeds::Fixed("larger"))),
        Group::new(&Setting::new(4).unwrap(), members(), &DOMAIN),
    ];
    for other in &others {
        let with = |call| outcome(&c, &Run { slip: Some((call, other)), ..small(&c) }, untouched);
        for call in ["count", "spares", "examine", "plan", "open", "close"] {
            assert_eq!((with(call), NAMED.take()), (Err(Fault::Request), vec![]), "{call}");
        }
        for call in ["take", "fits"] {
            assert_eq!((with(call), NAMED.take()), (Err(Fault::TooFew), vec![]), "{call}");
        }
        assert_eq!(with("entry").unwrap().views, (0, 0));
        let forge = |forge: &Forge, deal: &mut Deal| {
            if forge.i == 1 {
                forge.shift(deal, 5, 0, 1);
                forge.reseal(deal);
            }
        };
        let run = Run { forge: &forge, slip: Some(("judge", other)), ..small(&c) };
        assert_eq!(prepare(&mut Meter::new(7), &c, &run).map_or(7, |made| made.counted.len()), 7);
        assert!(NAMED.take().is_empty());
        let _ = moved_slots(1, Some(("settle", other)));
        assert!(NAMED.take().is_empty());
    }
}

#[test]
fn a_group_needs_the_setting_of_its_members() {
    let c = seven();
    let small = Group::new(&Setting::new(4).unwrap(), group(&c).members, &DOMAIN);
    assert_eq!(shape(4, 4, 2, 1).fits(&small), Err(Abort::Malformed));
    assert_eq!(shape(4, 4, 2, 1).fits(&group(&c)), Ok(()));
    let run = Run { slip: Some(("echo", &small)), ..self::small(&c) };
    assert!(prepare(&mut Meter::new(7), &c, &run).is_err());
    assert_eq!(REFUSALS.take(), (1..=7).map(|i| (i, Abort::Session)).collect::<Vec<_>>());
}

#[test]
fn a_party_refuses_long_lives() {
    let c = seven();
    let (g, shape) = (group(&c), shape(7, 4, 2, 1));
    for (more, joins) in [(0, true), (1, false), (64, false)] {
        let (greeted, life) = hello(&g, 1, &[1; 64], &[2; 32]).unwrap();
        let lives = [life, vec![0; 64 * 6 + more]].concat();
        assert_eq!(greeted.join(&g, &shape, &lives, &[3; 64], &[2; 32]).is_ok(), joins);
    }
}

#[test]
fn a_result_of_another_attempt_names_nobody() {
    let c = seven();
    let g = group(&c);
    let first = Run { slip: Some(("keep", &g)), ..small(&c) };
    for (attempt, found) in [(1, Err(Fault::Request)), (0, Ok(vec![]))] {
        assert!(outcome(&c, &first, untouched).is_ok());
        let mut second = Run { slip: Some(("stale", &g)), ..small(&c) };
        second.shape.attempt = attempt;
        assert_eq!((outcome(&c, &second, untouched).map(|o| o.named), NAMED.take()), (found, vec![]));
    }
    // Dealer 1 is caught in the first attempt and honest in the second.
    let at = first.shape.openings_at(&g);
    let cheat = |_: &Group, i: usize, d: &mut Dealing| {
        (0..4).for_each(|a| d.low[0][at + SEED * a] = add(d.low[0][at + SEED * a], u32::from(i == 1)))
    };
    assert_eq!(outcome(&c, &Run { cheat: &cheat, ..first }, untouched).unwrap().named, [1]);
    let mut second = Run { slip: Some(("stale", &g)), ..small(&c) };
    second.shape.attempt = 1;
    let found = outcome(&c, &second, untouched).map(|o| o.named);
    assert_eq!((found, NAMED.take()), (Err(Fault::Request), vec![]));
}

/// The coordinator after the joins, with two dealings of each party on its request, from two seeds.
fn two_dealings(c: &Committee, g: &Group, shape: &Shape) -> (Checking, Vec<[(Dealt, Deal); 2]>) {
    let seed = |round, i| c.seeds.get::<64>("prepare", i, round);
    let lasting = |i| c.seeds.get::<32>("lasting", i, 0);
    let greet = |i| hello(g, i, &seed(1, i), &lasting(i)).unwrap();
    let listed = lives(g, &Vec::from_iter(c.all().into_iter().map(|i| greet(i).1)));
    let join = |i| greet(i).0.join(g, shape, &listed, &seed(2, i), &lasting(i)).unwrap();
    let signed = |i| [join(i).1, c.sign(i, &join(i).2)].concat();
    let (checking, requests) =
        Checking::new(g, shape, &listed, &Vec::from_iter(c.all().into_iter().map(signed))).unwrap();
    let deal = |i: usize, round| join(i).0.deal(g, &requests[i - 1], &seed(round, i), &lasting(i)).unwrap();
    (checking, c.all().into_iter().map(|i| [deal(i, 3), deal(i, 33)]).collect())
}

#[test]
fn a_dealer_that_was_left_out_is_not_taken_again() {
    let c = seven();
    let (g, shape) = (group(&c), shape(2, 2, 1, 1));
    let (mut checking, deals) = two_dealings(&c, &g, &shape);
    let take = |checking: &mut Checking, i: usize, k: usize| {
        checking.take(&g, i, &deals[i - 1][k].1.front, &deals[i - 1][k].1.back)
    };
    // Either dealing passes as the first one, and a string that fails bars nobody.
    assert!(take(&mut checking, 1, 0) && !take(&mut checking, 1, 1) && take(&mut checking, 2, 1));
    assert!(!checking.take(&g, 3, &deals[3][0].1.front, &deals[3][0].1.back) && take(&mut checking, 3, 0));
    checking.leave_out(1);
    assert!(!take(&mut checking, 1, 1) && !take(&mut checking, 1, 0) && checking.front(1).is_empty());
    checking.leave_out(7);
    assert!(!take(&mut checking, 7, 0) && take(&mut checking, 6, 0));
    // A complaint of a dealer whose dealing has not come names nobody and bars nobody.
    let mut early = vec![GOOD; 7];
    early[3] = COMPLAINT;
    early.resize(7 + 64 + shape.parcel_len(&g, 4, 5), 0);
    checking.judge(&g, 5, &early);
    assert!(checking.named.is_empty() && take(&mut checking, 4, 0) && take(&mut checking, 5, 0));
    assert_eq!(checking.count(&g, &[0; 32]).unwrap().0.dealers(), [2, 3, 4, 5, 6]);
}

/// Dealer 1 gives party 5 a false root. After the conviction it offers its other dealing, and the complaint comes again.
#[test]
fn a_second_dealing_of_a_convicted_dealer_names_no_complainer() {
    let c = seven();
    let (g, shape) = (group(&c), shape(2, 2, 1, 1));
    let (mut checking, mut deals) = two_dealings(&c, &g, &shape);
    let seed = c.seeds.get("prepare", 1, 1);
    let once = label::once_seed(&seed, &c.seeds.get("lasting", 1, 0), g.name()[32..].try_into().unwrap(), 1);
    let once = Identity::from_seed(mldsa::Set::MlDsa87, &once).unwrap();
    let [(_, first), (_, second)] = deals.remove(0);
    let [(mut five, _), _] = deals.remove(3);
    let greet = |i| hello(&g, i, &c.seeds.get("prepare", i, 1), &c.seeds.get("lasting", i, 0)).unwrap().1;
    let sid =
        label::session(&g.name(), &Vec::from_iter(c.all().into_iter().flat_map(greet)), &shape.encode());
    let mut header = first.front[..g.header_len()].to_vec();
    header[g.roots_at() + LEAF_LEN * 4] ^= 1;
    let seal = once.sign(&deal::DEAL, &label::header(&sid, 1, &header), &[0; 32]).unwrap();
    let front = [&header, once.public_key(), &seal, &first.front[g.header_len() + SEAL_LEN..]].concat();
    assert!(checking.take(&g, 1, &front, &first.back));
    assert_eq!(five.take(&g, 1, &front, &first.parcels[4]), Ok(COMPLAINT));
    let reply = five.check().1;
    checking.judge(&g, 5, &reply);
    let again = checking.take(&g, 1, &second.front, &second.back);
    checking.judge(&g, 5, &reply);
    assert_eq!((again, checking.named), (false, vec![1]));
}

/// Parties 6 and 7 give false sums for dealer 1, and the host asks each party to show for all dealers. It gives the
/// parties named when the silent ones send nothing in round 6.
fn asked_of_all(silent: &'static [usize]) -> Vec<u8> {
    let c = seven();
    let g = group(&c);
    let run = Run { slip: Some(("ask", &g)), ..small(&c) };
    let (count, at) = (7 * (run.shape.opened() + SPOT_TESTS), 7 * run.shape.opened());
    let mut sums = on_part(SPARES, true, &[6, 7], 8, move |l, m| {
        (0..3).for_each(|j| bump(&mut m[0], count, at + SPOT_TESTS * j, l as u32))
    });
    let mut mute = on_part(SPARES, true, silent, 8, |_, m| m[0].clear());
    let _ = outcome(&c, &run, move |hop, m| mute(hop, sums(hop, m)));
    let mut named = NAMED.take();
    named.sort();
    named
}

#[test]
fn a_showing_names_no_dealer_on_fewer_than_2f_fitting_senders() {
    assert_eq!(asked_of_all(&[]), [6, 7]);
    assert_eq!(asked_of_all(&[4, 5]), [6, 7]);
    // Four fitting senders of six suffice.
    let (found, asked) = moved_beside(1, None, 2);
    assert_eq!((found.unwrap().named, asked), (vec![1], vec![5, 6]));
}

/// Of ten parties three send no sums, and three move theirs onto a polynomial through those of parties 1 and 2. So five
/// senders fit, one less than 2f, and the showings of the honest parties 3 and 4 stand. Only the liars are named.
#[test]
fn one_fitting_sender_less_than_2f_names_no_dealer() {
    let c = committee(10, Seeds::Fixed("ten"));
    let g = group(&c);
    let look = |_: &Group, stage: Stage| {
        if let Stage::Examined(judging, examined) = stage {
            assert!((1..=10).all(|l| judging.disputes(examined, l).is_empty()));
        }
    };
    let run = Run { slip: Some(("ask", &g)), look: &look, ..small(&c) };
    let (count, at) = (10 * (run.shape.opened() + SPOT_TESTS), 10 * run.shape.opened());
    let delta = |l: u32| (0..3).map(|s| Q - 1 - s).chain([1, 2]).fold(1, |z, x| mul(z, sub(l, x)));
    let mut sums =
        on_part(SPARES, true, &[8, 9, 10], 11, move |l, m| bump(&mut m[0], count, at, delta(l as u32)));
    let mut mute = on_part(SPARES, true, &[5, 6, 7], 11, |_, m| m[0].clear());
    let found = outcome(&c, &run, move |hop, m| mute(hop, sums(hop, m))).unwrap();
    assert_eq!((found.named, found.counted), (vec![8, 9, 10], 10));
}

/// The cheaters keep body, digest, seed and opening of all lots true and move one slot of each, so that their points lie
/// on a polynomial of degree e and all sums are true. It gives the parties named and those that had to show.
fn moved_slot(
    n: usize,
    cheaters: &'static [usize],
    by: u32,
    slip: Option<(&'static str, &Group)>,
    mut tamper: impl FnMut(Hop, Vec<u8>) -> Vec<u8> + 'static,
) -> (Vec<u8>, Vec<usize>) {
    let c = committee(n, Seeds::Fixed("slot"));
    let cheat = |g: &Group, i: usize, d: &mut Dealing| {
        let lots = (d.high[0].len() - 10) / g.width() * usize::from(cheaters.contains(&i));
        (0..lots).for_each(|a| d.high[0][g.width() * a] = add(d.high[0][g.width() * a], by));
    };
    let asked = Rc::new(RefCell::new(Vec::new()));
    let log = asked.clone();
    let _ = outcome(&c, &Run { cheat: &cheat, slip, ..small(&c) }, move |hop, m| {
        if (hop.step, hop.from_party) == (SHOW, false) {
            log.borrow_mut().push(hop.party + 1);
        }
        tamper(hop, m)
    });
    let mut named = NAMED.take();
    named.sort();
    (named, asked.take())
}

#[test]
fn a_moved_slot_is_exposed_by_the_showings_of_all_senders() {
    for (n, cheaters) in [(4, &[2][..]), (7, &[1, 7]), (10, &[3, 4, 9])] {
        let (all, named) = (Vec::from_iter(1..=n), Vec::from_iter(cheaters.iter().map(|&i| i as u8)));
        assert_eq!(moved_slot(n, cheaters, 1, None, untouched), (named, all));
        assert_eq!(moved_slot(n, cheaters, 0, None, untouched), (vec![], vec![]));
    }
    // More than f short dealers hold an honest one, so nobody is asked.
    assert_eq!(moved_slot(7, &[1, 2, 3], 1, None, untouched), (vec![], vec![]));
    let other = group(&committee(7, Seeds::Fixed("others")));
    assert_eq!(moved_slot(7, &[1, 7], 1, Some(("expose", &other)), untouched).0, []);
}

#[test]
fn more_than_f_showings_must_stand_and_accomplices_do_not_save_the_dealer() {
    let mute = |parties: &'static [usize]| on_part(SHOW, true, parties, 0, |_, m| m[0].clear());
    assert_eq!(moved_slot(7, &[1, 2], 1, None, mute(&[1, 2, 3, 4])).0, [1, 2]);
    assert_eq!(moved_slot(7, &[1], 1, None, mute(&[1, 2, 3, 4, 5])).0, []);
    // An accomplice shows other points, or a string of another length.
    let other = on_part(SHOW, true, &[7], 0, |_, m| *m[0].last_mut().unwrap() ^= 1);
    assert_eq!(moved_slot(7, &[1], 1, None, other).0, [1, 7]);
    let long = on_part(SHOW, true, &[7], 0, |_, m| m[0].truncate(100));
    assert_eq!(moved_slot(7, &[1], 1, None, long).0, [1]);
}

/// Two parties give false sums for two dealers while two honest replies are missing, so both dealers are short.
#[test]
fn liars_that_make_honest_dealers_short_name_none_of_them() {
    let c = seven();
    let run = small(&c);
    let (count, at) = (7 * (run.shape.opened() + SPOT_TESTS), 7 * run.shape.opened());
    for (liars, silent, place) in [(&[6, 7], &[4, 5], 0), (&[1, 2], &[3, 4], 5)] {
        for withheld in [false, true] {
            let mut sums = on_part(SPARES, true, liars, 8, move |l, m| {
                (place..place + 2).for_each(|j| bump(&mut m[0], count, at + SPOT_TESTS * j, l as u32))
            });
            let mut mute = on_part(SPARES, true, silent, 8, |_, m| m[0].clear());
            let mut hide = on_part(SHOW, true, if withheld { liars } else { &[] }, 0, |_, m| m[0].clear());
            let found = outcome(&c, &run, move |hop, m| hide(hop, mute(hop, sums(hop, m)))).unwrap();
            assert_eq!(found.named, Vec::from_iter(liars.iter().filter(|_| !withheld).map(|&l| l as u8)));
        }
    }
}

/// Strings of another length are not heard, and short lists nobody under another group or on results out of order.
#[test]
fn the_calls_on_short_dealers_refuse_what_does_not_fit() {
    let c = seven();
    let other = group(&committee(7, Seeds::Fixed("others")));
    let cheat = |g: &Group, i: usize, d: &mut Dealing| {
        let lots = small(&c).shape.lots(g) * usize::from(i == 1);
        (0..lots).for_each(|a| d.high[0][g.width() * a] = add(d.high[0][g.width() * a], 1));
    };
    let look = |g: &Group, stage: Stage| {
        if let Stage::Examined(judging, examined) = stage {
            let each = small(&c).shape.showing_len(g);
            judging.expose(g, 0, &vec![vec![0; each + 1]; 7]);
            judging.expose(g, 0, &vec![vec![0; each - 1]; 7]);
            assert_eq!((judging.short(g, examined), judging.short(&other, examined)), (vec![1], vec![]));
            assert!(judging.short(g, &examined[..6]).is_empty());
            examined.swap(0, 1);
            assert!(judging.short(g, examined).is_empty());
            examined.swap(0, 1);
        }
    };
    assert_eq!(outcome(&c, &Run { cheat: &cheat, look: &look, ..small(&c) }, untouched).unwrap().named, [1]);
}

/// A dealer that its spares convict is named already, so nobody shows for it.
#[test]
fn a_caught_dealer_is_not_short() {
    let c = seven();
    let cheat = |g: &Group, i: usize, d: &mut Dealing| {
        let shape = small(&c).shape;
        for a in (0..shape.lots(g)).filter(|_| i == 1) {
            d.high[0][g.width() * a] = add(d.high[0][g.width() * a], 1);
            d.back[shape.body_at(g, a)] ^= 1;
        }
    };
    let look = |g: &Group, stage: Stage| {
        if let Stage::Examined(judging, examined) = stage {
            assert!(judging.short(g, examined).is_empty());
        }
    };
    assert_eq!(outcome(&c, &Run { cheat: &cheat, look: &look, ..small(&c) }, untouched).unwrap().named, [1]);
}

/// With a party absent, the place of a dealer differs from its number.
#[test]
fn a_moved_slot_is_exposed_beside_an_absent_party() {
    let c = seven();
    for (absent, cheater) in [(2, 5), (1, 3), (1, 7)] {
        let cheat = |g: &Group, i: usize, d: &mut Dealing| {
            let lots = small(&c).shape.lots(g) * usize::from(i == cheater);
            (0..lots).for_each(|a| d.high[0][g.width() * a] = add(d.high[0][g.width() * a], 1));
        };
        let present = Vec::from_iter((1..=7).filter(|&i| i != absent));
        let found = outcome(&c, &Run { present, cheat: &cheat, ..small(&c) }, untouched).unwrap();
        assert_eq!(found.named, [cheater as u8]);
    }
}
