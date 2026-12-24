//! Second forms of the rules of the node, the application, the walk and the block.

use super::{Dice, Name, rules, same};
use crate::gather::{Attested, Checks, Course, course, keep_early};
use crate::rules::{Item, Members, Params, REST_TAG, State};
use crate::search::{Fate, Said, Search, fate};
use crate::wire::{self, Attestation};
use crate::{body, pool};
use bytes::Bytes;
use chain_core::{DIGEST, Digest, KEY, NONE, SIGNATURE, hash, header::Header, label, vote};
use chain_scheme::{Signature, VoteKey};
use commonware_utils::ordered::Map;
use std::collections::{BTreeMap, VecDeque};

pub fn open(params: &Params, state: &State<Name>, item: &Item<Name>) -> bool {
    if rules::clashes(state, params, item) || rules::repeats(state, params, item) {
        return false;
    }
    match item {
        Item::Post { index, .. } => matches!(state.posts.get(*index as usize), Some(None)),
        Item::Ready { position, .. } => {
            state.change.as_ref().is_some_and(|r| r.ready.get(*position as usize) == Some(&false))
        }
        Item::Change { change, .. } => rules::admits(state, params, change),
    }
}

fn fits(state: &State<Name>, from: &Name, scope: Digest, item: &Item<Name>) -> bool {
    let (term, change) = (&state.term, state.change.as_ref());
    match item {
        Item::Post { index, .. } => scope == term.domain && term.members.get(*index as usize) == Some(from),
        Item::Ready { position, .. } => change.is_some_and(|recorded| {
            scope == recorded.scope(&term.domain)
                && recorded.change.names.get(*position as usize) == Some(from)
        }),
        Item::Change { .. } => scope == term.domain,
    }
}

fn holds(pool: &[Item<Name>], item: &Item<Name>) -> bool {
    pool.iter().any(|held| match (held, item) {
        (Item::Post { index: a, .. }, Item::Post { index: b, .. }) => a == b,
        (Item::Ready { position: a, .. }, Item::Ready { position: b, .. }) => a == b,
        (Item::Change { change: a, .. }, Item::Change { change: b, .. }) => a.sequence >= b.sequence,
        _ => false,
    })
}

pub fn agree_on_scopes(params: &Params, state: &State<Name>, item: &Item<Name>, dice: &mut Dice) -> bool {
    let (domain, change) = (state.term.domain, state.change.as_ref());
    let scope = [domain, change.map_or(NONE, |r| r.scope(&domain)), NONE][dice.below(3)];
    let from = [0, dice.below(8) as u8];
    let within = scope == domain || change.is_some_and(|r| r.scope(&domain) == scope);
    let unmarked = change.and_then(|recorded| {
        let at = recorded.change.names.position(&from).filter(|at| !recorded.ready[*at])?;
        recorded.change.names.value(at)?.as_ref().map(|_| at)
    });
    let ending = dice.below(9) as u64;
    pool::fits(state, &from, &scope, item) == fits(state, &from, scope, item)
        && pool::in_scope(state, &scope) == within
        && pool::stays(params, state, &scope, item)
            == ((!matches!(item, Item::Change { .. }) || open(params, state, item)) && within)
        && pool::unmarked(state, &from) == unmarked
        && pool::near(params, state, ending) == (change.is_some() || state.due(params, ending))
}

pub fn agree_on_pools(
    params: &Params,
    state: &State<Name>,
    height: u64,
    waiting: &mut Vec<Item<Name>>,
    item: &Item<Name>,
) -> bool {
    let mut agree = pool::holds(waiting, item) == holds(waiting, item);
    let mut alt = waiting.clone();
    if matches!(item, Item::Change { .. }) {
        alt.retain(|held| !matches!(held, Item::Change { .. }));
    }
    alt.push(item.clone());
    pool::offer(waiting, item.clone());
    agree &= *waiting == alt;
    let (mut kept, mut unmarked) = (alt.clone(), alt.clone());
    pool::prune(&mut kept, params, state, false);
    pool::drop_marks(&mut unmarked);
    agree &= kept.iter().eq(alt.iter().filter(|held| open(params, state, held)))
        && unmarked.iter().eq(alt.iter().filter(|held| !matches!(held, Item::Ready { .. })));
    let (mut lib_state, mut alt_state, mut items) = (state.clone(), state.clone(), Vec::new());
    for held in alt {
        if items.len() < params.room(height) && rules::apply(&mut alt_state, params, &held) {
            items.push(held);
        }
    }
    agree &= pool::fill(params, &mut lib_state, height, waiting) == items && same(&lib_state, &alt_state);
    if waiting.len() > 5 {
        waiting.remove(0);
    }
    agree
}

fn alt_fate(asked: bool, lapsed: bool, known: bool, above: u64, floor: bool, said: Said) -> Fate {
    let timely = asked && !lapsed;
    match said {
        Said::Nothing(height) if timely && height == above => Fate::Fits,
        Said::Turn(height, block) if asked && height > above && !(floor && !block) => Fate::Fits,
        Said::Turn(_, block) if known && block => Fate::Held,
        Said::Turn(height, _) if known && height.saturating_sub(floor.into()) > above => Fate::Bare,
        Said::Nothing(height) if known && height == above => Fate::Noted,
        _ => Fate::Dropped,
    }
}

/// Counts the steps at which the two forms of the search differ. A late word waits this many rounds.
fn search(rounds: usize) -> usize {
    let (mut dice, mut differ) = (Dice(3), 0);
    for peers in 1..6 {
        let (mut lib, mut at, mut idle, mut answered) = (Search::new(peers), 0, 0, false);
        for _ in 0..2000 {
            differ += usize::from(lib.peer() != at % peers);
            if dice.once(9) {
                lib.restart();
                (idle, answered) = (0, false);
                continue;
            }
            let (said, late) = (dice.once(15), dice.once(3));
            answered |= said;
            (at, idle) = (at + 1, idle + 1);
            answered |= idle >= rounds * peers && late;
            differ += usize::from(lib.passed(said, late) != (idle >= peers && answered));
            differ += usize::from(lib.round() != (idle % peers == 0));
        }
    }
    differ
}

#[test]
fn the_walk_agrees_with_its_twin() {
    for (case, lapsed) in (0..8 * 3 * 9).flat_map(|case| [(case, false), (case, true)]) {
        let (asked, known, floor, above) = (case & 1 == 1, case & 2 == 2, case & 4 == 4, case / 8 % 3);
        let said = match case / 24 {
            height @ 0..2 => Said::Nothing(height),
            kind @ 2..8 => Said::Turn(kind / 2 - 1, kind % 2 == 0),
            _ => Said::Other,
        };
        let alt = alt_fate(asked, lapsed, known, above, floor, said);
        assert_eq!(fate(asked, lapsed, known, above, floor, said), alt);
    }
    assert_eq!(search(2), 0);
    assert!(search(3) > 0, "the control differs");
}

/// A check that compares the first byte of a signature with the height.
struct Toy;

impl Checks for Toy {
    fn passes(&self, index: u32, body: &[u8], signature: &[u8]) -> bool {
        index < 4 && signature[0] == body[8]
    }
}

fn heights(waiting: &VecDeque<Attestation>) -> Vec<(u64, u32)> {
    waiting.iter().map(|early| (early.height, early.index)).collect()
}

/// Counts the steps at which the two forms of gathering differ, and the headers that leave some attestations
/// waiting. The second form keeps this many early attestations.
fn gather(most: usize) -> (usize, usize) {
    let (mut dice, mut differ, mut left) = (Dice(5), 0, 0);
    let (mut lib, mut alt) = (VecDeque::new(), VecDeque::<Attestation>::new());
    for _ in 0..3000 {
        let header =
            Header { height: dice.below(9) as u64, parent: NONE, domain: NONE, next: NONE, body: NONE };
        let (digest, height) = (header.digest(), dice.below(30) as u64);
        let signature =
            Signature::new(vec![height as u8 ^ u8::from(dice.once(4)); SIGNATURE].into()).unwrap();
        let named = Header { height, ..header.clone() }.digest();
        let came = Attestation { height, digest: named, index: dice.below(5) as u32, signature };
        keep_early(&mut lib, came.clone());
        if alt.back().is_none_or(|last| last.height < came.height) {
            alt.push_back(came.clone());
        }
        if alt.len() > most {
            alt.pop_front();
        }
        differ += usize::from(heights(&lib) != heights(&alt));
        if dice.once(6) {
            let near = alt.get(dice.below(alt.len() + 1)).or(alt.back()).map_or(0, |early| early.height);
            let header = Header { height: near.saturating_sub(u64::from(dice.once(6))), ..header };
            let digest = if dice.once(5) { digest } else { header.digest() };
            let mut gather =
                Attested { header: header.clone(), digest, party: Toy, signatures: BTreeMap::new() };
            let mut signatures = BTreeMap::new();
            let mut add = |new: Attestation| {
                if new.digest != digest || signatures.contains_key(&new.index) {
                    return true;
                }
                let body = vote::attestation(header.height, &digest);
                let valid = Toy.passes(new.index, &body, new.signature.as_ref());
                if valid {
                    signatures.insert(new.index, new.signature);
                }
                valid
            };
            if dice.once(2) {
                differ += usize::from(gather.add(came.clone()) != add(came));
            }
            let mut blocked = false;
            while alt.front().is_some_and(|early| early.height <= header.height) {
                let early = alt.pop_front().unwrap();
                blocked |= early.height == header.height && !add(early);
            }
            differ += usize::from(gather.add_early(&mut lib) == blocked || heights(&lib) != heights(&alt));
            differ += usize::from(gather.signatures != signatures);
            left += usize::from(!alt.is_empty());
        }
        alt.clone_from(&lib);
    }
    (differ, left)
}

#[test]
fn gathering_agrees_with_its_twin() {
    let (differ, left) = gather(4);
    assert!(differ == 0 && left > 100, "{differ} {left}");
    assert!(gather(3).0 > 0, "the control differs");
    for (pending, tip, height) in (0..3).flat_map(|p| (0..3).map(move |tip| (p, tip, 1))) {
        let pending = [None, Some([1; 48]), Some([2; 48])][pending];
        let alt = match pending {
            Some(pending) if pending == [1; 48] => Course::Pass,
            None if height > tip => Course::Fetch,
            _ => Course::Halt,
        };
        assert_eq!(course(pending.as_ref(), tip, height, &[1; 48]), alt);
    }
}

fn constants(params: &Params) -> Vec<u8> {
    let bounds = [params.max_members, params.max_items, params.max_payload, params.extra];
    let flags = [(params.distinct, 0), (params.labelled, 1), (params.addressed, 34)];
    let options = flags.iter().fold(u64::from(params.form) << 2, |sum, (on, at)| sum | u64::from(*on) << at);
    let numbers = [params.length, params.refresh, params.quiet].into_iter().chain(bounds.map(|n| n as u64));
    numbers.chain([options]).flat_map(u64::to_be_bytes).collect()
}

fn next(params: &Params, named: Option<&Members<Name>>, extras: &[Bytes]) -> Option<Digest> {
    let count = named.filter(|_| params.extra > 0).map_or(0, |members| members.len());
    if extras.len() != count || extras.iter().any(|extra| extra.len() != params.extra) {
        return None;
    }
    match named {
        Some(members) => Some(rules::committee(params, members)?.digest()),
        None => Some(NONE),
    }
}

#[test]
fn the_fields_of_a_block_agree_with_their_twins() {
    let mut dice = Dice(9);
    // Committees that pass with and without extra bytes, or fail on their count, their length or the size alone.
    let (mut valid, mut scoped, mut named) = (0, 0, [0; 5]);
    for _ in 0..3000 {
        let mut small = || dice.below(6);
        let (length, refresh, quiet, extra) = (small() as u64, small() as u64, small() as u64, small() / 3);
        let (max_members, max_items, max_payload) = ([3, 4, 1024, 1025, 9, 9][small()], small(), small());
        let (distinct, labelled, form) = (small() < 2, small() < 3, [0, 1, 4, 9, u32::MAX, 2][small()]);
        let params = Params {
            length,
            refresh,
            quiet,
            extra,
            distinct,
            labelled,
            addressed: small() < 3,
            form,
            max_members,
            max_items,
            max_payload,
        };
        assert_eq!(params.valid(), rules::valid(&params));
        valid += usize::from(params.valid());
        let mut payload = [&[7; 32][..], &constants(&params)].concat();
        assert_eq!(body::launch(&params, &[7; 32]), params.valid().then(|| payload.clone()));
        let height = small() as u64 / 5;
        payload.truncate([96, 96, 96, 95, 32, 31][small()]);
        let starts = params.valid() && height == 0 && payload.get(32..) == Some(&constants(&params));
        assert_eq!(body::starts(&params, height, &payload), starts);
        let extras: Vec<Bytes> = (0..small()).map(|i| vec![i as u8 / 4; i % 3].into()).collect();
        let rest = hash::data(&[&[REST_TAG][..], b"items", b"named", &extras.concat(), &payload].concat());
        assert_eq!(body::rest(b"items", b"named", &extras, &payload), rest);
        assert_eq!(body::plain(&rest), hash::data(&[&[label::TAG][..], &rest].concat()));
        let apart = !params.distinct || (0..extras.len()).all(|at| !extras[..at].contains(&extras[at]));
        assert_eq!(body::apart(&params, &extras), apart);
        let keys: Vec<_> = (0..small()).map(|_| VoteKey::new([small() as u8; KEY])).collect();
        let spread = !params.addressed || (0..keys.len()).all(|at| !keys[..at].contains(&keys[at]));
        assert_eq!(body::spread(&params, &keys), spread);
        assert_eq!(body::next::<Name>(&params, None, &extras), extras.is_empty().then_some(NONE));
        let size = [3, 4, 4, 5, 9, 10][small()];
        let members = Map::from_iter_dedup((0..size).map(|i| ([0, i], VoteKey::new([i; KEY]))));
        let count = usize::from(size) * extra + [0, 0, 0, 0, 1, 2][small()];
        let (odd, length) = (small() + small(), [0, 2, extra][small() / 2]);
        let extras: Vec<Bytes> = (usize::from(small() == 0)..count)
            .map(|i| vec![i as u8; if i == odd { length } else { extra }].into())
            .collect();
        let alt = next(&params, Some(&members), &extras);
        assert_eq!(body::next(&params, Some(&members), &extras), alt);
        let faults = [
            extras.len() != members.len() * extra,
            extras.iter().any(|bytes| bytes.len() != extra),
            rules::committee(&params, &members).is_none(),
        ];
        named[extra] += usize::from(alt.is_some());
        (0..3).for_each(|i| named[2 + i] += usize::from((0..3).all(|j| faults[j] == (i == j))));
        let message: Vec<u8> = [small() as u8 / 4].into_iter().chain(1..46 + small() as u8).collect();
        assert_eq!(wire::scope(&message), message.get(1..1 + DIGEST).filter(|_| message[0] == 0));
        scoped += usize::from(wire::scope(&message).is_some());
    }
    assert!(valid > 100 && scoped > 100 && named.iter().all(|count| *count > 50), "{scoped} {named:?}");
}
