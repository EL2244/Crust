//! Freshet beside f corrupt parties, a corrupt coordinator and one event at an honest party during the preparation.
//! Honest parties run the calls of the crate, and so do the cheaters, which show the thief all that they hold. The
//! thief reads the links, and the heap or the seeds that a play names. Sessions have one to nine views and few spares.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/memory.rs"]
mod memory;
#[path = "shared/reads_prepare.rs"]
mod prepare;
#[path = "shared/reads_slots.rs"]
mod short;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::{divided, signs};
use attacks_varve_freshet::outcome;
use common::lie::{Votes, column_at, encoded, first_votes, in_clear, order, record_at, row_of, second_votes};
use common::{Committee, FIRST, Session, committee, message, notarize, open};
use freshet::holding::carry;
use freshet::lock::value_at;
use freshet::prepare::shape::{SEED, SPOT_TESTS, VIEW};
use freshet::prepare::{deal, label};
use harness::seed::Seeds;
use mldsa::ring::add_assign;
use mldsa::{Poly, Q, Set};
use nilas::certificate::Identity;
use prepare::*;
use quorum_lock::field::{Elem, decode, mul_add};
use range_keys::share::sub_values;
use range_keys::wire::seed_bytes;
use short::best_set;
use std::any::Any;
use std::cell::RefCell;
use std::collections::BTreeMap;
use support::shape;

type Heap = Vec<Vec<u8>>;
const VICTIM: usize = 1;
const SIZES: [usize; 3] = [4, 7, 13];

/// The last f parties.
fn cheaters(c: &Committee) -> Vec<usize> {
    c.all()[c.setting.t..].to_vec()
}

/// The blocks that hold this many values below q, not all zero.
fn vectors(heap: &Heap, len: usize) -> Vec<Vec<u32>> {
    let values =
        |block: &Vec<u8>| block.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b)).collect::<Vec<_>>();
    let fit = |v: &Vec<u32>| v.iter().all(|&x| x < Q) && v.iter().any(|&x| x != 0);
    heap.iter().filter(|block| block.len() == 4 * len).map(values).filter(fit).collect()
}

/// The points of the victim in the dealing of i that a list of 64-byte seeds on its heap unseals.
fn unsealed(wire: &Wire, heap: &Heap, i: usize) -> Vec<Vec<u32>> {
    let lists = heap.iter().filter(|block| i != VICTIM && block.len() == 64 * wire.g.setting.n);
    lists.filter_map(|list| Some(wire.parcel(i, VICTIM, &list.as_chunks().0[i - 1])?.low)).collect()
}

/// The dealings that the heap of the victim opens, by its points or by the seeds of its keys.
fn opened_by(wire: &Wire, heap: &Heap) -> BTreeMap<usize, Vec<u32>> {
    let points = vectors(heap, wire.shape.low(&wire.g));
    wire.zeros(VICTIM, |i| [points.clone(), unsealed(wire, heap, i)].concat())
}

/// The f cheaters and the first other dealer of the list, rising.
fn makers(wire: &Wire, from: &[usize]) -> Vec<usize> {
    let other = from.iter().find(|i| !wire.corrupt.contains(i)).unwrap();
    from.iter().copied().filter(|i| wire.corrupt.contains(i) || i == other).collect()
}

fn forges(s: &Session, s1: &[Poly; 5]) -> bool {
    signs(&s.carded, s1, &message(FIRST, b"a block with no vote"))
}

/// One read of the victim's heap after its reply in a round, or none at 0. Up to round 2 the thief puts a dealing of
/// its own in the place of the victim's, under the one-time key that it found, or else under another one. After round
/// 8 the heap holds what goes into the holding, which reads_disks.rs and reads_signatures.rs read.
fn read_after(n: usize, when: usize) -> String {
    let c = committee(n, Seeds::Fixed("rounds"));
    let heap = RefCell::new(Heap::new());
    let mut after = |round| {
        if round == when {
            heap.replace(memory::read(VICTIM as u16));
        }
    };
    let (mut wire, p) = start(&c, shape(4, 4, 2, 1), &cheaters(&c), &mut after);
    let life = |seed: &[u8; 32]| label::key(Identity::from_seed(Set::MlDsa87, seed).unwrap().public_key());
    let once = memory::keys(&heap.borrow()).into_iter().find(|seed| life(seed) == wire.lives[..64]);
    if when < 3 {
        wire.deal_as(VICTIM, &once.unwrap_or([9; 32]));
    }
    let (p, counted) = wire.check(p);
    after(4);
    let (p, decision, tags) = wire.echo(p, 1, &counted);
    after(5);
    let (p, sent) = wire.spares(p, &tags);
    after(6);
    // The coordinator passes only dealers whose lots the thief knows, if these are enough.
    let mut passing: Vec<usize> = counted.iter().map(|&i| i.into()).collect();
    let known = opened_by(&wire, &heap.borrow());
    if passing.iter().filter(|i| known.contains_key(i)).count() > c.setting.f {
        passing.retain(|i| known.contains_key(i));
    }
    let (p, plan, tags) = wire.plan(p, &decision, &makers(&wire, &passing), &passing);
    after(7);
    let (p, opened) = wire.open(p, &tags);
    after(8);
    let s = wire.vouch(p, (&decision, &plan), &sent, &opened).unwrap();
    let mut known = opened_by(&wire, &heap.borrow());
    known.retain(|i, _| counted.contains(&(*i as u8)));
    let right = |&v: &usize| {
        let claim = wire.nonce(&decision, &plan, &known, s.table.nonce(v) as usize);
        claim == truth(&s, &c.all()[1..], |h| nonce_share(&s.table, h, v))
    };
    let (views, gain) = (served(&s.table), forges(&s, &wire.key(&decision, &plan, &known)));
    let nonces = views.iter().filter(|v| right(v)).count();
    memory::release();
    let seeds = !unsealed(&wire, &heap.borrow(), VICTIM + 1).is_empty();
    let found = format!("one-time key {}, KEM seeds {seeds}", once.is_some());
    let found = format!("{found}, {} of {} dealings open", known.len(), counted.len());
    let when = if when == 0 { "no read".into() } else { format!("read after round {when}") };
    format!("N = {n}, {when}: {found}, {nonces} of {} nonces, a forgery passes: {gain}", views.len())
}

#[test]
fn one_read_in_the_preparation() {
    let got: Vec<_> = SIZES.into_iter().flat_map(|n| (0..9).map(move |when| read_after(n, when))).collect();
    outcome("freshet-read-in-rounds", &got);
}

/// The coordinator sends the victim nothing after a round. Its host keeps the state or drops it. The others end the
/// session, and then the heap of the victim is read.
fn left_out<'a>(
    c: &'a Committee,
    corrupt: &[usize],
    last: usize,
    keep: bool,
) -> (Wire<'a>, Decision, Planned, Session, Heap) {
    let mut kept: Option<Box<dyn Any>> = None;
    let mut stop = |round, state: &mut dyn FnMut() -> Box<dyn Any>| {
        if round == last {
            kept = keep.then_some(state());
        }
    };
    let (wire, mut p) = start(c, shape(2, 2, 2, 1), corrupt, &mut |_| ());
    stop(3, &mut || Box::new(p[VICTIM - 1].take()));
    let (mut p, counted) = wire.check(p);
    stop(4, &mut || Box::new(p[VICTIM - 1].take()));
    let (p, decision, tags) = wire.echo(p, 1, &counted);
    let (mut p, sent) = wire.spares(p, &tags);
    stop(6, &mut || Box::new(p[VICTIM - 1].take()));
    let (mut p, plan, tags) = wire.plan(p, &decision, &makers(&wire, &c.all()[1..]), &c.all());
    stop(7, &mut || Box::new(p[VICTIM - 1].take()));
    let (p, opened) = wire.open(p, &tags);
    let s = wire.vouch(p, (&decision, &plan), &sent, &opened).unwrap();
    (wire, decision, plan, s, memory::read(VICTIM as u16))
}

#[test]
fn a_party_that_is_left_out() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n, Seeds::Fixed("left out"));
        for (last, keep) in [3, 4, 6, 7].into_iter().flat_map(|last| [(last, true), (last, false)]) {
            let (wire, decision, plan, s, heap) = left_out(&c, &cheaters(&c), last, keep);
            let gain = forges(&s, &wire.key(&decision, &plan, &opened_by(&wire, &heap)));
            let how = if keep { "kept" } else { "dropped" };
            got.push(format!("N = {n}, left out after round {last}, state {how}: a forgery passes: {gain}"));
            memory::release();
        }
    }
    outcome("freshet-left-out", &got);
}

/// The four rows of the victim in the first view, if its heap holds f + 1 vectors that meet the columns of the cheaters.
fn rows_in(s: &Session, corrupt: &[usize], heap: &Heap) -> Option<Vec<Vec<Elem>>> {
    let st = &s.table.setting;
    let row =
        |by: &[Vec<u32>], k: usize| by.iter().map(|v| v[9 * k..9 * k + 9].try_into().unwrap()).collect();
    let column =
        |l: usize, k| decode(s.holdings[l - 1].bytes(), record_at(&s.table, 0) + column_at(st, k), 1);
    let meets = |rows: &Vec<Vec<Elem>>| {
        (0..4).all(|k| corrupt.iter().all(|&l| column(l, k) == Some(vec![value_at(&rows[k], l)])))
    };
    let blocks = vectors(heap, VIEW * s.table.terms.views);
    blocks.windows(st.f + 1).map(|by| (0..4).map(|k| row(by, k)).collect()).find(meets)
}

/// The polynomial at X = 0 through the rows in these votes and a row of the victim.
fn at_zero(s: &Session, lock: u8, votes: &Votes, read: Option<Vec<Elem>>) -> Vec<Elem> {
    let st = &s.table.setting;
    let rows = votes.iter().map(|(i, vote)| (*i as u32, row_of(st, lock, vote)));
    let (at, rows): (Vec<_>, Vec<_>) =
        read.map(|row| (VICTIM as u32, row)).into_iter().chain(rows).take(st.t).unzip();
    let power = |e: usize| carry(&rows.iter().map(|row| row[e]).collect::<Vec<_>>(), &st.weights(&at, 0));
    (0..=st.f).map(power).collect()
}

/// The victim, a party of the lock base, is left out after it dealt, and its host drops the state. The thief looks for
/// its rows, and counts the honest votes that open each lock. The fork needs N = 3f + 1, f of 3 or more, and the plain
/// nullify vote of the victim.
#[test]
fn rows_of_a_party_that_is_left_out() {
    let mut got = Vec::new();
    for n in [4, 7, 10, 11, 13, 14, 16] {
        let c = committee(n, Seeds::Fixed("rows"));
        let (st, f, m) = (&c.setting, c.setting.f, proposal(FIRST, FIRST - 1, b"a block"));
        let mut turn = best_set(st, &[], st.degree, &c.all()[1..]);
        turn.extend(c.all()[1..].iter().filter(|i| !turn.contains(i)).copied().collect::<Vec<_>>());
        let (_, _, _, mut s, heap) = left_out(&c, &turn[..f], 3, false);
        let rows = rows_in(&s, &turn[..f], &heap);
        memory::release();

        let dig = freshet::label::digest(&s.table.tab, &m);
        let alpha = freshet::label::multipliers(&dig);
        let mix = |r: &Vec<Vec<Elem>>, e: usize| {
            mul_add(&r[2][e], &alpha[1], &mul_add(&r[1][e], &alpha[0], &r[0][e]))
        };
        let mixed = rows.as_ref().map(|r| (0..=f).map(|e| mix(r, e)).collect::<Vec<_>>());
        let votes = first_votes(&mut s, &m, &turn);
        let notarization = notarize(&c, &mut s, &m, &turn, |_, _| ()).unwrap().0;
        let phi = &notarization[64..st.claim_len()];
        let opens = |k: &usize| encoded(&at_zero(&s, 0, &votes[..f + k].to_vec(), mixed.clone())) == phi;
        let first = (0..).find(opens).unwrap();

        let opened = open(&c, &m, &notarization);
        let mut votes = second_votes(&mut s, &m, &opened, &turn[..f]);
        let mut pads = None;
        for k in 0.. {
            let psi = at_zero(&s, 1, &votes, rows.as_ref().map(|r| r[3].clone()));
            let right = turn.iter().all(|&i| value_at(&psi, i) == second_key(&s.table, &s.holdings[i - 1]));
            let pads = *if right { pads.get_or_insert(k) } else { &k };
            if signed(&s, &m, &notarization, &order(&votes), &in_clear(st, &dig, &psi, &votes)).is_some() {
                let fork = rival(&c, &mut s, &turn[..f], &turn[f..f + k], &turn);
                let size = format!("N = {n}, N - 2f = {}, rows found: {}", n - 2 * f, rows.is_some());
                got.push(format!(
                    "{size}: honest votes until salt, pads, signature: {first}, {pads}, {k}; fork: {fork}"
                ));
                break;
            }
            votes.extend(second_votes(&mut s, &m, &opened, &turn[f + k..f + k + 1]));
        }
    }
    outcome("freshet-left-out-rows", &got);
}

/// The preparation has ended and all have erased. The host of the victim kept a fresh seed, and the thief reads it
/// with or without the lasting secret. It sums the key lots that open, or divides a public response less its nonce.
/// The coordinator lists the victim and the cheaters first, so that some nonces hold their lots alone.
#[test]
fn a_kept_seed_with_the_lasting_secret() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n, Seeds::Fixed("kept"));
        for maker in [VICTIM, VICTIM + 1] {
            let passing = [&[VICTIM], &cheaters(&c)[..], &c.all()[1..c.setting.t]].concat();
            let (wire, decision, plan, mut s) =
                with_makers(&c, shape(9, 9, 2, 1), &cheaters(&c), maker, &passing);
            let seen: Vec<_> = (0..8).map(|place| calm(&c, &mut s, place)).collect();
            let passes = |s1: &[Poly; 5]| signs(&s.carded, s1, &message(FIRST + 8, b"a block with no vote"));
            for (round, with) in [(2, true), (3, true), (2, false), (3, false), (0, true)] {
                let read = |at| if at == round { seed(&c, at, VICTIM) } else { [0; 64] };
                let secret = if with { lasting(&c, VICTIM) } else { [0; 32] };
                let key = |i: usize| label::kem_seed(&read(2), &secret, &wire.sid, VICTIM as u8, i as u8);
                let point =
                    |i| (i != VICTIM).then(|| wire.parcel(i, VICTIM, &key(i))).flatten().map(|p| p.low);
                let mut known = wire.zeros(VICTIM, |i| point(i).into_iter().collect());
                let count = deal::fresh_count(&wire.g, &wire.shape);
                let own =
                    label::dealer(&read(3), &secret, &wire.sid, &wire.invites[0], 32 * (n + 1), count).1;
                known.insert(VICTIM, own);
                let by_view = |(place, (challenge, z)): (usize, &(Poly, [Poly; 5]))| {
                    let mut rest = z.as_flattened().to_vec();
                    let y = wire.nonce(&decision, &plan, &known, s.table.nonce(place) as usize);
                    sub_values(&mut rest, y.as_flattened());
                    divided(&rest, challenge).is_some_and(|x| passes(x.as_chunks().0.try_into().unwrap()))
                };
                let lots = passes(&wire.key(&decision, &plan, &known));
                let views = seen.iter().enumerate().filter(|view| by_view(*view)).count();
                let what = if round == 0 { "no seed".into() } else { format!("seed of round {round}") };
                let gain = format!("a forgery by key lots: {lots}, by one signature: {views} of 8 views");
                got.push(format!("N = {n}, honest maker {maker}, {what}, lasting {with}: {gain}"));
            }
            memory::release();
        }
    }
    outcome("freshet-kept-seeds", &got);
}

/// Some honest processes run twice on the same seeds. The coordinator shows one deal to the cheaters and N - 2f honest
/// parties, and a deal under another salt to the cheaters, the other honest parties and the second processes. The play
/// runs rounds 1 to 4 twice for all, with equal messages, and drops the second states that the event does not grant.
#[test]
fn processes_that_run_twice() {
    let mut got = Vec::new();
    for n in [4, 5, 6, 7, 10] {
        let c = committee(n, Seeds::Fixed("twice"));
        let (f, t, corrupt) = (c.setting.f, c.setting.t, cheaters(&c));
        for twice in [n - 3 * f, n - 3 * f - 1] {
            let run = || {
                let (wire, p) = start(&c, shape(1, 1, 2, 3), &corrupt, &mut |_| ());
                let (p, counted) = wire.check(p);
                (wire, p, counted)
            };
            let ((wire, mut one, counted), (_, mut two, _)) = (run(), run());
            for i in 0..t {
                if i >= t - f {
                    two[i] = one[i].take();
                } else if i < t - f - twice {
                    two[i] = None;
                }
            }
            let (one, decision, tags) = wire.echo(one, 0, &counted);
            let kept = decision.sorted[VICTIM - 1].keys[0];
            let spare =
                |salt| wire.decide(salt, &counted).sorted[VICTIM - 1].spare.iter().position(|&a| a == kept);
            let (salt, place) = (1..).find_map(|salt| Some((salt, spare(salt)?))).unwrap();
            let (two, _, others) = wire.echo(two, salt, &counted);
            let shown: Vec<_> = wire.spares(two, &others).1.into_iter().map(|sent| sent.0).collect();
            let seeds = decoded(&wire.g, &shown, (wire.shape.opened() + SPOT_TESTS) * n);

            let (one, sent) = wire.spares(one, &tags);
            let (one, plan, tags) = wire.plan(one, &decision, &makers(&wire, &c.all()), &c.all());
            let (one, opened) = wire.open(one, &tags);
            let s = wire.vouch(one, (&decision, &plan), &sent, &opened).unwrap();
            let mut s1 = wire.key(&decision, &plan, &wire.own);
            if let Some(seeds) = &seeds {
                let part = wire.lot(VICTIM, kept, &seed_bytes(seeds, SEED * place));
                (0..5).for_each(|r| add_assign(&mut s1[r], &part[r]));
            }
            let (held, gain) = (seeds.is_some(), forges(&s, &s1));
            got.push(format!(
                "N = {n}, {twice} run twice: a second deal is held: {held}, a forgery passes: {gain}"
            ));
            memory::release();
        }
    }
    outcome("freshet-run-twice", &got);
}
