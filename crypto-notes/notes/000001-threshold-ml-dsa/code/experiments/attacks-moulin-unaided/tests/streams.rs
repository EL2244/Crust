//! Share conversion shows s1 - wm and 21 sums <cw_j, s1> + wb_j. If the wide masks wm and wb are neighbouring vectors
//! that share two of their four streams, wb_j is wm_(j+2) at 11 places, and the sum of the two values has no mask.
#[path = "../../../moulin/unaided/tests/common/mod.rs"]
mod common;

use attacks_moulin_unaided::{each, key, modulo, report, signs, solve};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::clear::{Key, Rng};
use moulin_core::field::Fp;
use moulin_core::gauss::{wide, widths::WIDE_MASK};
use moulin_core::hash::{g, hash_owned, spans_most};
use moulin_core::pack::{Vector, read_values};
use moulin_core::params::FIPS_SMALL;
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;
use std::cell::RefCell;
use std::rc::Rc;

const CONVERSIONS: usize = 120;

/// What one conversion shows: s1 - wm, the weights, and the 21 sums.
struct Shown(Vec<i128>, Vec<[u8; 1_280]>, Vec<i128>);

/// The outcome of the 11 equations of each conversion.
fn solved(pk: &[u8], shown: &[Shown]) -> String {
    let row = |Shown(dq, weights, sums): &Shown, j: usize| {
        let mut row = Vec::from_iter(weights[j].iter().map(|&w| modulo(w as i128 - 128)));
        row[j + 2] = modulo(row[j + 2] as i128 + 1);
        row.push(modulo(sums[j] + dq[j + 2]));
        row
    };
    let rows = shown.iter().flat_map(|x| (0..21).filter(|j| j % 4 < 2).map(move |j| row(x, j)));
    let (spare, (s1, wrong)) = (11 * shown.len() - 1_280, solve(rows.collect()).expect("full rank"));
    format!("{wrong} of {spare} spare equations fail, {}", key(signs(pk, &s1)))
}

/// Step 2 of the signing functionality in the clear, with both masks from the sampler of moulin-core.
#[test]
fn conversions_on_the_core() {
    let mut rng = Rng::new(1);
    let key = Key::new(&FIPS_SMALL, &mut rng);
    let one = |_| {
        let draws = rng.key();
        let (wm, wb) = (wide(&draws, "wide", 0, WIDE_MASK, 1_280), wide(&draws, "wide", 1, WIDE_MASK, 21));
        let weights = Vec::from_iter((0..21).map(|_| std::array::from_fn(|_| rng.bits(8) as u8)));
        let sum = |w: &[u8; 1_280]| {
            w.iter().zip(&key.s).map(|(&w, &s)| (w as i128 - 128) * s as i128).sum::<i128>()
        };
        let sums = weights.iter().zip(wb.iter()).map(|(w, b)| sum(w) + b).collect();
        Shown(key.s.iter().zip(wm.iter()).map(|(&s, m)| s as i128 - m).collect(), weights, sums)
    };
    let shown = Vec::from_iter((0..CONVERSIONS).map(one));
    let outcome = solved(key.public.bytes(), &shown);
    report(
        "120 conversions, wm and wb as vectors 0 and 1",
        &outcome,
        "40 of 40 spare equations fail, no key",
    );
}

/// Moves of one key among honest parties, on the plain engine. The adversary reads the replies to one old party, and
/// of these the nonces, the loading, the late seed and the 21 sums.
#[test]
fn conversions_in_moves() {
    let (mut crs, seeds) = (Crs::new(), Seeds::Fixed("streams"));
    let group = common::lucky(|n| common::keygen::<Plain>(&mut Meter::new(3), &mut crs, (2, 3), 0, seeds, n))
        .unwrap();
    let one = |n: usize| {
        let (mut meter, log) = (Meter::new(6), Rc::new(RefCell::new(Vec::new())));
        let keep = log.clone();
        meter.tamper(move |hop, message| {
            keep.borrow_mut().extend((hop.party == 0 && !hop.from_party).then(|| message.clone()));
            Some(message)
        });
        common::reshare::<Plain>(&mut meter, &mut Crs::new(), &group, &[1, 2], (2, 3), seeds, n as u64)
            .ok()?;
        let log: Vec<Vec<u8>> = log.take();
        let task = spans_most(&log[0], 8).unwrap().into_iter().map(|span| span.of(&log[0]));
        let sid = hash_owned("u/sid", &Vec::from_iter(task.chain(log[1].chunks(64)).map(<[u8]>::to_vec)));
        let at = log.iter().position(|r| r.len() == Vector::values(5_895 + 1_301).len()).unwrap();
        let (loaded, sums) = (read_values::<Fp>(&log[at]), read_values::<Fp>(&log[at + 4]));
        let weights = |j: u16| g("u/weights", &[&sid, &log[at + 1], &j.to_le_bytes()]).bytes();
        Some(Shown(
            (0..1_280).map(|k| (loaded[k] + loaded[5_895 + k]).centred() as i128).collect(),
            (0..21).map(weights).collect(),
            sums.iter().map(|x| x.centred() as i128).collect(),
        ))
    };
    // A move can end by chance, so eight more run, and the first 120 that pass serve.
    let shown = Vec::from_iter(each(CONVERSIONS + 8, one).into_iter().flatten().take(CONVERSIONS));
    let outcome = solved(group.key.public_key(), &shown);
    report("120 moves from 2 of 3, nobody corrupt", &outcome, "40 of 40 spare equations fail, no key");
}
