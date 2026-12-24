//! Small facts on coins, pads, commitments, keys and MAC sums, on which the independence of hidden values rests.
mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::lies::{bytes, watch};
use common::{STANDARD, batch, batch_on, keygen, lucky, reshare, sign};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::{F3, Fp, Fq, P, Q, Scalar};
use moulin_core::fips::{LEN_K, LEN_L, Matrix};
use moulin_core::hash::draws_into;
use moulin_core::hash::watch::{Call, calls};
use moulin_core::lift::phase;
use moulin_core::pack::read_values;
use moulin_core::params::{FIPS_SMALL, PARAM_SETS};
use moulin_mpc::coins::Coins;
use moulin_mpc::hash::Uniform;
use moulin_mpc::labels::Echo;
use moulin_mpc::mac::{Rows, check_share};
use moulin_mpc::parties::Parties;
use moulin_mpc::testing::{channels, tape};
use moulin_unaided::batch::lifting::hide_commitment;
use moulin_unaided::engine::{Engine, Plain};
use moulin_unaided::online::{AttemptRows, PACKED};
use moulin_unaided::placement::KEY_WITH_MACS;
use moulin_unaided::{Crs, Kind, Prepare, Prepared};

const SEEDS: Seeds = Seeds::Fixed("checks");

fn meter(n: usize) -> Meter {
    Meter::new(n).with_threaded_parties()
}

fn group(crs: &mut Crs, t: usize, n: usize) -> common::Group {
    lucky(|number| keygen::<Plain>(&mut meter(n), crs, (t, n), STANDARD, SEEDS, number)).unwrap()
}

/// How often each input of these calls was opened.
fn opened(all: &[Call], chosen: impl Fn(&Call) -> bool) -> Vec<usize> {
    let mut inputs = BTreeMap::<_, usize>::new();
    all.iter().filter(|call| chosen(call)).for_each(|call| *inputs.entry(call.input).or_default() += 1);
    inputs.into_values().collect()
}

#[test]
fn streams_serve_once_after_a_void_attempt() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 2);
    for number in 17..77 {
        let run = || batch::<Plain>(&mut meter(2), &mut crs, &group, &[1, 2], 32, SEEDS, number).unwrap();
        let (ready, all) = calls(|_| false, run);
        if (0..29).any(|a| !ready.coordinator.left().contains(&a)) {
            assert!(opened(&all, |call| call.label == "u/draw").iter().all(|&count| count == 1));
            return;
        }
    }
    panic!("no void attempt came");
}

#[test]
fn each_key_of_coins_follows_hk_st_and_sid() {
    let keys = |hk: u8, st: u8, sid: u8| {
        let mut coins = Coins::new(&[hk; 64], &[st; 64]);
        coins.derive(&[sid; 64]);
        let [mut dither, ..] = coins.dither(0, &[0; 64]).unwrap();
        let (mut early, mut check) = (coins.early(b"x", 0).unwrap(), coins.check(&[0; 64], b"").unwrap());
        [early.bytes::<32>(), dither.bytes(), check.bytes()]
    };
    let all = [keys(0, 0, 0), keys(1, 0, 0), keys(0, 1, 0), keys(0, 0, 1)].concat();
    assert_eq!(BTreeSet::from_iter(all).len(), 12);
}

#[test]
fn a_retry_on_one_message_takes_new_pads() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 2);
    let mut ready = batch::<Plain>(&mut meter(2), &mut crs, &group, &[1, 2], 4, SEEDS, 0).unwrap();
    let left = ready.coordinator.left();
    let twice = || left[..2].iter().for_each(|&a| drop(sign(&mut meter(2), &mut ready, &[a], b"m").unwrap()));
    assert_eq!(opened(&calls(|_| false, twice).1, |call| call.label == "u/online"), [2; 8]);
}

#[test]
fn each_form_of_the_check_sums_all_rows() {
    let count = 982;
    let (keys, masks) = (tape("k").uniform::<Fp>(3 * count), tape("m").uniform::<Fp>(3 * count));
    let returned = tape("r").uniform::<Fp>(3 * count).to_vec();
    let opening = || {
        let keys = Vec::from_iter((0..count).map(|r| F3::at(&keys, r)));
        let macs = (0..3 * count).map(|i| keys[i / 3].scale(masks[i])).collect();
        Rows::of(3, Fp::ONE, vec![Fp::ZERO; 3 * count], keys.clone(), masks.to_vec(), macs)
            .elements(&vec![F3::ZERO; count])
    };
    let due = |y: &[Fp]| {
        (0..count).fold(F3::ZERO, |x, r| x + F3::at(&keys, r) * (F3::at(&masks, r) - F3::at(y, r)))
    };
    let zero = due(&vec![Fp::ZERO; 3 * count]);
    assert!(opening().check(&returned) == due(&returned) && opening().check_zero() == zero);
    let both = check_share(vec![(opening(), returned.clone()), (opening(), Vec::new())]);
    assert!(F3(*both) == due(&returned) + zero);
}

#[test]
fn each_coefficient_takes_its_own_dither() {
    let zero = |rows: usize, width: usize| {
        let (values, keys) = (vec![Fp::ZERO; rows * width], vec![F3::ZERO; rows]);
        Rows::of(width, Fp::ZERO, values.clone(), keys, values, vec![F3::ZERO; rows * width])
    };
    let rows =
        AttemptRows { digits: zero(256, 3), test: zero(1, 3_201), cells: zero(1, 120), cover: zero(429, 1) };
    let steps = |count: usize, step: i64| Vec::from_iter((0..count as i64).map(|i| i * step * P as i64));
    let (a, pad) = (Matrix::expand(&[5; 32]), [Fp::ZERO; LEN_L + LEN_K]);
    let y = hide_commitment(&FIPS_SMALL, &a, &rows, &pad, &steps(LEN_L, 1), &[0; LEN_K]).0;
    assert!((0..LEN_L).all(|i| y[i] == Fq::from_i64(i as i64)));
    let w = hide_commitment(&FIPS_SMALL, &a, &rows, &pad, &[0; LEN_L], &steps(LEN_K, 128)).1;
    let due = |i: usize| phase(Fq::from_i64(128 * i as i64)) as u64;
    assert!((0..LEN_K / 2).all(|j| w[j].value() == due(2 * j) | due(2 * j + 1) << 21));
}

#[test]
fn a_kept_reference_string_expands_each_element_once() {
    let group = group(&mut Crs::new(), 2, 2);
    let life = || {
        let mut crs = Crs::new();
        crs.prepare_keygen(&group.committee).unwrap();
        crs.prepare_batch(&group.committee, &group.key, &[1, 2], 4).unwrap();
        crs.prepare_batch(&group.committee, &group.key, &[1, 2], 32).unwrap();
    };
    assert!(opened(&calls(|_| false, life).1, |call| call.label == "u/crs").iter().all(|&count| count == 1));
}

#[test]
fn the_longest_draw_is_whole() {
    let mut values = vec![Fp::ZERO; 3_000_000];
    draws_into(vec![tape("long")], values.len(), &mut values, &[0], &[true]);
    assert!(!values.contains(&Fp::ZERO));
}

#[test]
fn a_commitment_does_not_hold_its_pad() {
    let value = [7; 64];
    let sent = moulin_mpc::commitment::commit(&channels(2)[0], Echo::Toss(1), &value, &mut tape("rnd")).0;
    let pad = Vec::from_iter(sent[64..].iter().map(|byte| byte ^ 7));
    assert!(pad.windows(6).all(|part| !sent[..64].windows(6).any(|other| part == other)));
}

#[test]
fn a_pad_covers_the_longest_field() {
    let mut values = vec![Fp::ZERO; 2_006_912];
    channels(2)[0].add_zero("u/prep", &[vec![1]], &mut values);
    assert!(!values.contains(&Fp::ZERO));
}

#[test]
fn either_half_moves_half_of_a_pair_key() {
    let keys = |from: u8| {
        let turned = move |call: &Call| call.label == "u/pair" && call.parts[1][0] == from;
        let all = calls(turned, || group(&mut Crs::new(), 2, 6)).1;
        let stored = all.into_iter().filter(|call| call.prf && call.label == "u/stored");
        BTreeMap::from_iter(stored.map(|call| ([call.parts[1][0], call.parts[2][0]], call.parts[0].clone())))
    };
    let base = keys(0);
    for from in [1, 6] {
        let moved = keys(from).into_iter().filter(|(pair, _)| pair.contains(&from));
        let bits = moved.flat_map(|(pair, key)| key.into_iter().zip(base[&pair].clone()));
        let flips: u32 = bits.map(|(a, b)| (a ^ b).count_ones()).sum();
        assert!((270..370).contains(&flips), "{flips} of 640 bits");
    }
}

#[test]
fn numbers_differ_at_the_largest_resharing() {
    let parties = Parties { kind: Kind::Reshare, signers: (1..=128).collect(), new: 128 };
    assert_eq!(BTreeSet::from_iter((0..256).map(|place| parties.number_bytes(place))).len(), 256);
}

#[test]
fn a_resharing_writes_a_new_seed() {
    let mut crs = Crs::new();
    let old = group(&mut crs, 2, 2);
    let new = reshare::<Plain>(&mut meter(5), &mut crs, &old, &[1, 2], (2, 3), SEEDS, 0).unwrap();
    assert!(new.shares.iter().all(|share| share.group_key().crs_seed() != old.key.crs_seed()));
}

/// The messages of party 0 in a run, with these streams of pair keys turned.
fn sent_by_first(turned: &'static [&str], run: impl FnOnce(&mut Meter)) -> Vec<Vec<u8>> {
    let mut meter = meter(6);
    let log = watch(&mut meter, |_, _| ());
    calls(
        |call| call.prf && call.parts.len() < 6 && turned.contains(&call.label.trim_end_matches("-pad")),
        || run(&mut meter),
    );
    log.take().into_iter().filter(|(hop, _)| hop.from_party && hop.party == 0).map(|(_, sent)| sent).collect()
}

fn moved<F: Scalar>(a: &[u8], b: &[u8]) -> Vec<u64> {
    read_values::<F>(a).into_iter().zip(read_values::<F>(b)).map(|(a, b)| (a - b).value()).collect()
}

/// Whether no value is 0 and no run of this many values comes twice.
fn fresh(values: &[u64], run: usize) -> bool {
    !values.contains(&0) && BTreeSet::from_iter(values.windows(run)).len() + run == values.len() + 1
}

#[test]
fn each_dealt_point_leaves_under_a_pad_of_its_own() {
    let run = |meter: &mut Meter| {
        let mut crs = Crs::new();
        let old = lucky(|number| keygen::<Plain>(meter, &mut crs, (2, 3), STANDARD, SEEDS, number)).unwrap();
        reshare::<Plain>(meter, &mut crs, &old, &[1, 2], (2, 3), SEEDS, 0).unwrap();
    };
    let (base, other) = (sent_by_first(&[], run), sent_by_first(&["u/encrypt"], run));
    let (cut, entry, mut mod_p, mut mod_q) = (bytes(5_901), 36_197, Vec::new(), Vec::new());
    for (a, b) in base.iter().zip(&other).filter(|(a, b)| a != b) {
        for (a, b) in a.rchunks_exact(entry).zip(b.rchunks_exact(entry)) {
            mod_p.extend(moved::<Fp>(&a[..cut], &b[..cut]));
            mod_q.extend(moved::<Fq>(&a[cut..], &b[cut..]));
        }
    }
    assert!(mod_q.len() >= 5 * 1_301 && fresh(&mod_p, 1) && fresh(&mod_q, 2));
}

#[test]
fn no_value_of_a_pad_serves_twice() {
    pads_are_fresh::<Plain>(None);
    #[cfg(feature = "carries")]
    {
        let placement = moulin_unaided::placement::Placement::batch(8);
        let digits = moulin_mpc::carries::form(placement.layout().products().len(), 2).len();
        let whole = digits + bytes(placement.layout().shown_count());
        pads_are_fresh::<moulin_unaided::engine::PlainCarried>(Some((digits, whole)));
    }
}

/// With carries one more message is padded, after its digits. The pair gives the bytes of these and of the message.
fn pads_are_fresh<E: Engine + Send>(carried: Option<(usize, usize)>) {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 2);
    crs.prepare_batch(&group.committee, &group.key, &[1, 2], 8).unwrap();
    let run = |meter: &mut Meter| {
        let mut ready = batch_on::<E>(meter, &crs, &group, &[1, 2], 8, SEEDS, 0).unwrap();
        let left = ready.coordinator.left();
        sign(meter, &mut ready, &left, b"m").unwrap();
    };
    let (base, other) = (sent_by_first(&[], run), sent_by_first(&["u/prep", "u/load", "u/online"], run));
    let padded = Vec::from_iter(base.iter().zip(&other).filter(|(a, b)| a != b));
    let cut = |length: usize| carried.filter(|form| form.1 == length).map_or(0, |form| form.0);
    let all =
        Vec::from_iter(padded.iter().flat_map(|(a, b)| moved::<Fp>(&a[cut(a.len())..], &b[cut(a.len())..])));
    assert!(padded.len() == 8 + 1 + 4 + carried.iter().len() && fresh(&all, 1));
}

/// The pad on the nonces shows in what a signer lifts: in its share of y, and through its share of w in that of y'.
/// Each move is read in steps of q/4,096 at the lift of part 1, and no run of six moves may recur.
#[test]
fn the_pad_on_the_nonces_is_fresh_at_each_place_of_each_attempt() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 2);
    crs.prepare_batch(&group.committee, &group.key, &[1, 2], 32).unwrap();
    let [(a, a_sent), (b, b_sent)] = [&[][..], &["u/nonce"][..]].map(|turned| {
        let mut kept = None;
        let sent = sent_by_first(turned, |meter| {
            kept = batch_on::<Plain>(meter, &crs, &group, &[1, 2], 32, SEEDS, 0).ok();
        });
        (kept.unwrap().signers.swap_remove(0), sent)
    });
    let (live, mut steps) = (a.left(), Vec::new());
    let loading = |sent: &[Vec<u8>]| {
        let length = bytes(KEY_WITH_MACS + PACKED * live.len());
        read_values::<Fp>(sent.iter().find(|message| message.len() == length).unwrap())
    };
    let (a_sent, b_sent, step) =
        (loading(&a_sent), loading(&b_sent), |x: Fq| x.value() as u64 * 4_096 / Q as u64);
    for (k, &number) in live.iter().enumerate() {
        let y = |p: &Prepared| p.attempts()[number as usize].as_ref().unwrap().y.to_vec();
        let dy = Vec::from_iter(y(&a).into_iter().zip(y(&b)).map(|(a, b)| a - b));
        steps.extend(dy.iter().map(|&x| step(x)));
        let ady = group.key.key.matrix().times(&dy);
        for j in 0..LEN_K {
            let at = KEY_WITH_MACS + PACKED * k + j / 2;
            let both = (a_sent[at] - b_sent[at]).centred() + (1 << 20);
            let phase = if j % 2 == 0 { both % (1 << 21) - (1 << 20) } else { both >> 21 };
            steps.push(step(
                (Fq::from_i64((phase.rem_euclid(1 << 14) * Q as i64) >> 14) - ady[j]) * Fq::from_i64(4),
            ));
        }
    }
    let mut places = vec![Vec::new(); 4_096];
    steps.windows(6).for_each(|run| places[run[0] as usize].push(run));
    let near = |a: &[u64], b: &[u64]| a.iter().zip(b).all(|(a, b)| (a + 4_098 - b) % 4_096 <= 4);
    let twice = |run: &[u64]| {
        let close = (0..5).flat_map(|d| &places[(run[0] as usize + 4_094 + d) % 4_096]);
        close.filter(|other| near(run, other)).count() > 1
    };
    assert!(!steps.windows(6).any(twice));
}

/// The clear layer reads the same scale and lift as the code, so their border between the parts is tested alone.
#[test]
fn scale_and_lift_change_where_the_second_part_begins() {
    for (set, g) in PARAM_SETS.iter().flat_map(|set| (0..LEN_L + LEN_K).map(move |g| (set, g))) {
        let part = (g >= LEN_L) as usize;
        assert!(set.scale(g / 256) == set.scales[part] && set.lift(g) == set.lifts[part]);
    }
}
