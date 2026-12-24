//! Attacks after the message and on items. Most work with a rule left out and fail under all rules, and some play a
//! false batch that only the engine's check stops.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;

use common::hand::*;
use common::{Fail, World};
use harness::Meter;
use harness::meter::Silence;
use mldsa::{Q, ring};
use nunatak_cores::ideal::Twist;
use nunatak_cores::party::{CLOSE, NEXT, START};
use nunatak_cores::profile::{Form, G};
use nunatak_cores::view::Limits;
use nunatak_cores::{Abort, rule};
use seed_engine::{fq, wire};

const BOTH: [Form; 2] = [Form::Exact, Form::Coarse];

fn new(count: usize) -> Vec<Vec<Option<nunatak_cores::items::Name>>> {
    vec![vec![None; 4]; count]
}

fn gives_s2(w: &World, found: &[mldsa::Poly]) -> bool {
    found == &secret(w).s2[..found.len()]
}

#[test]
fn a_block_that_opened_serves_again() {
    for form in BOTH {
        for without in [rule::SPEND, 0] {
            let mut w = world(form, 1, "again", Twist::default(), without);
            let first = batch(&mut w, new(1)).unwrap();
            let one = top(&mut w, &first, 0, b"m").unwrap();
            let low = add(&ask(&mut w, b"m", &on(&first, 0, &one.top)).unwrap(), 512);
            ask(&mut w, b"m", &entry(CLOSE, &first, 0, &[])).unwrap();
            match batch(&mut w, vec![vec![None, name(&first, 0, 1), None, None]]) {
                Ok(second) => {
                    let two = top(&mut w, &second, 0, b"m").unwrap();
                    let again = add(&ask(&mut w, b"m", &on(&second, 0, &two.top)).unwrap(), 512);
                    assert!(without != 0 && gives_s2(&w, &solve(&low, &again, Q - 16, &one.c, &two.c)));
                }
                Err(why) => assert_eq!((without, why), (0, Fail::Party(1, Silence::Aborted(Abort::Used)))),
            }
        }
    }
}

/// A corrupt helper holds one point, so each bare honest point opens the block, under a challenge of its own.
#[test]
fn bare_points_open_a_block_under_two_challenges() {
    for without in [rule::PADS, 0] {
        let mut w = world(Form::Exact, 1, "bare", Twist::default(), without);
        let seen = batch(&mut w, new(1)).unwrap();
        let (one, a) = (top(&mut w, &seen, 0, b"m").unwrap(), approval(&w, b"m"));
        let mut other = one.top.clone();
        other[0] ^= 1;
        let (two, mut opened) = (view(&w, &seen, 0, b"m", &other), Vec::new());
        for (j, v) in [(1, &one), (2, &two)] {
            let sent = residues(&w.parties[j].sign(&a, &on(&seen, 0, &v.top)).unwrap(), 512);
            let (held, key) =
                (w.parties[0].item(&name(&seen, 0, 1).unwrap()).unwrap(), w.parties[0].secrets().0);
            let (mut c, unweigh) = (v.c, fq::inverse(fq::lagrange(0b110, j)));
            ring::ntt(&mut c);
            let shift: Vec<u32> = (0..2).flat_map(|i| ring::multiply_out(&c, &key.opened().1[i])).collect();
            let own = |l: usize| ring::sub(held.points[l], ring::mul(16, shift[l]));
            let (mine, theirs) =
                (fq::lagrange(1 | 1 << j, 0), ring::mul(unweigh, fq::lagrange(1 | 1 << j, j)));
            opened.push(
                (0..512)
                    .map(|l| ring::add(ring::mul(mine, own(l)), ring::mul(theirs, sent[l])))
                    .collect::<Vec<_>>(),
            );
        }
        assert_eq!(gives_s2(&w, &solve(&opened[0], &opened[1], Q - 16, &one.c, &two.c)), without != 0);
    }
}

#[test]
fn the_top_opens_on_two_messages() {
    for without in [rule::PAD_MESSAGE, 0] {
        let mut w = world(Form::Coarse, 1, "two messages", Twist::default(), without);
        let seen = batch(&mut w, new(1)).unwrap();
        let (a, b, start) = (approval(&w, b"one"), approval(&w, b"two"), entry(START, &seen, 0, &[]));
        let sent = [w.parties[1].sign(&a, &start).unwrap(), w.parties[2].sign(&b, &start).unwrap()];
        let w1 = view(&w, &seen, 0, b"one", &xor(&sent)).w1;
        let truth = &clear(&w, &seen.digest, 0).w1;
        assert_eq!((0..1536).all(|l| w1[l / 256][l % 256] == truth[l] as u32), without != 0);
    }
}

/// The messages of one signer in a run with these rules left out: two tops, two blocks, and its terms of two tags.
fn messages(without: u64) -> [Vec<u8>; 5] {
    let loose = rule::MARGIN | rule::MASK_RANGE | rule::HINTS | rule::ONCE;
    let mut w = world(Form::Exact, 2, "labels", Twist::default(), without | loose);
    let seen = batch(&mut w, new(2)).unwrap();
    let tops = [0, 1].map(|k| ask(&mut w, b"m", &entry(START, &seen, k, &[])).unwrap());
    let first = ask(&mut w, b"m", &on(&seen, 0, &xor(&tops[0]))).unwrap();
    let rest: Vec<_> = (0..3).map(|_| ask(&mut w, b"m", &entry(NEXT, &seen, 0, &[])).unwrap()).collect();
    [&tops[0], &tops[1], &first, &rest[0], &rest[2]].map(|all| all[0].clone())
}

/// Two messages under one pad show the difference of two bare terms.
#[test]
fn labels_without_attempt_step_or_receiver_share_pads() {
    let bare = messages(rule::PADS);
    let tops = |m: &[Vec<u8>; 5]| xor(&m[..2]);
    let blocks = |m: &[Vec<u8>; 5]| -> Vec<u32> {
        residues(&m[2], 512).iter().zip(residues(&m[3], 512)).map(|(a, b)| ring::sub(*a, b)).collect()
    };
    let tags = |m: &[Vec<u8>; 5]| {
        wire::take_f(&m[4][3680..3712]).unwrap().minus(&wire::take_f(&m[4][3744..3776]).unwrap())
    };
    let (all, attempt, step, target) =
        (messages(0), messages(rule::PAD_ATTEMPT), messages(rule::PAD_STEP), messages(rule::TAG_TARGET));
    assert!(tops(&attempt) == tops(&bare) && tops(&all) != tops(&bare));
    assert!(blocks(&step) == blocks(&bare) && blocks(&all) != blocks(&bare));
    assert!(tags(&target) == tags(&bare) && tags(&all) != tags(&bare));
}

/// On split tops the sum of the blocks opens a value under two challenges.
#[test]
fn a_split_top_opens_nothing() {
    let sum = |without: u64| {
        let mut w = world(Form::Coarse, 1, "split", Twist::default(), without);
        let seen = batch(&mut w, new(1)).unwrap();
        let (mut reply, a) = (top(&mut w, &seen, 0, b"m").unwrap().top, approval(&w, b"m"));
        let first = w.parties[1].sign(&a, &on(&seen, 0, &reply)).unwrap();
        reply[5] ^= 4;
        add(&[first, w.parties[2].sign(&a, &on(&seen, 0, &reply)).unwrap()], 512)
    };
    assert!(sum(rule::PAD_VIEW) == sum(rule::PADS) && sum(0) != sum(rule::PADS));
}

/// The coordinator reports passing values in place of failing ones, and collects the release of a refused attempt.
fn false_passes(form: Form, without: u64) -> Result<bool, Abort> {
    let mut w = world(form, 1, "false passes", Twist::default(), without);
    let (seen, limits) = (batch(&mut w, new(8)).unwrap(), Limits::new(w.parties[0].group()));
    for k in 0..8 {
        let mut truth = top(&mut w, &seen, k, b"m")?;
        let (mut reply, mut refused) = (on(&seen, k, &truth.top), false);
        for step in 1..4 {
            let mut sums = add(&ask(&mut w, b"m", &reply)?, 512);
            refused |= !truth.take(&limits, step, &bytes(&sums))?;
            let from = 512 * (step - 1);
            let edge = |l: usize| !(100_000..Q as i64 - 100_000).contains(&truth.low_part(from + l));
            (0..512).filter(|l| refused && edge(*l)).for_each(|l| sums[l] = ring::add(sums[l], Q / 2));
            reply = on(&seen, k, &bytes(&sums));
        }
        let (sent, a) = (ask(&mut w, b"m", &reply)?, approval(&w, b"m"));
        let mut psi = add(&sent, 1280);
        if truth.take(&limits, 4, &bytes(&psi))? && refused {
            let last = |v: usize| on(&seen, k, &[bytes(&psi), tags(&sent, v)].concat());
            let released = [w.parties[1].sign(&a, &last(0))?, w.parties[2].sign(&a, &last(1))?];
            let bits = w.parties[0].group().profile.release_bits().unwrap();
            let parts = released.map(|r| wire::take_values(&r, 1280, bits).unwrap());
            psi = (0..1280).map(|l| (parts[0][l] + parts[1][l]) % (1 << bits)).collect();
            let (z, mut y) =
                (truth.response(&limits, &seen.g[k].1, &psi).unwrap(), clear(&w, &seen.digest, k).y.clone());
            let shift: Vec<u32> = (0..5).flat_map(|i| ring::multiply(&truth.c, &secret(&w).s1[i])).collect();
            y.iter_mut().zip(shift).for_each(|(y, s)| *y = ring::add(*y, s));
            return Ok(z == polys::<5>(&y));
        }
    }
    Ok(false)
}

#[test]
fn a_refused_attempt_is_not_released() {
    for form in BOTH {
        assert_eq!(false_passes(form, rule::TAGS), Ok(true));
        assert_eq!(false_passes(form, 0), Err(Abort::Test));
    }
}

#[test]
fn steps_with_no_reply_between_them_skip_all_tests() {
    for without in [rule::ONCE, 0] {
        let mut w = world(Form::Exact, 1, "skip", Twist::default(), without);
        let seen = batch(&mut w, new(1)).unwrap();
        let reply = top(&mut w, &seen, 0, b"m").unwrap().top;
        let rush = [on(&seen, 0, &reply), entry(NEXT, &seen, 0, &[]).repeat(4)].concat();
        let got = ask(&mut w, b"m", &rush).map(|all| all[0].len());
        assert_eq!(got, if without != 0 { Ok(3 * 1472 + 3680 + 64 + 2080) } else { Err(Abort::Order) });
    }
}

/// Releases in the exact form, and how many of them are not the stock signer's.
fn strangers(f: usize, count: u64, twist: Twist, without: u64) -> usize {
    let (mut w, mut m) = (world(Form::Exact, f, "strangers", twist, without), Meter::new(2 * f + 1));
    while w.coordinator.counts.released < count {
        let turn = w.coordinator.begin(b"", b"m").unwrap();
        if w.go_on(&mut m, turn, b"", b"m") == Err(Fail::Empty) {
            w.batch(&mut m, 32).unwrap();
        }
    }
    let same = |r: &&([u8; 64], usize, Option<Vec<u8>>)| {
        r.2.is_some() && r.2 == stock(&w, &mu(&w, b"m"), &clear(&w, &r.0, r.1).y)
    };
    w.coordinator.counts.released as usize - w.released.iter().filter(same).count()
}

#[test]
fn each_release_of_the_exact_form_is_the_stock_signature() {
    std::thread::scope(|scope| {
        for (f, end) in
            [1, 2, 3, 4, 6, 8].into_iter().flat_map(|f| [None, Some(false), Some(true)].map(|e| (f, e)))
        {
            let run = move || assert_eq!(strangers(f, 20, Twist { end, ..Twist::default() }, 0), 0);
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, run).unwrap();
        }
    });
}

#[test]
fn without_their_tests_releases_leave_the_stock_distribution() {
    let (high, shifted) =
        (Twist { end: Some(true), ..Twist::default() }, Twist { shift: 300, ..Twist::default() });
    let window = rule::MARGIN | rule::REMAINDER | rule::MASK_RANGE;
    let counts = [
        strangers(2, 30, shifted, 0),
        strangers(4, 150, high, rule::MASK_RANGE),
        strangers(4, 30, high, window),
        strangers(2, 300, high, rule::NONCE_RANGE),
        strangers(4, 150, high, 0),
    ];
    println!("releases that are not the stock signer's: {counts:?}");
    assert!(counts[..4].iter().all(|c| *c > 0) && counts[4] == 0);
    assert!(counts[2] * 150 > 4 * 30 * counts[1], "the window stops more than the range of the masks");
}

/// Releases in the coarse form whose lift is false at some place of the core.
fn false_lifts(count: usize, twist: Twist, without: u64) -> usize {
    let (mut w, mut m) = (world(Form::Coarse, 2, "lifts 2", twist, without), Meter::new(5));
    while w.released.len() < count {
        let turn = w.coordinator.begin(b"", b"m").unwrap();
        if w.go_on(&mut m, turn, b"", b"m") == Err(Fail::Empty) {
            w.batch(&mut m, 32).unwrap();
        }
    }
    let (s2, mu) = (secret(&w).s2, mu(&w, b"m"));
    let wrong = |r: &&([u8; 64], usize, Option<Vec<u8>>)| {
        let x = clear(&w, &r.0, r.1);
        let w1 = polys::<6>(&x.w1.iter().map(|v| *v as u32).collect::<Vec<_>>());
        let c_tilde = mldsa::hash::commitment_hash(mldsa::Set::MlDsa65, &mu, &w1);
        let c = mldsa::sample::challenge(mldsa::Set::MlDsa65, &c_tilde);
        let shift: Vec<u32> = (0..6).flat_map(|i| ring::multiply(&c, &s2[i])).collect();
        let lift =
            |l: usize| ring::sub(x.x[l], ring::mul(16, shift[l])) as i64 + 16 * ring::centre(shift[l]) as i64;
        (0..1536).any(|l| (x.w1[l] as i64 + lift(l) - x.dither[l]) % 16 != 0)
    };
    w.released.iter().filter(wrong).count()
}

#[test]
fn without_margin_or_grid_false_lifts_are_released() {
    let (low, off) = (Twist { end: Some(false), ..Twist::default() }, Twist { shift: 1, ..Twist::default() });
    let counts =
        [false_lifts(60, low, rule::MARGIN), false_lifts(10, off, rule::HINTS), false_lifts(60, low, 0)];
    println!("false lifts: {counts:?}");
    assert!(counts[0] > 0 && counts[1] > 0 && counts[2] == 0);
}

/// With no mask on the nonce, a corrupt signer reads the side on which a refused response wrapped.
fn sides(no_mask: bool) -> usize {
    let loose = rule::ONCE | rule::MARGIN;
    let mut w = world(Form::Coarse, 1, "sides", Twist { no_mask, ..Twist::default() }, loose);
    let (mut cases, mut right, limits) = (0, 0, Limits::new(w.parties[0].group()));
    let (group, s1) = (w.parties[0].group().clone(), secret(&w).s1);
    while cases < 12 {
        let seen = batch(&mut w, new(16)).unwrap();
        for k in 0..16 {
            let own = w.parties[2].item(&name(&seen, k, 0).unwrap()).unwrap().own.clone();
            let Some(mask) = w.parties[2].attempt(&seen.digest, k).map(|a| a.mask.clone()) else { continue };
            let mut v = top(&mut w, &seen, k, b"m").unwrap();
            let mut next = on(&seen, k, &v.top);
            for step in 1..5 {
                let sums = add(&ask(&mut w, b"m", &next).unwrap(), if step < 4 { 512 } else { 1280 });
                v.take(&limits, step, &bytes(&sums)).unwrap();
                next = entry(NEXT, &seen, k, &[]);
            }
            let psi: Vec<i64> = v.psi.iter().flatten().map(|x| *x as i64).collect();
            let edges: Vec<_> = (0..1280).filter(|l| psi[*l] < 400 || psi[*l] >= Q as i64 - 400).collect();
            let [at] = edges[..] else { continue };
            let residual = |wrap: i64| {
                let z = (0..1280).map(|l| {
                    let top =
                        psi[l] + (l == at) as i64 * wrap * Q as i64 + seen.g[k].1[l] as i64 - own[l] as i64;
                    ring::reduce_signed((top >> 3) - G - mask[l] as i64)
                });
                let mut az = [[0; 256]; 6];
                group.matrix().times(&polys::<5>(&z.collect::<Vec<_>>()), &mut az);
                (0..6).for_each(|i| ring::sub_assign(&mut az[i], &ring::multiply(&v.c, &group.t()[i])));
                let gap = |l: usize| (az[l / 256][l % 256] as i64 + G / 2) * 16 - v.low_part(l);
                (0..1536).map(|l| ring::centre(ring::reduce_signed(gap(l))).abs() as i64).sum::<i64>()
            };
            // The true response is y + c s_1, with the mask and dither of the honest signer taken off.
            let (x, shift) = (clear(&w, &seen.digest, k), ring::multiply(&v.c, &s1[at / 256])[at % 256]);
            let z = ring::centre(ring::add(x.y[at], shift)) as i64;
            let wrap = ((z + G) * 8 - psi[at] + Q as i64 / 2).div_euclid(Q as i64);
            cases += 1;
            right += ([-1, 0, 1].into_iter().min_by_key(|k| residual(*k)) == Some(wrap)) as usize;
        }
        w.discard();
    }
    println!("no mask: {no_mask}, right {right} of {cases}");
    cases - right
}

#[test]
fn masks_hide_the_side_of_a_wrap() {
    assert!(sides(true) == 0 && sides(false) > 3);
}
