//! A void lane that the coordinator revives (specification, sections 7 and 9). Nobody is corrupt but the coordinator.
//! If the square of bit i of a nonce opens as zero, this bit takes the value 1/2 and the helpers void the lane. The
//! coefficient of xi is then 2^(i - 1) plus a number whose bit i is 0. If the label does not cover the mark of a void
//! lane, the coordinator clears it toward the signers, and psi = xi + 8 c s1 gives one equation: bit i - 3 of
//! floor((psi - 2^(i - 1)) / 8) - c s1 is 0. Zeros at the bits 3 to 6 give s1 modulo 2, 4, 8 and 16 in turn.
//!
//! The move waits for luck. The first play runs real batches of one group, on numbers that a search has found, and
//! tests the form of xi. The second deals lanes of this form, and finds the key. Key generation, the hand-off and
//! rounds 1 and 2 are real in both, at 2 of 3 with three helpers and one lane.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::dealer::Tape;
use attacks_gyre_helped::judge::{key, report};
use attacks_gyre_helped::world::Keys;
use gyre_helped::engine::Step;
use gyre_helped::field::{Q, add, centre, mul, of_signed, sub};
use gyre_helped::key::N1;
use gyre_helped::keygen::Committee;
use support::*;

const SEARCHED: u64 = 4000;
/// The batches below SEARCHED in which a bit of the nonce, from bit 1 on, opens as zero.
const FOUND: [u64; 13] = [345, 960, 1125, 1298, 1450, 1579, 2006, 2019, 2899, 3105, 3169, 3770, 3885];

fn keys() -> Keys {
    Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "void lanes")
}

/// Batch number n. It gives the coefficient and the bit of such a zero, and the passed batch if the coordinator goes
/// on after round 1. A void lane with no live lane beside it takes its candidates in order, whatever the range test
/// says, so candidate c below 1,280 is coefficient c.
fn with_zero(keys: &Keys, n: u64, go_on: bool) -> (Option<(usize, usize)>, Option<Passed>) {
    let mut place = None;
    let lie = |step: Step, round: usize, to: &mut Vec<Vec<u8>>| {
        if (step, round) == (Step::Run, 1) {
            let zero = lanes_of(&to[0])[..WIDTH * N1].iter().position(|&v| v == 0);
            place = zero.map(|at| (at / WIDTH, at % WIDTH)).filter(|x| x.1 > 0);
            if !go_on {
                to.fill(Vec::new());
            }
        }
    };
    let passed = batch(keys, n, 1, lie).ok();
    (place, passed)
}

#[test]
#[ignore = "the search, about seven minutes"]
fn search() {
    let keys = keys();
    let mut numbers: Vec<u64> = (0..SEARCHED).collect();
    let all = each(&mut numbers, |_, n| with_zero(&keys, *n, false).0.map(|_| *n));
    let found: Vec<u64> = all.into_iter().flatten().collect();
    let expected = SEARCHED as f64 * f64::from(22 * 1280) / f64::from(Q);
    println!("{} batches with such a zero, {expected:.1} expected: {found:?}", found.len());
    assert_eq!(found, FOUND);
}

fn real_lanes() -> String {
    let keys = keys();
    let (public, s1, mut signers) = (&keys.public, keys.secret(), keys.signers());
    let (mut clear, mut beside) = (0, 0);
    for n in FOUND {
        let (Some((c, i)), Some(mut passed)) = with_zero(&keys, n, true) else { panic!("batch {n}") };
        assert_eq!(passed.shown[0], 1, "the helpers void the lane");
        passed.shown[0] = 0;
        let named = (&passed.rid, &passed.shown[..]);
        let handed = match hand_off(public, &mut passed.senders, &mut signers, named, &[0]) {
            Ok(handed) => handed,
            Err(e) => return format!("refused at the hand-off ({e:?})"),
        };
        let seen = two_rounds(public, &handed, &mut signers, (0, 0)).unwrap();
        // The judge forms xi, and tests bit i at this coefficient and at the next one.
        let cs1 = times(&seen.c_hat, &s1);
        let bit = |c: usize| sub(sub(seen.psi[c], mul(8, cs1[c])), 1 << (i - 1)) >> i & 1;
        clear += 1 - bit(c);
        beside += 1 - bit((c + 1) % N1);
    }
    let n = FOUND.len();
    format!("{n} lanes revived; the bit is 0 in {clear} of them, and at the next coefficient in {beside}")
}

/// One equation: the challenge, the coefficient in its polynomial and floor((psi - 2^(i - 1)) / 8).
type Event = (Vec<i64>, usize, i64);

/// For each polynomial p and bit 3 + b, at place 4 p + b, the events of that many dealt lanes, which are void and
/// hold the zero, or are void for another cause.
fn events(keys: &Keys, count: usize, zero: bool) -> Result<Vec<Vec<Event>>, String> {
    let (public, mut signers, mut tape) = (&keys.public, keys.signers(), Tape::new("places", 0));
    let mut out = vec![Vec::new(); 20];
    for n in 0..count {
        let mut dealt = keys.dealt_batch(&format!("void {n}"), 20);
        let places: Vec<usize> = (0..20).map(|g| 256 * (g / 4) + tape.below(256) as usize).collect();
        for g in 0..20 {
            let (c, i) = (places[g], 3 + g % 4);
            let shift = if zero { sub(1 << (i - 1), dealt.lanes[g][0].xi[c] & 1 << i) } else { 0 };
            for helper in dealt.groups.iter_mut() {
                helper[g].xi[c] = add(helper[g].xi[c], shift);
                helper[g].void[0] = true;
            }
        }
        // The dealer's public part holds no mark, and the coordinator names it.
        let (named, groups) = ((&dealt.rid.clone(), &dealt.shown.concat()[..]), Vec::from_iter(0..20));
        let handed = hand_off(public, &mut keys.senders(&mut dealt), &mut signers, named, &groups)
            .map_err(|e| format!("refused at the hand-off ({e:?})"))?;
        for g in 0..20 {
            let seen = two_rounds(public, &handed, &mut signers, (g, 0)).unwrap();
            let (mut c, psi) = (seen.c_hat, seen.psi[places[g]]);
            mldsa::ring::intt(&mut c);
            // Near the ends xi or psi may have wrapped.
            if (16384..Q - 2048).contains(&psi) {
                let y = i64::from((psi - (4 << (g % 4))) >> 3);
                out[g].push((c.map(centre).to_vec(), places[g] % 256, y));
            }
        }
    }
    Ok(out)
}

/// Bit b of a polynomial modulo 16 from its lower bits, by elimination modulo 2, or None if the rank is short.
fn next_bit(events: &[Event], low: &[i64], b: usize) -> Option<Vec<i64>> {
    let row = |(c, j, y): &Event| {
        let at = |k: usize| if k <= *j { c[j - k] } else { -c[256 + j - k] };
        let right = (y - (0..256).map(|k| at(k) * low[k]).sum::<i64>()) >> b & 1;
        Vec::from_iter((0..256).map(|k| at(k) & 1).chain([right]))
    };
    let mut rows: Vec<Vec<i64>> = events.iter().map(row).collect();
    for k in 0..256 {
        let p = (k..rows.len()).find(|&r| rows[r][k] == 1)?;
        rows.swap(k, p);
        let pivot = rows[k].clone();
        for r in (0..rows.len()).filter(|&r| r != k) {
            let f = rows[r][k];
            rows[r].iter_mut().zip(&pivot).for_each(|(v, p)| *v ^= f & p);
        }
    }
    Some(rows[..256].iter().map(|r| r[256]).collect())
}

/// s1 from the first n events of each place, or None if these do not fix it by elimination alone.
fn solve(events: &[Vec<Event>], n: usize) -> Option<Vec<u32>> {
    let mut s1 = Vec::new();
    for p in 0..5 {
        let mut low = vec![0; 256];
        for b in 0..4 {
            let list = &events[4 * p + b];
            let bits = next_bit(&list[..n.min(list.len())], &low, b)?;
            low.iter_mut().zip(bits).for_each(|(v, bit)| *v += bit << b);
        }
        s1.extend(low.iter().map(|&v| of_signed(if v > 8 { v - 16 } else { v })));
    }
    Some(s1)
}

fn dealt_lanes(zero: bool) -> String {
    let keys = keys();
    let events = match events(&keys, 272, zero) {
        Ok(events) => events,
        Err(refusal) => return refusal,
    };
    let Some((n, s1)) = (256..=272).find_map(|n| Some((n, solve(&events, n)?))) else {
        return "no full rank".into();
    };
    // A lane has a zero at a given bit of one of the 256 coefficients of a polynomial with chance 256 / q. All 20
    // counts reach n about every second time once their mean lies two deviations above it.
    let lanes = ((n as f64 + 2.0 * (n as f64).sqrt()) * f64::from(Q) / 256.0).log2();
    let (all, gain) = (20 * n, key(keys.public.pk(), &s1));
    let among = if zero { format!(", to be found among 2^{lanes:.1}") } else { String::new() };
    format!("{n} lanes for each polynomial and bit, {all} in all{among}: {gain}")
}

#[test]
fn revived_real_lanes() {
    report("real lanes with a zero", &real_lanes(), "refused at the hand-off (Echo)");
}

#[test]
fn revived_dealt_lanes() {
    report("dealt lanes with a zero", &dealt_lanes(true), "refused at the hand-off (Echo)");
    report("dealt lanes with no zero in the nonce", &dealt_lanes(false), "refused at the hand-off (Echo)");
}
