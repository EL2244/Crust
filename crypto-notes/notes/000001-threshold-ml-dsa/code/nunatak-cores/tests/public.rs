//! The public tests of signing, against bounds that are written out here from the specification.
#[allow(dead_code)]
mod common;

use common::World;
use common::hand::*;
use mldsa::ring;
use nunatak_cores::Abort;
use nunatak_cores::ideal::Twist;
use nunatak_cores::items::Seen;
use nunatak_cores::key::Group;
use nunatak_cores::party::START;
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::view::{Limits, View};

const Q: i64 = 8380417;
const G: i64 = 523776;
const BETA: i64 = 196;

type Row = (usize, [usize; 3], [usize; 4], [usize; 4]);

/// Table 1: f, then b, b', b_2 and W, I, W', I' of the exact form, then b, b', b_2 and r of the coarse form.
const TABLE: [Row; 6] = [
    (1, [18, 15, 14], [288, 1, 18, 1], [18, 16, 5, 10]),
    (2, [19, 15, 14], [288, 1, 18, 1], [18, 16, 5, 10]),
    (3, [19, 14, 14], [180, 1, 27, 1], [19, 17, 5, 10]),
    (4, [20, 15, 13], [180, 1, 27, 1], [19, 17, 5, 10]),
    (6, [20, 15, 13], [126, 1, 18, 2], [20, 18, 6, 10]),
    (8, [20, 16, 14], [72, 4, 9, 2], [20, 18, 5, 11]),
];

/// P, N_- and n_c of each line.
fn lines(f: usize) -> Vec<[i64; 3]> {
    match f {
        4 => vec![[5, 0, 0], [3, 2, 1], [3, 2, 1]],
        6 => vec![[7, 0, 0], [7, 0, 0], [5, 2, 1], [6, 1, 1]],
        8 => vec![[9, 0, 0], [7, 2, 1], [8, 1, 1], [7, 2, 0]],
        _ => vec![[f as i64 + 1, 0, 0]],
    }
}

fn up(a: i64, b: i64) -> i64 {
    (a + b - 1).div_euclid(b)
}

/// The tests of section 4, for three stages.
struct Rules {
    exact: bool,
    t: i64,
    middle: usize,
    cell: usize,
    /// R and R'.
    sums: [i64; 2],
    /// For each line kappa-, kappa+ and c_0, then the same for blocks.
    ranges: Vec<[[i64; 3]; 2]>,
}

impl Rules {
    fn new(form: Form, f: usize) -> Rules {
        let (row, exact, t) = (TABLE.iter().find(|r| r.0 == f).unwrap(), form == Form::Exact, f as i64 + 1);
        let ([w, i, w2, i2], digits) = (row.2.map(|x| x as i64), if exact { &row.1[..] } else { &row.3[..] });
        let sums = [t * (w - 1) + w * (i - 1), t * (w2 - 1) + w2 * (i2 - 1)];
        let range = |[p, n, c]: [i64; 3], side: usize| {
            let (cell, grid) = (1 << (23 - digits[side]), 1 << digits[side]);
            let (low, high) = (p + n * cell + up(-c * Q, grid), p * cell + n + up((c - 1) * Q, grid));
            match (exact, side) {
                (true, 0) => [low, high, (8 * sums[0] + 7 * t - high + low).div_euclid(16)],
                (true, _) => [low, high, (16 * sums[1] + 15 * t - high + low).div_euclid(32)],
                (false, 0) => [low, high, G],
                (false, _) => [low + 16, high, 0],
            }
        };
        let ranges = lines(f).into_iter().map(|l| [range(l, 0), range(l, 1)]).collect();
        Rules { exact, t, middle: digits[2], cell: row.3[3], sums, ranges }
    }

    fn at(&self, l: usize, side: usize) -> [i64; 3] {
        let n = [1280usize, 512][side];
        self.ranges[l % n / n.div_ceil(self.ranges.len())][side]
    }

    /// x_0, the public part of w_1 and the remainder, from D or J.
    fn public(&self, d: i64) -> [i64; 3] {
        if !self.exact {
            return [16 * ((Q - 1) >> self.cell) * d % Q, d >> (self.cell - 4), 0];
        }
        let j = ((d << (self.middle + 5)) + Q) / (2 * Q);
        [16 * d % Q, j >> self.middle, up((d << (self.middle + 4)) - j * Q, 1 << self.middle)]
    }

    /// r+ and r-.
    fn ends(&self, l: usize, w1: i64, low: i64) -> [i64; 2] {
        let (v, centre) = (low + w1 - 8 * G, self.at(l, 1)[2]);
        let most = v.div_euclid(16) + centre;
        if self.exact { [most, up(v - 15 * self.t, 16) - self.sums[1] + centre] } else { [most, most] }
    }

    /// The four conditions on a place of a block: the window below and above, the masks below and above.
    fn block(&self, l: usize, d: i64, w1: i64, low: i64) -> [bool; 4] {
        let ([below, above, _], rest, [most, least]) =
            (self.at(l, 1), self.public(d)[2], self.ends(l, w1, low));
        [
            rest + above + 16 * BETA <= low,
            low < rest + Q - below - 16 * BETA,
            !self.exact || least > BETA - G / 2,
            !self.exact || most < G / 2 - BETA,
        ]
    }

    fn hint(&self, l: usize, w1: i64, low: i64, shift: i64) -> bool {
        let [most, least] = self.ends(l, w1, low);
        most + shift > G / 2 || least + shift <= -G / 2
    }

    /// The window of a place of the nonce, and the bounds for the masks.
    fn nonce(&self, l: usize) -> [[i64; 2]; 2] {
        let ([below, above, c0], bound) = (self.at(l, 0), (1 << 19) - BETA - 1);
        let masks = [8 * (G + self.sums[0] - c0 - bound) + 7 * self.t, 8 * (G - c0 + bound) - 6];
        [[above + 8 * BETA, Q - below - 8 * BETA], if self.exact { masks } else { [0, Q] }]
    }
}

fn rows() -> impl Iterator<Item = (Form, usize)> {
    [Form::Exact, Form::Coarse].into_iter().flat_map(|form| TABLE.map(|r| (form, r.0)))
}

/// A group under the key of a small world.
fn group(w: &World, form: Form, f: usize) -> Group {
    let mut out = w.parties[0].group().clone();
    out.profile = Profile::row(form, f, 2 * f + 1, 3).unwrap();
    out
}

/// c t_0, by place.
fn shift(group: &Group, view: &View) -> Vec<i64> {
    let low = group.t().map(|t| ring::lifted(&mldsa::round::power2rounds(&t).1));
    low.iter().flat_map(|t0| ring::multiply(&view.c, t0)).map(|x| ring::centre(x) as i64).collect()
}

/// A view with one difference and one w_1 at all places.
fn flat(limits: &Limits, rules: &Rules, d: i64, w1: i64) -> View {
    let (mut view, digit) = (View::new(limits, &[d as u32; 1536], &[1; 64]), (w1 - rules.public(d)[1]) & 15);
    let top: Vec<u8> = (0..768).map(|i| if digit >> (i / 192) & 1 == 1 { 0xff } else { 0 }).collect();
    assert!(view.take(limits, 0, &top).unwrap() && view.w1[0][0] == w1 as u32);
    view
}

/// The reply that gives these values of psi'.
fn sums(rules: &Rules, d: i64, low: &[i64]) -> Vec<u8> {
    bytes(&low.iter().map(|x| (x - rules.public(d)[0]).rem_euclid(Q) as u32).collect::<Vec<_>>())
}

/// The first value from which a condition holds, if it holds from some value on.
fn first(holds: impl Fn(i64) -> bool) -> i64 {
    let (mut low, mut high) = (-1, Q);
    while high - low > 1 {
        let middle = (low + high) / 2;
        if holds(middle) { high = middle } else { low = middle }
    }
    high
}

#[test]
fn the_rows_are_those_of_the_table() {
    for (form, f) in rows() {
        let (p, rules, row) = (
            Profile::row(form, f, 2 * f + 1, 3).unwrap(),
            Rules::new(form, f),
            TABLE.iter().find(|r| r.0 == f),
        );
        let (got, row) = ([p.nonce_digits, p.block_digits, p.middle, p.cell_bits], row.unwrap());
        match form {
            Form::Exact => assert!(got[..3] == row.1 && got[3] == 0 && p.masks == row.2),
            Form::Coarse => assert!(got == row.3 && p.masks == [0; 4]),
        }
        let ranges = p.ranges();
        let each = ranges.iter().map(|r| [[r.nonce.0, r.nonce.1], [r.block.0, r.block.1]]);
        assert!(each.eq(rules.ranges.iter().map(|r| r.map(|s| [s[0], s[1]]))), "{form:?} {f}");
        let centres = ranges.iter().map(|r| [r.centres.0, r.centres.1]);
        assert!(form == Form::Coarse || centres.eq(rules.ranges.iter().map(|r| r.map(|s| s[2]))));
    }
    assert!([0, 5, 7, 9].iter().all(|f| Profile::row(Form::Exact, *f, 2 * f + 1, 3).is_none()));
}

/// A value on a bound passes, and one step beyond it fails. Each condition binds alone in some case of each row, but
/// for the window in the exact row with f = 4, which the bounds for the masks imply.
#[test]
fn blocks_pass_up_to_their_bounds() {
    let w = world(Form::Exact, 1, "edges", Twist::default(), 0);
    for (form, f) in rows() {
        let (rules, limits, mut bound) = (Rules::new(form, f), Limits::new(&group(&w, form, f)), [false; 4]);
        let mut all: Vec<i64> =
            vec![0, 1 << (rules.cell - 1), (1 << rules.cell) - (1 << (rules.cell - 4 - 5))];
        if rules.exact {
            all = (0..4000).map(|d| d * 2089 % Q).collect();
            all.sort_by_key(|d| rules.public(*d)[2]);
            all = vec![all[0], all[1000], all[2000], all[3000], all[3999], Q - 1];
        }
        for (d, w1) in all.into_iter().flat_map(|d| [(d, 0), (d, 7), (d, 15)]) {
            let mut view = flat(&limits, &rules, d, w1);
            for l in [0, 127, 128, 170, 171, 255, 256, 341, 342, 383, 384, 511] {
                let at = |low: i64| rules.block(l, d, w1, low);
                let (least, end) = (first(|x| at(x)[0] && at(x)[2]), first(|x| !at(x)[1] || !at(x)[3]));
                for (step, value) in
                    [1, 2].into_iter().flat_map(|s| [least - 1, least, end - 1, end].map(|v| (s, v)))
                {
                    let mut low = vec![Q / 2; 512];
                    low[l] = value;
                    let (got, alone) = (view.take(&limits, step, &sums(&rules, d, &low)), at(value));
                    assert_eq!(got, Ok(alone == [true; 4]), "{form:?} {f} {d} {w1} {l} {value}");
                    (0..4).for_each(|i| bound[i] |= !alone[i] && alone.iter().filter(|x| !**x).count() == 1);
                }
            }
        }
        let window = (form, f) != (Form::Exact, 4);
        assert_eq!(bound, [window, window, rules.exact, rules.exact], "{form:?} {f}");
    }
}

#[test]
fn fifty_five_hints_pass_and_one_more_fails() {
    let w = world(Form::Exact, 1, "edges", Twist::default(), 0);
    for (form, f) in rows() {
        let (rules, group, d) = (Rules::new(form, f), group(&w, form, f), 0);
        let limits = Limits::new(&group);
        for (w1, high) in [(0, false), (15, false), (0, true), (15, true)] {
            let mut view = flat(&limits, &rules, d, w1);
            let (shift, mut low) = (shift(&group, &view), vec![Q / 2; 1536]);
            // The first value with a hint above, or the last one with a hint below.
            let edge = |l: usize| {
                let hint = |x: i64| rules.hint(l, w1, x, shift[l]);
                if high { first(|x| x > Q / 2 && hint(x)) } else { first(|x| x > Q / 2 || !hint(x)) - 1 }
            };
            let far: Vec<_> =
                (0..1536).filter(|l| (shift[*l] > 0) == high && shift[*l].abs() > 1000).collect();
            let chosen: Vec<usize> = far.iter().step_by(far.len() / 56).take(56).copied().collect();
            chosen.iter().for_each(|l| low[*l] = edge(*l));
            for &last in [&chosen[0], &chosen[55]] {
                for inside in [true, false] {
                    low[last] = edge(last)
                        + if !inside {
                            0
                        } else if high {
                            -1
                        } else {
                            1
                        };
                    let mut take =
                        |s: usize| view.take(&limits, s + 1, &sums(&rules, d, &low[512 * s..][..512]));
                    assert_eq!([take(0), take(1), take(2)], [Ok(true), Ok(true), Ok(inside)], "{form:?} {f}");
                }
            }
        }
    }
}

/// In each row the window of the nonce lies inside the bounds for the masks, so that these never bind.
#[test]
fn nonces_pass_up_to_their_bounds() {
    let w = world(Form::Exact, 1, "edges", Twist::default(), 0);
    for (form, f) in rows() {
        let (rules, limits) = (Rules::new(form, f), Limits::new(&group(&w, form, f)));
        let mut view = flat(&limits, &rules, 0, 0);
        for l in [0, 319, 320, 426, 427, 639, 640, 853, 854, 959, 960, 1279] {
            let [[least, end], masks] = rules.nonce(l);
            assert!(masks[0] <= least && end <= masks[1]);
            for (value, passes) in [(least - 1, false), (least, true), (end - 1, true), (end, false)] {
                let mut psi = vec![Q as u32 / 2; 1280];
                psi[l] = value as u32;
                assert_eq!(view.take(&limits, 4, &bytes(&psi)), Ok(passes), "{form:?} {f} {l} {value}");
            }
        }
    }
}

/// Where an attempt ends on true replies.
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    Block(usize),
    Hints,
    Nonce,
    Release,
}

/// Plays an attempt on true replies, each with the call for the next step, and tests each answer against the rules.
fn play(w: &mut World, rules: &Rules, seen: &Seen, k: usize) -> End {
    let top = xor(&ask(w, b"m", &entry(START, seen, k, &[])).unwrap());
    let (v, d, a) = (view(w, seen, k, b"m", &top), &seen.attempts[k].1, approval(w, b"m"));
    let w1 = |l: usize| v.w1[l / 256][l % 256] as i64;
    let (mut sent, mut low) = (ask(w, b"m", &on(seen, k, &top)).unwrap(), Vec::new());
    let refused = |w: &mut World, entries: &dyn Fn(usize) -> Vec<u8>| {
        for (number, j) in w.signers.clone().into_iter().enumerate() {
            let open = w.parties[j].held().1;
            assert_eq!(w.parties[j].sign(&a, &entries(number)).err(), Some(Abort::Order));
            assert_eq!(w.parties[j].held().1, open - 1);
        }
    };
    for stage in 0..3 {
        let (reply, from) = (add(&sent, 512), 512 * stage);
        low.extend((0..512).map(|l| (reply[l] as i64 + rules.public(d[from + l] as i64)[0]) % Q));
        let mut end = None;
        if (from..from + 512).any(|l| rules.block(l, d[l] as i64, w1(l), low[l]) != [true; 4]) {
            end = Some(End::Block(stage));
        } else if stage == 2 {
            let shift = shift(w.parties[0].group(), &v);
            let hints = (0..1536).filter(|l| rules.hint(*l, w1(*l), low[*l], shift[*l])).count();
            end = (hints > 55).then_some(End::Hints);
        }
        if let Some(end) = end {
            refused(w, &|_| on(seen, k, &bytes(&reply)));
            return end;
        }
        sent = ask(w, b"m", &on(seen, k, &bytes(&reply))).unwrap();
    }
    let psi = add(&sent, 1280);
    let last = |v: usize| on(seen, k, &[bytes(&psi), tags(&sent, v)].concat());
    if (0..1280).any(|l| !(rules.nonce(l)[0][0]..rules.nonce(l)[0][1]).contains(&(psi[l] as i64))) {
        refused(w, &last);
        return End::Nonce;
    }
    for (number, j) in w.signers.clone().into_iter().enumerate() {
        assert!(w.parties[j].sign(&a, &last(number)).unwrap().len() >= 1280);
    }
    End::Release
}

fn ends(form: Form, f: usize, label: &'static str, batches: usize) -> Vec<End> {
    let (mut w, rules, mut all) =
        (world(form, f, label, Twist::default(), 0), Rules::new(form, f), Vec::new());
    for _ in 0..batches {
        let seen = batch(&mut w, vec![vec![None; 4]; 64]).unwrap();
        all.extend((0..64).filter(|k| !seen.attempts[*k].0).map(|k| play(&mut w, &rules, &seen, k)));
        w.discard();
    }
    all
}

/// A coordinator forwards a true reply that fails, and asks for the next step.
#[test]
fn a_true_reply_that_fails_ends_the_attempt() {
    for form in [Form::Exact, Form::Coarse] {
        let all = ends(form, 1, "true replies", 4);
        for end in [End::Block(0), End::Block(1), End::Block(2), End::Nonce, End::Release] {
            assert!(all.contains(&end), "{form:?} {end:?}");
        }
    }
}

/// True replies seldom give too many hints, so the coordinator makes up blocks that pass, with 55 or 56 hints.
#[test]
fn too_many_hints_end_the_attempt() {
    for (form, count) in [(Form::Exact, 55), (Form::Exact, 56), (Form::Coarse, 55), (Form::Coarse, 56)] {
        let (mut w, rules) = (world(form, 1, "hints", Twist::default(), 0), Rules::new(form, 1));
        let seen = batch(&mut w, vec![vec![None; 4]]).unwrap();
        let v = top(&mut w, &seen, 0, b"m").unwrap();
        let (shift, mut low) = (shift(w.parties[0].group(), &v), vec![Q / 2; 1536]);
        for l in (0..1536).filter(|l| shift[*l] > 2000).take(count) {
            low[l] = first(|x| x > Q / 2 && rules.hint(l, v.w1[l / 256][l % 256] as i64, x, shift[l]));
        }
        let sum = |l: usize| (low[l] - rules.public(seen.attempts[0].1[l] as i64)[0]).rem_euclid(Q) as u32;
        let (all, mut end): (Vec<u32>, _) =
            ((0..1536).map(sum).collect(), ask(&mut w, b"m", &on(&seen, 0, &v.top)));
        for stage in 0..3 {
            assert!(end.is_ok());
            end = ask(&mut w, b"m", &on(&seen, 0, &bytes(&all[512 * stage..][..512])));
        }
        assert_eq!(end.err(), (count > 55).then_some(Abort::Order));
    }
}

/// The chance that all places of a range pass, if the opened values are uniform.
fn chance(places: std::ops::Range<usize>, passing: impl Fn(usize) -> f64) -> f64 {
    places.map(|l| passing(l) / Q as f64).product()
}

/// Passes of each step, against the windows and, for the hints, against the rates of the cost scripts
/// (price in _plain_cores.py and nunatak_cores_costs.py of code/calc/variants, whose outputs print one decimal less).
#[test]
fn each_step_passes_at_its_rate() {
    let run = |form: Form, f: usize, attempts: f64| {
        let (rules, all) = (Rules::new(form, f), ends(form, f, "steps", 10));
        let width = |l: usize| {
            let cases = (0..16 * 32).map(|i| (if rules.exact { i / 16 * 261_887 + i } else { 0 }, i % 16));
            let one = |(d, w1)| {
                let at = |low: i64| rules.block(l, d, w1, low);
                first(|x| !at(x)[1] || !at(x)[3]) - first(|x| at(x)[0] && at(x)[2])
            };
            cases.map(one).sum::<i64>() as f64 / 512.0
        };
        let widths: Vec<f64> =
            (0..rules.ranges.len()).map(|r| width(r * 512usize.div_ceil(rules.ranges.len()))).collect();
        let block = chance(0..512, |l| widths[l / 512usize.div_ceil(widths.len())]);
        let nonce = chance(0..1280, |l| (rules.nonce(l)[0][1] - rules.nonce(l)[0][0]) as f64);
        let hints = 1.0 / (attempts * block.powi(3) * nonce);
        let mut left = all.len() as f64;
        for (end, p) in [
            (End::Block(0), block),
            (End::Block(1), block),
            (End::Block(2), block),
            (End::Hints, hints),
            (End::Nonce, nonce),
        ] {
            let passed = left - all.iter().filter(|e| **e == end).count() as f64;
            println!("{form:?} {f} {end:?}: {passed} of {left}, predicted {p:.3}");
            assert!((passed - p * left).abs() < 4.0 * (left * p * (1.0 - p)).sqrt() + 1.0);
            left = passed;
        }
    };
    std::thread::scope(|scope| {
        let rows = [(2, 6.05, 5.49), (4, 7.65, 5.51), (6, 7.90, 5.43), (8, 6.74, 5.50)];
        for (form, f, attempts) in
            rows.into_iter().flat_map(|r| [(Form::Exact, r.0, r.1), (Form::Coarse, r.0, r.2)])
        {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(scope, move || run(form, f, attempts))
                .unwrap();
        }
    });
}
