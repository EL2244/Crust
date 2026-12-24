use super::*;
use crate::gates::clear::Clear;
use crate::gates::{every, onehot};
use crate::profile::G;
use mldsa::keccak::Stream;
use mldsa::ring;
use seed_engine::{fq, hash};

const P: u32 = fp::MOD;
/// f and the preparers of each code.
const CODES: [(usize, usize); 10] =
    [(1, 3), (2, 5), (3, 7), (4, 9), (8, 17), (8, 25), (12, 25), (5, 11), (6, 13), (7, 15)];

fn codes() -> Vec<Code> {
    CODES.iter().map(|&(f, m)| Code::of(f, m).unwrap()).collect()
}

fn coins(label: &str) -> Stream {
    hash::oracle("yedoma/test", &[label.as_bytes()])
}

fn draw(s: &mut Stream, count: usize) -> Vec<u32> {
    let mut b = vec![0; 4 * count];
    s.squeeze(&mut b);
    b.chunks(4).map(|x| u32::from_le_bytes(x.try_into().unwrap())).collect()
}

/// Repeats the first values until each group of lines is full.
fn filled(code: &Code, mut values: Vec<u32>) -> Vec<u32> {
    for i in 0..values.len().next_multiple_of(code.lines()) - values.len() {
        values.push(values[i]);
    }
    values
}

/// Words whose residues sum to the targets. Dealers enter random numbers, the largest, zeros and second names.
fn enter(c: &mut Clear, code: &Code, targets: &[u32], m: u32, s: &mut Stream) -> Vec<Vec<usize>> {
    let words = numbers(code, targets, m, s);
    words.iter().map(|w| c.inputs(w, if m == Q { 23 } else { 10 }, 1)).collect()
}

fn numbers(code: &Code, targets: &[u32], m: u32, s: &mut Stream) -> Vec<Vec<u64>> {
    let (n, top) = (targets.len(), m.next_power_of_two() - 1);
    let (groups, modes) = (n / code.lines(), draw(s, n));
    let last = if code.lines() == 1 { code.words() - 1 } else { 0 };
    let pick = |l: usize, x: u32| [top, 0, top * (x >> 31), x & top][(modes[l % groups] as usize % 8).min(3)];
    let mut words: Vec<Vec<u32>> = (0..code.words())
        .map(|_| draw(s, n).iter().enumerate().map(|(l, &x)| pick(l, x)).collect())
        .collect();
    words[last].fill(0);
    let reduced: Vec<Vec<u32>> = words.iter().map(|w| w.iter().map(|x| x % m).collect()).collect();
    let sums = mix(code, &reduced.into_iter().map(Secret::new).collect::<Vec<_>>(), m);
    for l in 0..n {
        let rest = (targets[l] + m - sums[l]) % m;
        let second = code.lines() > 1 && rest + m <= top && modes[l] >> 31 == 1;
        words[last][l] = rest + m * second as u32;
    }
    words.iter().map(|w| w.iter().map(|&x| x as u64).collect()).collect()
}

/// Values near all ends that the circuits meet, and some random ones.
fn edges() -> Vec<u32> {
    let ranges =
        [0..150_000, Q - 20_000..Q, (1 << 20) - 9000..(1 << 20) + 600, (7 << 20) - 9000..(7 << 20) - 7000];
    ranges.into_iter().flatten().chain(draw(&mut coins("edges"), 50_000).iter().map(|x| x % Q)).collect()
}

/// All residues for three codes, and else the edges, in runs.
fn cases(code: &Code) -> Vec<Vec<u32>> {
    let all = [0, 1, 3].iter().any(|&i| codes()[i] == *code);
    let values = if all { (0..Q).collect() } else { edges() };
    values.chunks(1 << 15).map(|x| filled(code, x.to_vec())).collect()
}

fn less(values: &[u32], constant: u32, m: u32) -> Vec<u32> {
    values.iter().map(|x| (x + m - constant) % m).collect()
}

/// Wrong lanes of the rounding on these x, and the circuit.
fn round(code: &Code, x: &[u32], fault: Option<usize>, s: &mut Stream) -> (usize, Clear, Rounded<Clear>) {
    let (mut c, mut words) =
        (Clear { fault, ..Clear::default() }, numbers(code, &less(x, rounding_constant(code), Q), Q, s));
    if code.lines() == 1 {
        words.last_mut().unwrap().iter_mut().for_each(|v| *v = last_word(code, *v as u32) as u64);
    }
    // The word that absorbs the difference comes last.
    let late = |i| (code.lines() == 1 || i == 0) as usize * 100;
    let words: Vec<_> = words.iter().enumerate().map(|(i, w)| c.inputs(w, 23, late(i))).collect();
    let out = rounding(&mut c, code, &words);
    let (w1, low, sixteenth) = (c.numbers(&out.w1), c.numbers(&out.payload[..9]), fq::inverse(16));
    let wrong = |l: &usize| {
        let (high, rest) =
            mldsa::round::decompose(mldsa::Set::MlDsa65, ring::mul(ring::sub(Q / 2, x[*l]), sixteenth));
        let (lone, kappa) = (x[*l] == Q - 1, G as i32 / 2 - rest);
        let near = x[*l] < 8192 || x[*l] >= Q - 8193;
        let distance = if lone { -1 } else { kappa - G as i32 * (x[*l] >= 8192) as i32 };
        let [b4, side] = [9, 10].map(|i| c.bits(out.payload[i])[*l] as i32);
        w1[*l] as u32 != if lone { 15 } else { high }
            || (c.bits(out.flag)[*l] == 1) != near
            || (near && low[*l] as i32 - b4 - 512 * side != distance)
    };
    ((0..x.len()).filter(wrong).count(), c, out)
}

/// Wrong lanes of the nonce circuit on these sums, and the circuit.
fn nonces(code: &Code, sums: &[u32], fault: Option<usize>, s: &mut Stream) -> (usize, Clear, Nonce<Clear>) {
    let mut c = Clear { fault, ..Clear::default() };
    let off = (nonce_constant(code) + Q - if code.lines() == 1 { nonce_constant(code) } else { GAP }) % Q;
    let words = enter(&mut c, code, &less(sums, off, Q), Q, s);
    let out = nonce(&mut c, code, &words);
    let (near, payload) = flag(&mut c, &out.digits);
    let (h, u, low) = (c.numbers(&out.top), c.numbers(&out.digits), c.numbers(&payload));
    let wrong = |l: &usize| {
        let want = (sums[*l] + (nonce_constant(code) + Q - off) % Q) as u64;
        let (top, rest) = (want >> 20 & 7, want % (1 << 20));
        let close = rest < 512 || rest >= (1 << 20) - 512;
        h[*l] != top
            || (top > 0 && (u[*l] != rest || (c.bits(near)[*l] == 1) != close))
            || (top > 0 && low[*l] != rest % 512 + 512 * (rest >> 19))
    };
    ((0..sums.len()).filter(wrong).count(), c, out)
}

/// Wrong lanes of the digit circuit on all residues, with a further word of four bits if four is set.
fn digits(code: &Code, four: bool, fault: Option<usize>, s: &mut Stream) -> (usize, Clear, Digit<Clear>) {
    let (mut c, sums) =
        (Clear { fault, ..Clear::default() }, filled(code, (0..40 * P).map(|i| i % P).collect()));
    let extra: Vec<u64> = draw(s, sums.len()).iter().map(|x| (x % 16 * four as u32) as u64).collect();
    let shifted: Vec<u32> = (0..sums.len()).map(|l| (sums[l] + P - extra[l] as u32) % P).collect();
    let words = enter(&mut c, code, &less(&shifted, (short_constant(code) + P - 3) % P, P), P, s);
    let further = vec![(c.inputs(&extra, 4, 1), 15); four as usize];
    let out = digit(&mut c, code, &words, &further);
    let (low, top) = (c.numbers(&out.digits), c.numbers(&out.top));
    let wrong = |l: &usize| {
        let want = sums[*l] as u64 + 3;
        top[*l] != want >> 6 || (top[*l] > 0 && low[*l] != want % 64)
    };
    ((0..sums.len()).filter(wrong).count(), c, out)
}

/// Wrong lanes of the mask circuit on all distances, in both forms that the rounding gives. A nonce has b_4 = 1.
fn masks(code: &Code, kind: Kind, fault: Option<usize>, s: &mut Stream) -> (usize, Clear, Vec<usize>) {
    let (mut c, big) =
        (Clear { fault, ..Clear::default() }, filled(code, (0..40 * 1024).map(|i| i % 1024).collect()));
    let (n, low) = (big.len(), kind == Kind::Low);
    let (sums, coin): (Vec<u32>, _) = (draw(s, n).iter().map(|x| x % P).collect(), draw(s, n));
    let b4 = |l: usize| (low && (512..1023).contains(&big[l]) && coin[l] % 2 == 1) as u32;
    let pack = |l| ((big[l] + b4(l)) % 512) | ((b4(l) | !low as u32) << 9) | (((big[l] < 512) as u32) << 10);
    let payload = c.inputs(&(0..n).map(|l| pack(l) as u64).collect::<Vec<_>>(), 11, 0);
    let words = enter(&mut c, code, &sums, P, s);
    let out = mask(&mut c, code, &words, &payload);
    let got = c.numbers(&out);
    let wrong = |l: &usize| {
        let (a, zeta) =
            (big[*l] + P - 511 - low as u32, 3 * P - sums[*l] - short_constant(code) - mask_constant(kind));
        got[*l] >= 1088 || got[*l] as u32 % P != (a + 3 * P - zeta) % P
    };
    ((0..n).filter(wrong).count(), c, out)
}

/// Wrong lanes of the bits of W.
fn keys(code: &Code, fault: Option<usize>, s: &mut Stream) -> (usize, Clear, Vec<usize>) {
    let ends = [0, (1 << 20) - 1, 0x88888].into_iter().cycle().take(300);
    let (mut c, w) = (
        Clear { fault, ..Clear::default() },
        ends.chain(draw(s, 20_000).iter().map(|x| x % (1 << 20))).collect(),
    );
    let w = filled(code, w);
    let words = enter(&mut c, code, &less(&w, key_constant(code), Q), Q, s);
    let out = key_bits(&mut c, code, &words);
    let got = c.numbers(&out);
    ((0..w.len()).filter(|&l| got[l] != w[l] as u64).count(), c, out)
}

#[test]
fn the_rounding_is_that_of_decompose() {
    for code in codes() {
        let s = &mut coins("rounding");
        assert_eq!(cases(&code).iter().map(|x| round(&code, x, None, s).0).sum::<usize>(), 0, "{code:?}");
    }
}

#[test]
fn top_digits_and_flag_of_a_nonce_follow_from_the_residue() {
    for code in codes() {
        let s = &mut coins("nonce");
        assert_eq!(cases(&code).iter().map(|x| nonces(&code, x, None, s).0).sum::<usize>(), 0, "{code:?}");
    }
}

#[test]
fn digits_masks_and_key_bits_follow_from_the_residue() {
    for code in codes() {
        let s = &mut coins("short");
        let both = digits(&code, false, None, s).0 + digits(&code, true, None, s).0;
        let all = both + masks(&code, Kind::Low, None, s).0 + masks(&code, Kind::Kept, None, s).0;
        assert_eq!(all + keys(&code, None, s).0, 0, "{code:?}");
    }
}

/// The kept places whose products can be left out with no wrong lane.
fn idle<T>(run: &dyn Fn(Option<usize>) -> (usize, Clear, T)) -> Vec<usize> {
    (0..run(None).1.places).filter(|&i| run(Some(i)).0 == 0).collect()
}

#[test]
fn each_planted_fault_shows() {
    let few: Vec<u32> = edges().into_iter().step_by(23).chain(Q - 40..Q).chain(0..40).collect();
    for code in [0, 1, 2, 3].map(|i| codes()[i]) {
        let x: Vec<u32> =
            filled(&code, few.iter().chain(&[Q - 1; 64]).cycle().take(2 * few.len()).copied().collect());
        let s = || coins("faults");
        let none = [
            idle(&|f| round(&code, &x, f, &mut s())),
            idle(&|f| nonces(&code, &x, f, &mut s())),
            idle(&|f| digits(&code, true, f, &mut s())),
            idle(&|f| masks(&code, Kind::Low, f, &mut s())),
            idle(&|f| keys(&code, f, &mut s())),
        ];
        // A few carries matter only for dropped digits, or above the range of W.
        assert!(
            [0, 0, 3, 0, 1].iter().zip(&none).all(|(&most, idle)| idle.len() <= most),
            "{code:?} {none:?}"
        );
    }
}

/// Kept bits for a line, as in the table of codes, and bounds on the last rounds, from inputs in round 1.
#[test]
fn counts_are_those_of_the_specification() {
    let nonce_bits = [30, 53, 77, 91, 117, 117, 144, 117, 117, 117];
    let (rounded, short) =
        ([51, 79, 103, 105, 132, 132, 160, 132, 132, 132], [19, 31, 41, 44, 58, 58, 73, 58, 58, 58]);
    let last =
        [[29, 39, 44], [29, 42, 47], [30, 42, 47], [47, 43, 48], [47, 44, 49], [47, 44, 49], [47, 45, 50]];
    for (i, code) in codes().iter().enumerate() {
        let (x, s) = (vec![5; code.lines()], &mut coins("counts"));
        let ((_, a, n), (_, b, r), d) =
            (nonces(code, &x, None, s), round(code, &x, None, s), digits(code, false, None, s).1);
        let end = r.w1.iter().chain(&r.payload).map(|&w| b.ready(w)).max().unwrap();
        let each = |c: &Clear| c.kept / c.count(0);
        assert_eq!([each(&a) - 9, each(&b), each(&d)], [nonce_bits[i], rounded[i], short[i]], "{code:?}");
        let got = [a.ready(n.top[2]), b.ready(r.flag) - 99, end - 99];
        assert!((0..3).all(|k| got[k] <= last[if i < 7 { i } else { 4 }][k]), "{code:?} {got:?}");
        let masked = each(&masks(code, Kind::Low, None, s).1);
        assert_eq!(masked, [33, 42, 55, 55, 69, 69, 84][if i < 7 { i } else { 4 }]);
    }
}

/// The rank modulo m of some columns.
fn rank(mut columns: Vec<Vec<u32>>, m: u32) -> usize {
    let inverse = |x| if m == Q { fq::inverse(x) } else { fp::inverse(x) };
    let mut done = 0;
    for row in 0..columns[0].len() {
        if let Some(at) = (done..columns.len()).find(|&k| columns[k][row] != 0) {
            columns.swap(done, at);
            let (pivot, scale) = (columns[done].clone(), inverse(columns[done][row]) as u64);
            for other in &mut columns[done + 1..] {
                let factor = m as u64 - other[row] as u64 * scale % m as u64;
                (row..pivot.len()).for_each(|i| {
                    other[i] = ((other[i] as u64 + factor * pivot[i] as u64) % m as u64) as u32
                });
            }
            done += 1;
        }
    }
    done
}

/// The sets of f dealers, one for each class under turning, off which the rank is not full. Rows where an honest
/// dealer has its entry of x_1 need no test.
fn short_ranks(code: &Code, f: usize, m: u32, spoil: bool) -> usize {
    let size = code.lines();
    let column = |w: usize, d: usize| {
        let unit = |i| (0..size).map(|l| (i == w && l == d) as u32).collect::<Vec<_>>();
        let words: Vec<_> = (0..code.words()).map(unit).collect();
        let mut out = mix(code, &words.into_iter().map(Secret::new).collect::<Vec<_>>(), m);
        let first = (0..size).map(|i| (i + d) % size).find(|&i| out[i] != 0).unwrap();
        out[first] *= !spoil as u32;
        out
    };
    let all: Vec<_> = (1..code.words())
        .flat_map(|w| (0..size).map(move |d| (w, d)))
        .map(|(w, d)| (d, column(w, d)))
        .collect();
    let fails = |set: &u32| {
        let cut = |x: &Vec<u32>| (0..size).filter(|i| set >> i & 1 == 1).map(|i| x[i]).collect();
        rank(all.iter().filter(|(d, _)| set >> d & 1 == 0).map(|(_, x)| cut(x)).collect(), m) < f
    };
    let least = |set: &u32| (1..size).all(|k| (set >> k | set << (size - k)) & ((1 << size) - 1) >= *set);
    seed_engine::keys::sets(size - 1, f - 1, 0)
        .into_iter()
        .map(|u| u << 1 | 1)
        .filter(least)
        .filter(fails)
        .count()
}

#[test]
fn codes_have_full_rank_off_each_set() {
    for i in 3..CODES.len() {
        for m in [Q, P] {
            assert_eq!(short_ranks(&codes()[i], CODES[i].0, m, false), 0);
        }
    }
    assert!(short_ranks(&codes()[4], 8, Q, true) > 0);
    let Code::Circulant(mut moved) = codes()[5] else { panic!("a circulant code") };
    moved.shift += 1;
    assert!(short_ranks(&Code::Circulant(moved), 8, P, false) > 0);
}

#[test]
fn small_circuits_add_and_select() {
    let (mut c, s) = (Clear::default(), &mut coins("small"));
    let values: Vec<Vec<u64>> =
        (0..5).map(|_| draw(s, 500).iter().map(|&x| x as u64 % 64).collect()).collect();
    let words: Vec<_> = values.iter().map(|v| word(&c.inputs(v, 6, 0), 63)).collect();
    for (count, top) in [(5, Top::Joined), (3, Top::Joined), (5, Top::Spilled), (1, Top::Whole)] {
        let mut all = columns(&words[..count], 0, 6);
        all[1].extend([Bit::One, Bit::Zero, Bit::One, Bit::One]);
        all[0].push(Bit::One);
        let (sum, over) = add(&mut c, &all, if top == Top::Whole { 7 } else { 6 }, top);
        let (sum, over) = (wires(&mut c, &sum, 500), wires(&mut c, &over, 500));
        let want = |l: usize| 7 + values[..count].iter().map(|v| v[l]).sum::<u64>();
        let carried = |l: usize| 64 * over.iter().map(|&w| c.bits(w)[l] as u64).sum::<u64>();
        let whole = top != Top::Joined;
        assert!(
            (0..500).all(|l| c.numbers(&sum)[l] + carried(l) == want(l) % if whole { 1 << 20 } else { 64 })
        );
    }
    let (root, bits) = (words[1].digits[0], &words[0].digits[..5]);
    let (hot, all) = (onehot(&mut c, bits, root), every(&mut c, bits));
    let (hot, all) = (wires(&mut c, &hot, 500), wire(&mut c, all, 500));
    let got = c.numbers(&hot);
    assert!((0..500).all(|l| got[l] == (values[1][l] & 1) << (values[0][l] % 32)));
    assert!((0..500).all(|l| c.bits(all)[l] == (values[0][l] % 32 == 31) as u8));
}
