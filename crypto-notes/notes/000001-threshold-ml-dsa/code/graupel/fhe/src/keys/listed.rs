//! A key switch and the derivation of keys against Lean's relations Applies and Derives, with long integers, on
//! uniform values and on values near a tie of the rounding. The maps act on coefficients here.
use super::*;
use crate::bgv::{LEVELS, places};
use crate::circuit::BOTTOM;
use crate::kernel::{ROW, centred, invm, mulm};
use crate::plaintext::{DEGREE, row};
use crate::testing::{Rng, centred_values, near_ties};
use num_bigint::{BigInt, Sign};

fn pair(c: Halves, level: usize) -> Ciphertext {
    Ciphertext { c, level, factor: 1, e: 1, bound: None }
}

/// All keys, with uniform rows for those that a table holds and for the listed others.
fn uniform_keys(cx: &Context, r: &mut Rng, others: &[usize]) -> Vec<SwitchingKey> {
    let mut keys = empty_keys();
    for (at, key) in keys.iter_mut().enumerate() {
        if others.contains(&at) || DERIVED.iter().all(|d| d.key != at) {
            (0..key.starts.len()).for_each(|g| cx.put_row(key, g, r.halves(key.level, key.special)));
        }
    }
    keys
}

/// The coefficients modulo prime i of a limb in slots, whose words may be centred.
fn coefficients(cx: &Context, limb: &[u32], i: usize) -> Vec<u32> {
    let mut x = Vec::from_iter(limb.iter().map(|&w| (w as i32).rem_euclid(PRIMES[i] as i32) as u32));
    cx.kernels[i].intt(&mut x, invm(cx.kernels[i].r(), PRIMES[i]));
    x
}

/// The image under the map [e, a, b, c], which moves each element of the basis to another one, up to sign.
fn image(x: &[u32], map: Option<[usize; 4]>, p: u64) -> Vec<u32> {
    let ([e, a, b, c], mut out) = (map.unwrap_or([1, 0, 0, 0]), vec![0; DEGREE]);
    for (j, &x) in x.iter().enumerate() {
        let (r, power) = (j / ROW, j % ROW * e % 512);
        let value = if power < ROW { x } else { (p as u32 - x) % p as u32 };
        out[row(r / 60 + a, r / 10 + b, r + c) * ROW + power % ROW] = value;
    }
    out
}

/// The slots modulo prime i of the element with k times these coefficients.
fn in_slots(cx: &Context, x: &[BigInt], k: u64, i: usize) -> Vec<u32> {
    let times = |x: u32| mulm(x.into(), k, PRIMES[i]) as i64;
    cx.slots(&Vec::from_iter(residues(x, PRIMES[i]).into_iter().map(times)), &[i])
}

fn residues(x: &[BigInt], p: u64) -> Vec<u32> {
    x.iter().map(|x| u32::try_from((x % p + p) % p).unwrap()).collect()
}

fn centred_on(at: &[usize], limb: impl Fn(usize) -> Vec<u32> + Sync) -> Vec<BigInt> {
    let limbs: Vec<Vec<u32>> = at.par_iter().map(|&i| limb(i)).collect();
    centred_values(&limbs.concat(), &Vec::from_iter(at.iter().map(|&i| PRIMES[i])))
}

fn product_of(at: &[usize], p: u64) -> u64 {
    product(at.iter().map(|&i| PRIMES[i]), p)
}

/// Whether M y = x - r on the kept primes, where M is the product of the primes that go and r is a value of x
/// modulo M that meets Rounded: the centred one, or near a tie its neighbour.
fn divides(
    [kept, gone]: [&[usize]; 2],
    x: impl Fn(usize) -> Vec<u32> + Sync,
    y: impl Fn(usize) -> Vec<u32> + Sync,
) -> bool {
    let misses = |i: usize, r: &[BigInt]| {
        let (p, m) = (PRIMES[i], product_of(gone, PRIMES[i]));
        let all = x(i).into_iter().zip(y(i)).zip(residues(r, p));
        let all = all.map(|((x, y), r)| [x, y, r].map(u64::from));
        Vec::from_iter(all.map(|[x, y, r]| (mulm(m, y, p) + r) % p != x))
    };
    let (mut r, m) =
        (centred_on(gone, &x), gone.iter().map(|&i| BigInt::from(PRIMES[i])).product::<BigInt>());
    let first = misses(kept[0], &r);
    for (r, _) in r.iter_mut().zip(first).filter(|x| x.1) {
        let other = if r.sign() == Sign::Plus { &*r - &m } else { &*r + &m };
        if other.magnitude() << 30 <= m.magnitude() * ((1u32 << 29) + 1) {
            *r = other;
        }
    }
    kept.par_iter().all(|&i| !misses(i, &r).contains(&true))
}

/// Lean's Applies: the centred digits of the image of c1 meet the rows of the key, the image of c0 joins times
/// all special primes of the key, and the sum is divided by them. With shift set, one digit is not centred.
/// Rounded also admits the neighbour of a digit near a tie, which this function refuses.
fn applies(cx: &Context, keys: &[SwitchingKey], at: usize, [a, b]: [&Ciphertext; 2], shift: bool) -> bool {
    let (key, level, special) = (&keys[at], a.level, places(0, keys[at].special));
    let moved = |s: usize, i: usize| image(&coefficients(cx, &a.c[s][i], i), SHAPES[at].map, PRIMES[i]);
    let mut digits = Vec::from_iter(key.digits(level).iter().map(|digit| centred_on(digit, |i| moved(1, i))));
    if shift {
        digits[0][7] += key.digits(level)[0].iter().map(|&i| BigInt::from(PRIMES[i])).product::<BigInt>();
    }
    let gathered = |s: usize, i: usize| {
        let (kernel, p, mut sum) = (&cx.kernels[i], PRIMES[i], vec![0; DEGREE]);
        for (digit, rows) in digits.iter().zip(&key.rows) {
            let (mut d, limb) = (residues(digit, p), if i < LEVELS { i } else { key.level + i - LEVELS });
            kernel.ntt(&mut d);
            let word = |&w: &u32| (w as i32).rem_euclid(p as i32) as u32;
            kernel.mac(&mut sum, &d, &Vec::from_iter(rows[s][limb].iter().map(word)));
        }
        kernel.intt(&mut sum, 1);
        if s == 0 && i < level {
            let times = product_of(&special, p);
            let add = |(y, x): (&mut u32, u32)| *y = ((u64::from(*y) + mulm(times, x.into(), p)) % p) as u32;
            sum.iter_mut().zip(moved(0, i)).for_each(add);
        }
        sum
    };
    let kept = places(level, 0);
    (0..2).all(|s| divides([&kept, &special], |i| gathered(s, i), |i| coefficients(cx, &b.c[s][i], i)))
}

/// The sources at their working levels and the 17 keys of the last stage, each on three inputs: a uniform pair,
/// a pair whose digits lie 2^-40 to 2^-25 of their modulus from a tie, and a pair whose digits are 1, 0, ..., 0,
/// so that the division drops the first row of the key, which lies at most 2^-25 from a tie.
#[test]
fn a_switch_with_all_special_primes_meets_applies() {
    let (cx, mut r) = (Context::new(), Rng(41));
    let last = [TO_OPENING, FROBENIUS, ROTATE, ROTATE + 1].into_iter().chain(ROTATE + 3..ROTATE_SOURCE);
    let mut keys = uniform_keys(&cx, &mut r, &Vec::from_iter(last.clone()));
    for key in keys.iter_mut().filter(|key| !key.rows.is_empty()) {
        let special = places(0, key.special);
        for half in &mut key.rows[0] {
            let ties = near_ties(&mut r, &special, 70);
            for (j, &i) in special.iter().enumerate() {
                let slots = in_slots(&cx, &ties, 1, i).into_iter().map(|w| centred(w.into(), PRIMES[i]));
                half[key.level + j].iter_mut().zip(slots).for_each(|(out, w)| *out = w);
            }
        }
    }
    assert_eq!(last.clone().count(), 17);
    let mut all =
        Vec::from_iter(DERIVED.iter().map(|d| (d.source, d.level)).chain(last.map(|key| (key, BOTTOM))));
    all.push((ROTATE_SOURCE, LEVELS));
    all.sort();
    all.dedup();
    let unit = Vec::from_iter((0..DEGREE).map(|j| -i64::from(j % ROW == 0)));
    for (key, level) in all {
        let mut inputs = [(); 3].map(|()| pair(r.halves(level, 0), level));
        for (g, digit) in keys[key].digits(level).iter().enumerate() {
            let ties = near_ties(&mut r, digit, 40);
            for &i in digit {
                inputs[1].c[1][i].copy_from_slice(&in_slots(&cx, &ties, 1, i));
                inputs[2].c[1][i].copy_from_slice(&if g == 0 {
                    cx.slots(&unit, &[i])
                } else {
                    vec![0; DEGREE]
                });
            }
        }
        for (n, a) in inputs.iter().enumerate() {
            let b = cx.apply(a, &keys[key]);
            assert!(applies(&cx, &keys, key, [a, &b], false), "key {key} at level {level}, input {n}");
            if keys[key].map.is_some() && [BOTTOM, LEVELS].contains(&level) {
                let hoisted = cx.apply_all(a, &[&keys[key]]).remove(0);
                assert!(hoisted.c == b.c, "key {key} on shared digits, input {n}");
            }
            if level == BOTTOM && n == 0 {
                assert!(!applies(&cx, &keys, key, [a, &b], true), "control: a digit that is not centred");
            }
        }
    }
}

/// Whether the row is c times the key's special primes, over the primes from the key's level up.
fn is_row(cx: &Context, c: &Ciphertext, key: &SwitchingKey, row: &Halves) -> bool {
    let (kept, special) = (places(key.level, key.special), places(0, key.special));
    let times = |s: usize, i: usize| match i < LEVELS {
        true => Vec::from_iter(
            coefficients(cx, &c.c[s][i], i)
                .iter()
                .map(|&x| mulm(x.into(), product_of(&special, PRIMES[i]), PRIMES[i]) as u32),
        ),
        false => vec![0; DEGREE],
    };
    let (top, limb) =
        (Vec::from_iter(key.level..c.level), |i: usize| if i < LEVELS { i } else { key.level + i - LEVELS });
    (0..2).all(|s| divides([&kept, &top], |i| times(s, i), |i| coefficients(cx, &row[s][limb(i)], i)))
}

#[test]
fn derived_rows_meet_derives() {
    let cx = Context::new();
    let (sources, mut keys) = (uniform_keys(&cx, &mut Rng(42), &[]), uniform_keys(&cx, &mut Rng(42), &[]));
    derive(&cx, &mut keys);
    let meets = |d: Derivation, g: usize| {
        let (key, top) = (&keys[d.key], Vec::from_iter(keys[d.key].level..d.level));
        // The pair (0, k), where k is the product of the top primes modulo the digit's primes, and else 0.
        let mut c = pair(zeros(d.level), d.level);
        for &i in &key.digits(key.level)[g] {
            let unit = Vec::from_iter((0..DEGREE).map(|j| -i64::from(j % ROW == 0)));
            c.c[1][i].copy_from_slice(&cx.slots(&unit, &[i]));
            cx.kernels[i].smul(&mut c.c[1][i], product_of(&top, PRIMES[i]));
        }
        (0..d.steps).for_each(|_| c = cx.apply(&c, &sources[d.source]));
        is_row(&cx, &c, key, &key.rows[g])
    };
    for d in DERIVED {
        assert_eq!(keys[d.key].rows.len(), keys[d.key].starts.len());
        assert!((0..keys[d.key].rows.len()).all(|g| meets(d, g)), "key {}", d.key);
    }
    let d = DERIVED[10];
    assert!(!meets(Derivation { steps: d.steps + 1, ..d }, 0), "control: one more step");
    assert!(!meets(Derivation { level: d.level - 1, ..d }, 0), "control: a lower working level");
    // The last division alone, where the part that it drops lies near a tie.
    let mut r = Rng(43);
    for d in DERIVED {
        let (key, mut c) = (&keys[d.key], pair(r.halves(d.level, 0), d.level));
        let (top, special) = (Vec::from_iter(key.level..d.level), places(0, key.special));
        for half in &mut c.c {
            let ties = near_ties(&mut r, &top, 70);
            for &i in &top {
                let over = invm(product_of(&special, PRIMES[i]), PRIMES[i]);
                half[i].copy_from_slice(&in_slots(&cx, &ties, over, i));
            }
        }
        assert!(is_row(&cx, &c, key, &cx.key_row(&c, key.level, key.special)), "key {}, near ties", d.key);
    }
}
