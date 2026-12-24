use super::*;
use crate::params::{PARAM_SETS, WIDE_SMALL};

fn noise(seed: u64, count: usize) -> Vec<Fp> {
    crate::hash::g("noise", &[&seed.to_le_bytes()]).values(count).to_vec()
}

fn dot(x: &[Fp], y: &[Fp]) -> Fp {
    x.iter().zip(y).fold(Fp::ZERO, |sum, (&a, &b)| sum + a * b)
}

/// A polynomial product of Z[X]/(X^256 + 1) over the integers, in i128.
fn product(a: &[i64], b: &[i64]) -> Vec<i128> {
    let mut out = vec![0i128; N];
    for i in 0..N {
        for j in 0..N {
            let term = a[i] as i128 * b[j] as i128;
            if i + j < N { out[i + j] += term } else { out[i + j - N] -= term }
        }
    }
    out
}

fn small(seed: u64, count: usize, top: i64) -> Vec<i64> {
    noise(seed, count).iter().map(|x| (x.value() % (2 * top as u64 + 1)) as i64 - top).collect()
}

#[test]
fn the_factors_give_v_on_held_values() {
    for params in &PARAM_SETS {
        // A challenge, x_int, s split as m + d over the integers, and e and r.
        let c: [i64; N] = small(1, N, 1).try_into().unwrap();
        let self_product = product(&c, &crate::ntt::conj(&c));
        let cc: [i64; N] = core::array::from_fn(|k| self_product[k] as i64);
        let x_int = small(2, COORDINATES, 3_000_000);
        let (sm, d) = (small(3, COORDINATES, 1 << 30), small(4, COORDINATES, 1 << 30));
        let s: Vec<i64> = sm.iter().zip(&d).map(|(a, b)| a + b).collect();
        let (e, r) = (12_345_678_901, 9_876_543_210_987);
        // u = cross(x_int, s) over the integers.
        let cross = |s: &[i64]| {
            let mut u = vec![0i128; N];
            for b in 0..POLYNOMIALS {
                let part = product(&x_int[N * b..][..N], &crate::ntt::conj(&s[N * b..][..N]));
                u.iter_mut().zip(part).for_each(|(u, x)| *u += params.scale(b) as i128 * x);
            }
            u
        };
        let reduce = |x: i128| Fp::small(x.rem_euclid(Fp::MODULUS as i128) as i64);
        let (u, um) = (cross(&s), cross(&sm));
        let gram = small(5, 128, 1 << 20);
        let u_mod: Vec<i64> = u.iter().map(|&x| reduce(x).value() as i64).collect();
        let cu: i128 = (0..N).map(|i| c[i] as i128 * u_mod[i] as i128).sum();
        let grams: i128 = (1..128).map(|i| cc[i] as i128 * gram[i] as i128).sum();
        let want =
            reduce(-12 * cu - 12 * cc[0] as i128 * gram[0] as i128 - 24 * grams + e as i128 + r as i128);
        assert!(plain(&c, &cc, &u_mod, &gram, e, r) == want);
        // The held values, and the public input.
        let slots_of = |x: Vec<Fp>| {
            let mut x = x;
            x.chunks_mut(N).for_each(ntt::forward);
            x
        };
        let mut tied = slots_of(x_int.iter().map(|&x| Fp::small(x)).collect());
        tied.extend(slots_of(um.iter().map(|&x| reduce(x)).collect()));
        tied.extend(gram.iter().map(|&x| Fp::small(x)));
        tied.push(Fp::small(e as i64) + Fp::small(r as i64));
        let d_slots = slots_of(d.iter().map(|&x| Fp::small(x)).collect());
        let found = factors(params, &c, &cc, &d_slots);
        assert_eq!(found.len(), MASKED_NOISE + 1);
        assert!(dot(&found, &tied) == want, "set {}", params.id);
        // Control: the slots of d in their own order, not reversed, miss v.
        let reversed: Vec<Fp> = d_slots.chunks(N).flat_map(|p| p.iter().rev().copied()).collect();
        assert!(dot(&factors(params, &c, &cc, &reversed), &tied) != want);
    }
}

#[test]
fn a_cell_is_admitted_when_each_of_its_values_puts_v_less_it_in_the_window() {
    let p = Fp::MODULUS;
    for params in &PARAM_SETS {
        let [wlo, whi] = params.window;
        let inside = |v: u64, r: u64| (wlo..whi).contains(&((v + p - r) % p));
        let mut values = vec![0, 1, p - 1, wlo, whi, whi - 1, wlo + p - 1];
        for j in 0..CELLS {
            let [lo, hi] = ends(j);
            values.extend([wlo + hi, wlo + hi - 1, whi + lo - 1, whi + lo, lo, hi, lo + 5].map(|x| x % p));
        }
        values.extend(noise(41, 300).iter().map(|x| x.value()));
        let (mut naive_wrong, whole_cells) = (0, ((whi - wlo) >> 37) as usize);
        for v in values {
            let cells = admitted(params, Fp::small(v as i64));
            for (j, &admitted) in cells.iter().enumerate() {
                let [lo, hi] = ends(j);
                // As r runs up the cell, v - r runs down an arc of the field. The arc passes 0, which lies outside the
                // window, exactly when r = v is in the cell; else it is the range between its ends.
                let whole = !(lo..=hi).contains(&v) && inside(v, lo) && inside(v, hi);
                assert_eq!(admitted, whole, "set {}, v {v}, cell {j}", params.id);
                let [up, down] = [lo, hi].map(|end| (v + p - end) % p);
                naive_wrong += ((wlo <= down && up < whi) != whole) as usize;
            }
            let count = cells.iter().filter(|&&a| a).count();
            assert!(
                (whole_cells - 2..=whole_cells + 2).contains(&count),
                "set {}, v {v}: {count} cells",
                params.id
            );
        }
        // Control: a test without down <= up admits cells whose arc wraps past 0.
        assert!(naive_wrong > 0, "set {}", params.id);
    }
    assert_eq!((ends(119)[1], cell(Fp::MODULUS - 1)), (Fp::MODULUS - 1, 119));
}

#[test]
fn the_test_meets_the_check_figures_of_another_program() {
    let params = &WIDE_SMALL;
    let cells = |v: u64| {
        let admitted = admitted(params, Fp::small(v as i64));
        (0..CELLS).filter(|&j| admitted[j]).collect::<Vec<_>>()
    };
    let range = |a: usize, b: usize| (a..=b).collect::<Vec<_>>();
    assert_eq!(cells(0), range(39, 110));
    assert_eq!(cells(Fp::MODULUS - 1), range(39, 110));
    let wrapped = [range(0, 4), range(52, 119)].concat();
    assert_eq!(cells(params.window[0] + 5 * (1 << 37) + 7), wrapped);
    let whole = |params: &crate::params::Params| ((params.window[1] - params.window[0]) >> 37) as usize;
    assert_eq!(whole(&WIDE_SMALL), 73);
    let other = crate::params::Params { window: [1_516_013_002_905, 10_380_283_139_127], ..WIDE_SMALL };
    assert_eq!(whole(&other), 64);
    assert_ne!((0..CELLS).filter(|&j| admitted(&other, Fp::ZERO)[j]).collect::<Vec<_>>(), range(39, 110));
}

#[test]
fn each_form_of_the_gram_values_gives_one_v_and_one_key_test() {
    let mut rng = crate::clear::Rng::new(5);
    let c = crate::fips::ball(&[3; 48]);
    let (cc, d) = (crate::pick::self_product(&c), vec![Fp::ONE; COORDINATES]);
    for params in &PARAM_SETS {
        let s = crate::clear::key(params.key, &mut rng);
        let part = |first: bool| {
            let keeps = |i: usize| (i < N * crate::params::PART_1) == first;
            let own: Vec<i64> = (0..s.len()).map(|i| if keeps(i) { s[i] } else { 0 }).collect();
            crate::clear::gram(&own, &Params { scales: [1, 1], ..*params })
        };
        let (parts, whole) = ([part(true), part(false)], crate::clear::gram(&s, params));
        let stored = |form: Gram| -> Vec<Fp> {
            let [a, b] = form.weights(params);
            (0..128).map(|i| Fp::small(a * parts[0][i] + b * parts[1][i])).collect()
        };
        let term =
            |form, values: &[Fp]| Fp::dot(&factors_on(form, params, &c, &cc, &d)[GRAM..MASKED_NOISE], values);
        let want = plain(&c, &cc, &[0; N], &whole, 0, 0);
        let square = params.scales[0] * params.scales[0];
        for form in [Gram::Scaled, Gram::ScaleFree] {
            assert!(term(form, &stored(form)) == want, "set {}", params.id);
            let free = stored(form).into_iter().map(|x| (x * form.to_scale_free(params)).centred());
            assert!(free.eq(whole.iter().map(|x| x / square)), "set {}", params.id);
        }
        // Control: values of one form under the factors of the other miss v.
        assert!(term(Gram::Scaled, &stored(Gram::ScaleFree)) != want);
        assert!(term(Gram::ScaleFree, &stored(Gram::Scaled)) != want);
    }
}
