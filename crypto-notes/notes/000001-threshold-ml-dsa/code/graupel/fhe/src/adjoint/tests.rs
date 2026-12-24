use super::*;
use crate::dealer::{Dealer, lock_row_linear};
use crate::table::{lock_rows, main_rows};
use crate::testing::Rng;

fn dot(w: &[u64], x: &[i64], p: u64) -> u64 {
    w.iter().zip(x).fold(0, |sum, (&w, &x)| (sum + mulm(w, x.rem_euclid(p as i64) as u64, p)) % p)
}

#[test]
fn the_weights_give_the_inner_product_with_each_error() {
    // Wide inputs on the first and last main row of each kind and lock rows 8 to 15. The control moves sk.
    let mut r = Rng(21);
    let mut wide = |count: usize| Vec::from_iter((0..count).map(|_| (r.word() >> 21) as i64 - (1 << 42)));
    let (mut main, square, ok) = (wide(DEGREE), wide(DEGREE), wide(opening::DEGREE));
    let (signing, gamma) = (wide(POLYS * ROW), wide(ROW / 2));
    let (keys, products) = (wide(LOCK_KEYS * LOCK_KEY_LEN), wide(LOCK_KEYS * opening::DEGREE));
    let (dealer, all) = (Dealer::linear(&main, &square, &ok, &signing, &gamma), main_rows());
    let edge = |i: usize| {
        i == 0 || i + 1 == all.len() || all[i - 1].kind != all[i].kind || all[i + 1].kind != all[i].kind
    };
    let kept = Vec::from_iter((0..all.len()).map(edge));
    let mut rows = Vec::from_iter(main_rows().into_iter().zip(kept).filter(|x| x.1).map(|x| x.0));
    rows.extend(lock_rows().into_iter().skip(8).take(8));
    let mut formed = Vec::new();
    for row in &rows {
        let c1 = Vec::from_iter(
            row.primes
                .iter()
                .flat_map(|&p| wide(row.count).into_iter().map(move |x| x.rem_euclid(p as i64) as u32)),
        );
        let error = Vec::from_iter(wide(row.count).iter().map(|x| x % 1_000));
        let c0 = if row.kind == RowKind::Lock {
            let (j, n) = (row.number / 4, opening::DEGREE);
            let mut c0 = lock_row_linear(
                row,
                &ok,
                &keys[j * LOCK_KEY_LEN..][..LOCK_KEY_LEN],
                &products[j * n..][..n],
                &c1,
            );
            for (at, x) in c0.iter_mut().enumerate() {
                *x = (*x as i64 + error[at % n]).rem_euclid(row.primes[at / n] as i64) as u32;
            }
            c0.to_vec()
        } else {
            dealer.stored(row, &c1, &error)
        };
        formed.push((c0, c1, error));
    }
    let adjoint = Adjoint::new();
    for p in [0, 4, 7, 8, 17, 28, 30, 33].map(|i| PRIMES[i]) {
        let eta = Vec::from_iter(wide(DEGREE).iter().map(|x| x.rem_euclid(p as i64) as u64));
        let (mut terms, mut due) = (Vec::new(), 0);
        for (row, (c0, c1, error)) in rows.iter().zip(&formed) {
            if let Some(limb) = row.primes.iter().position(|&x| x == p) {
                let (weight, quarter) = (wide(1)[0].rem_euclid(p as i64) as u64, row.number % 4);
                let halves = [c0, c1].map(|half| &half[limb * row.count..][..row.count]);
                let at = if row.count == DEGREE { 0 } else { quarter * row.count };
                due = (due + mulm(weight, dot(&eta[at..], error, p), p)) % p;
                terms.push(Term { row, weight, quarter, halves });
            }
        }
        let w = adjoint.pull_back(p, &eta, &terms);
        let rest =
            [(&w.square, &square), (&w.opening, &ok), (&w.lock_keys, &keys), (&w.lock_products, &products)];
        let rest = rest.into_iter().chain([(&w.signing, &signing), (&w.gamma, &gamma)]);
        let rest = rest.map(|(w, x)| dot(w, x, p)).sum::<u64>() + w.constant;
        assert_eq!((rest + dot(&w.main, &main, p)) % p, due, "prime {p}");
        main[5] += 1;
        assert_ne!((rest + dot(&w.main, &main, p)) % p, due);
        main[5] -= 1;
    }
}
