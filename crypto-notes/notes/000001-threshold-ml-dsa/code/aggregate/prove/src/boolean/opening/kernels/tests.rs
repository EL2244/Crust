//! Each kernel against a plain form of its definition, on sizes at both sides of each switch of plan.
use super::*;
use crate::boolean::ntt::encode_slow;
use crate::boolean::tests::words;

/// Elements under a seed.
pub(in crate::boolean) fn drawn(seed: u8, n: usize) -> Vec<E> {
    words(seed, n * ED).as_chunks().0.iter().map(|x| E(*x)).collect()
}
pub(in crate::boolean) fn blocks(x: &[E]) -> Vec<E8> {
    x.chunks(8).map(E8::from_slice).collect()
}
/// Runs the test on one thread and on three.
pub(in crate::boolean) fn on_pools(test: impl Fn() + Sync) {
    for threads in [1, 3] {
        rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap().install(&test)
    }
}
/// The sum of the weights at the set bits of the words.
pub(in crate::boolean) fn at_bits(words: &[u64], weights: &[E]) -> E {
    (0..64 * words.len()).filter(|b| words[b / 64] >> (b % 64) & 1 == 1).map(|b| weights[b]).sum()
}
/// The message of a round on the top variable.
pub(in crate::boolean) fn message(w: &[E], f: &[E]) -> Pair {
    let h = w.len() / 2;
    ((0..h).map(|i| w[i] * f[i]).sum(), (0..h).map(|i| (w[i] + w[i + h]) * (f[i] + f[i + h])).sum())
}
/// The table with its top variable at r.
pub(in crate::boolean) fn bound(x: &[E], r: E) -> Vec<E> {
    let (low, high) = x.split_at(x.len() / 2);
    low.iter().zip(high).map(|(a, b)| (E::ONE + r) * *a + r * *b).collect()
}
/// Entry k is s times the product of x[b] over the set bits b of k.
fn products<T: Copy>(x: &[T], s: E) -> Vec<E>
where
    E: core::ops::Mul<T, Output = E>,
{
    let mut t = vec![s; 1 << x.len()];
    for k in 1..t.len() {
        t[k] = t[k & (k - 1)] * x[k.trailing_zeros() as usize]
    }
    t
}
fn squared(x: E, times: usize) -> E {
    (0..times).fold(x, |x, _| x * x)
}

#[test]
fn the_ring_switch_follows_its_sums() {
    let (coef, t) = (drawn(1, 64), drawn(2, 64));
    let images = linearised_images(&coef);
    assert_eq!(images.len(), E::BITS);
    for (k, image) in images.iter().enumerate() {
        let mut x = E(core::array::from_fn(|l| if l == k / 64 { 1 << (k % 64) } else { 0 }));
        let mut sum = E::ZERO;
        for c in &coef {
            (sum, x) = (sum + *c * x, x * x)
        }
        assert_eq!(*image, sum, "{k}");
    }
    for (i, sum) in twisted_sums(&t).iter().enumerate() {
        assert_eq!(*sum, (0..64).map(|s| squared(t[s], i) * K(1 << s)).sum(), "{i}");
    }
}
#[test]
fn columns_are_folded_by_their_weights() {
    on_pools(|| {
        for (count, n) in [(1, 8), (2, 64), (3, 504), (7, 512), (6, 1536)] {
            let (data, w) = (words(3, count * n), drawn(4, count + 1));
            let cols: Vec<&[u64]> = data.chunks(n).collect();
            let plain: Vec<E> = (0..n).map(|k| (0..count).map(|c| w[c] * K(cols[c][k])).sum()).collect();
            assert_eq!(to_scalars(&fold_columns(&cols, &w)), plain, "{count} {n}");
        }
    })
}
#[test]
fn weights_pass_through_the_linear_map() {
    let images = drawn(5, E::BITS);
    on_pools(|| {
        for (count, m) in [(1, 6), (2, 9), (3, 11)] {
            let (all, mu) = (drawn(6, count * m), drawn(7, count));
            let points: Vec<&[E]> = all.chunks(m).collect();
            let sum = |k: usize| points.iter().zip(&mu).map(|(p, u)| *u * eq_at(p, k)).sum::<E>();
            let plain: Vec<E> = (0..1 << m).map(|k| at_bits(&sum(k).0, &images)).collect();
            assert_eq!(to_scalars(&folded_weights(&points, &mu, &images)), plain, "{count} {m}");
        }
    })
}
#[test]
fn tables_of_eq_and_of_weighted_bits() {
    for m in [3, 4, 10] {
        let (p, scale) = (drawn(8, m), drawn(9, 1)[0]);
        let plain: Vec<E> = (0..1 << m).map(|k| scale * eq_at(&p, k)).collect();
        assert_eq!(to_scalars(&eq_table8(&p, scale)), plain, "{m}");
    }
    on_pools(|| {
        for (count, m) in [(0, 6), (1, 6), (3, 10)] {
            let (data, a, bits) = (words(10, count << m), drawn(11, count), drawn(12, 64));
            let cols: Vec<(&[u64], E)> = data.chunks(1 << m).zip(a).collect();
            let entry = |k: usize| cols.iter().map(|(c, a)| *a * at_bits(&c[k..=k], &bits)).sum();
            let plain: Vec<E> = (0..1 << m).map(entry).collect();
            assert_eq!(to_scalars(&weighted_bits(&cols, &bits, m)), plain, "{count} {m}");
        }
    })
}
#[test]
fn tensors_are_added_and_evaluated() {
    on_pools(|| {
        for m in [3, 9, 10, 14] {
            let (x, scale, old) = (drawn(13, m), drawn(14, 1)[0], drawn(15, 2 << m));
            let (tensor, mut w) = (products(&x, E::ONE), blocks(&old));
            let sum: E = old.iter().zip(&tensor).map(|(f, t)| *f * *t).sum();
            assert_eq!(eval_tensor(&w[..1 << (m - 3)], &x), sum, "{m}");
            // The blocks past the tensor stay as they are.
            add_tensor(&mut w, &x, scale);
            let entry = |(k, old): (usize, &E)| tensor.get(k).map_or(*old, |t| *old + scale * *t);
            assert_eq!(to_scalars(&w), old.iter().enumerate().map(entry).collect::<Vec<_>>(), "{m}");
        }
    })
}
#[test]
fn rounds_bind_the_top_variable() {
    on_pools(|| {
        for len in [2, 4, 256, 1024] {
            let (w, f, r) = (drawn(16, 8 * len), drawn(17, 8 * len), drawn(18, 1)[0]);
            assert_eq!(round_eval(&blocks(&w), &blocks(&f)), message(&w, &f), "{len}");
            let plain = (bound(&w, r), bound(&f, r));
            let half = |x: &[E8]| to_scalars(&x[..len / 2]);
            let (mut a, mut b) = (blocks(&w), blocks(&f));
            fold_top(&mut a, &mut b, r);
            assert_eq!((half(&a), half(&b)), plain, "{len}");
            if len >= 4 {
                let (mut a, mut b) = (blocks(&w), blocks(&f));
                assert_eq!(fold_and_eval(&mut a, &mut b, r), message(&plain.0, &plain.1), "{len}");
                assert_eq!((half(&a), half(&b)), plain, "{len}");
            }
        }
    })
}
/// The weights of the given rows of the code, added to a table.
fn with_rows(old: &[E], at: &[usize], coef: &[E]) -> Vec<E> {
    let (m, mut w) = (old.len().ilog2(), old.to_vec());
    for (j, c) in at.iter().zip(coef) {
        let x: Vec<K> = (0..m).map(|b| omega((j >> b) as u64)).collect();
        w.iter_mut().zip(products(&x, *c)).for_each(|(w, t)| *w += t)
    }
    w
}
#[test]
fn query_rows_are_rows_of_the_code() {
    let (m, r) = (6, 2);
    let (message, at, coef) = (words(19, 1 << m), [0, 1, 77, 255], drawn(20, 4));
    let (w, code) = (with_rows(&[E::ZERO; 64], &at, &coef), encode_slow(&message, r));
    let sum: E = w.iter().zip(&message).map(|(w, x)| *w * K(*x)).sum();
    assert_eq!(sum, at.iter().zip(&coef).map(|(j, c)| *c * K(code[*j])).sum());
}
#[test]
fn query_rows_are_added_with_the_tensor_and_the_message() {
    let cases =
        [(3, 1, 1), (4, 2, 5), (6, 0, 3), (7, 1, 200), (8, 2, 40), (10, 1, 3), (11, 3, 60), (12, 2, 9)];
    let mut messages = 0;
    for (m, r, count) in cases {
        let mut at: Vec<usize> = words(21, count).iter().map(|x| *x as usize % (1 << (m + r))).collect();
        // The first and the last row of the code, and one row twice.
        if count >= 5 {
            (at[0], at[1], at[2]) = ((1 << (m + r)) - 1, 0, at[3])
        }
        let (coef, old, f) = (drawn(22, count), drawn(23, 1 << m), drawn(24, 1 << m));
        let (x, scale, rows) = (drawn(25, m), drawn(26, 1)[0], with_rows(&old, &at, &coef));
        let both: Vec<E> = rows.iter().zip(products(&x, scale)).map(|(w, t)| *w + t).collect();
        let f8 = blocks(&f);
        // A message comes if the butterflies reach the top variable.
        let sent = m > 5 && count.next_power_of_two() > 1 << r;
        messages += usize::from(sent);
        on_pools(|| {
            let ways: [(Option<Beside>, &[E]); 3] =
                [(None, &rows), (Some((None, &f8)), &rows), (Some((Some((&x, scale)), &f8)), &both)];
            for (also, plain) in ways {
                let mut w = blocks(&old);
                let got = add_query_rows(&mut w, m, r, &at, &coef, also);
                assert_eq!(to_scalars(&w), plain, "{m} {r} {count}");
                assert_eq!(got, also.filter(|_| sent).map(|_| message(plain, &f)), "{m} {r} {count}");
            }
        })
    }
    assert!(0 < messages && messages < cases.len());
}
