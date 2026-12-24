#![no_main]
//! Arithmetic versus plain integers, at every level of vector instructions.
use num_bigint::BigUint;
use sylvanite_core::fp_lanes::pow_all;
use sylvanite_core::params_ctx::F;
use sylvanite_core::params_prf::PRF_P;
use sylvanite_core::zq::AccVec;
use sylvanite_ct::cpu::{Level, limit};

fn big(w: &[u64]) -> BigUint {
    BigUint::from_bytes_le(&w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>())
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((cx, b)) = sylvanite_fuzz::context(data) else { return };
    let words: Vec<u64> = b.as_chunks().0.iter().map(|&c| u64::from_le_bytes(c)).collect();
    let (z, q, n) = (&cx.rg.zq, cx.s.q as u128, cx.s.deg);
    let reduced = |i: usize| words.get(i).map_or(0, |x| x % cx.s.q);
    let (x, y): (Vec<u64>, Vec<u64>) = (0..n).map(|i| (reduced(2 * i), reduced(2 * i + 1))).unzip();
    let mut product = vec![0; n];
    for (i, &a) in x.iter().enumerate().filter(|p| *p.1 != 0) {
        for (j, &c) in y.iter().enumerate() {
            let t = a as u128 * c as u128 % q;
            product[(i + j) % n] = (product[(i + j) % n] + if i + j < n { t } else { q - t }) % q;
        }
    }
    let p = big(&PRF_P);
    let (e, bases) = words.split_at(words.len().min(data[0] as usize >> 6));
    let bases: Vec<&[u64]> = bases.chunks(12).take(9).collect();
    let elements: Vec<_> = bases.iter().map(|w| cx.fc.from_wide(w)).collect();
    let value = |a: &F| BigUint::from_bytes_le(&cx.fc.to_bytes(a));
    for level in [Level::Base, Level::V3, Level::V4] {
        limit(level);
        let (mut u, mut v) = (x.clone(), y.clone());
        cx.rg.ntt_vec(&mut u);
        cx.rg.ntt_vec(&mut v);
        let mut w = cx.rg.scale(&u, &v);
        cx.rg.intt_vec(&mut w);
        assert!(w.iter().map(|&a| a as u128).eq(product.iter().copied()));
        let mut sums = AccVec::new(n);
        sums.mac(z, &x, &y);
        sums.axpy(z, y[0], &x);
        let want = x.iter().zip(&y).map(|(&a, &c)| (a as u128 * (c as u128 + y[0] as u128) % q) as u64);
        assert!(sums.finish(z).into_iter().eq(want));
        assert_eq!(z.dot(&x, &y) as u128, x.iter().zip(&y).map(|(&a, &c)| a as u128 * c as u128 % q).sum::<u128>() % q);
        for (a, w) in pow_all(&cx.fc, &elements, e).iter().zip(&bases) {
            assert_eq!(value(a), big(w).modpow(&big(e), &p));
        }
    }
    for (a, c) in elements.iter().zip(elements.iter().rev()) {
        assert_eq!(value(&cx.fc.mul(a, c)), value(a) * value(c) % &p);
        assert_eq!(value(&cx.fc.add(a, &cx.fc.neg(c))), (value(a) + &p - value(c)) % &p);
    }
});
