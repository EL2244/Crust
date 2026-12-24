use super::sc::params::{FP_BYTES, FP_LIMBS};
use super::sc::params_prf::PRF_P;
use super::sc::{self, fp::FpCtx, ntt, rs, suites, zq::Zq};
use crate::{Case, Run, sum, words};

fn psi(z: &Zq, logn: usize) -> u64 {
    (2..).map(|g| z.pow(g, (z.q - 1) >> (logn + 1))).find(|&p| z.pow(p, 1 << logn) == z.q - 1).unwrap()
}

fn reduced(z: &Zq, n: usize) -> Vec<u64> {
    words(n, 2).iter().map(|x| x % z.q).collect()
}

fn transform(q: u64, logn: usize, lanes: usize, inverse: bool) -> Run {
    let z = Zq::new(q);
    let t = ntt::Ntt::new(&z, logn, psi(&z, logn));
    let mut a = reduced(&z, lanes << logn);
    Box::new(move || {
        if inverse { t.inv(&z, &mut a) } else { t.fwd(&z, &mut a) }
        sum(&a)
    })
}

fn encode<const W: usize>(q: u64) -> Run {
    let z = Zq::new(q);
    let t = rs::coset_tw::<W>(&z, &ntt::roots(&z, 14, psi(&z, 14)), 7, 0);
    let row = reduced(&z, 100);
    let mut out = vec![[0u64; W]; 128];
    Box::new(move || {
        rs::rs_encode(&z, &t, &row, &mut out);
        sum(out.as_flattened())
    })
}

fn ctx() -> FpCtx<FP_LIMBS> {
    FpCtx::new(&PRF_P, FP_BYTES)
}

pub const CASES: &[Case] = &[
    ("ntt 256 P192T", || transform(suites::P192T.q, 8, 1, false)),
    ("ntt 512 V192", || transform(suites::V192.q, 9, 1, false)),
    ("intt 512 V192", || transform(suites::V192.q, 9, 1, true)),
    ("ntt 512 V192 x8", || transform(suites::V192.q, 9, 8, false)),
    ("rs 128x4 P192T", || encode::<4>(suites::P192T.q)),
    ("rs 128x4 V192", || encode::<4>(suites::V192.q)),
    ("rs 128x8 V192", || encode::<8>(suites::V192.q)),
    ("fp mul", || {
        let c = ctx();
        let mut x = c.from_wide(&words(12, 4));
        Box::new(move || {
            x = c.mul(&x, &c.c64);
            x.v[0] as u64
        })
    }),
    ("fp inv", || {
        let c = ctx();
        let mut x = c.from_wide(&words(12, 4));
        Box::new(move || {
            x = c.inv(&x);
            x.v[0] as u64
        })
    }),
    ("fp pow x8, one by one", || {
        let (c, e) = (ctx(), words(7, 5));
        let mut x: Vec<_> = (0..8).map(|i| c.from_wide(&words(12, i))).collect();
        Box::new(move || {
            x = x.iter().map(|y| c.pow_pub(y, &e)).collect();
            x.iter().fold(0, |h, y| h ^ y.v[0] as u64)
        })
    }),
    ("fp pow x8, lanes", || {
        let (c, e) = (ctx(), words(7, 5));
        let mut x: Vec<_> = (0..8).map(|i| c.from_wide(&words(12, i))).collect();
        Box::new(move || {
            x = sc::fp_lanes::pow_all(&c, &x, &e);
            x.iter().fold(0, |h, y| h ^ y.v[0] as u64)
        })
    }),
];
