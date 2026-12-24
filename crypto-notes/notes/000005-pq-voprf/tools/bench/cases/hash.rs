use super::sc::params::HW;
use super::sc::{keccak, merkle, xof, xof::Xof};
use crate::{Case, sum, words};

pub const CASES: &[Case] = &[
    ("keccak f1600", || {
        let mut s = [1u64; 25];
        Box::new(move || {
            keccak::f1600(&mut s);
            sum(&s)
        })
    }),
    ("keccak f1600 x4", || {
        let mut s = [[1u64, 2, 3, 4]; 25];
        Box::new(move || {
            keccak::f1600x4(&mut s);
            sum(s.as_flattened())
        })
    }),
    ("stream 64 KiB", || {
        let mut out = vec![0u64; 8192];
        Box::new(move || {
            xof::Stream::new(1, &[7; HW], 3).fill(&mut out);
            sum(&out)
        })
    }),
    ("merkle build 2^14", || {
        let w = words(6 << 15, 1);
        let mut t: Vec<xof::Digest> = w.chunks(6).map(|c| c.try_into().unwrap()).collect();
        Box::new(move || {
            merkle::build(5, &mut t);
            sum(&t[1])
        })
    }),
];
