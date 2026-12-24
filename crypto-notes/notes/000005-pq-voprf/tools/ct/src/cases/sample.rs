use crate::{Case, Env};
use sylvanite_core::sample::*;

const LADDER: [(i64, i64); 3] = [(9, 1), (9, 8), (1, 84)];

fn gaussians(e: &mut Env) {
    let (coins, mut out) = (e.secrets(gauss_words(&LADDER, 33), |x| x), [0i64; 33]);
    e.run(|| gauss(&LADDER, &coins, &mut out));
    e.show(&out)
}

fn cosets(e: &mut Env) {
    let (coins, c) = (e.secrets(coset_words(&LADDER, 9), |x| x), e.secrets(9, |x| (x as u128) << 64 | x as u128));
    let mut out = [0i64; 9];
    e.run(|| coset(&LADDER, 6, &c, &coins, &mut out));
    e.show(&out)
}

fn small(e: &mut Env) {
    let (coins, mut a, mut b) = (e.words::<16>(), [0i64; 256], [0u64; 256]);
    e.run(|| (cbd2(&coins, &mut a), bits(&coins, &mut b)));
    e.show(&a);
    e.show(&b)
}

fn shuffled(e: &mut Env) {
    let (coins, mut v) = (e.words::<64>(), (0..64).collect::<Vec<u32>>());
    e.run(|| shuffle(&coins, &mut v));
    e.show(&v)
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: true };
    vec![c("gauss", gaussians as fn(&mut Env)), c("coset", cosets), c("cbd_bits", small), c("shuffle", shuffled)]
}
