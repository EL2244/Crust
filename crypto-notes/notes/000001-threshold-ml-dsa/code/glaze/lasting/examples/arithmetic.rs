//! Times the arithmetic of one session at 3,840 slots.
use glaze_lasting::code;
use glaze_lasting::deal;
use glaze_lasting::draws::Draws;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params;
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::zq::{self, Zq};
use moulin_mpc::toss::Coin;
use std::hint::black_box;
use std::time::Instant;

fn time<T>(name: &str, mut f: impl FnMut() -> T) {
    let mut best = f64::MAX;
    for _ in 0..7 {
        let start = Instant::now();
        black_box(f());
        best = best.min(start.elapsed().as_secs_f64());
    }
    println!("{name}: {:.2} ms", 1e3 * best);
}

fn main() {
    let (n, d) = (3_840, Draws::new(&[1; 64], &[2; 64]));
    let share = d.uniform_q("share", 0, 143_360).to_vec();
    time("uniform_q 143,360", || d.uniform_q("share", 0, 143_360));
    time("forward 560", || ring::forward(&mut share.clone()));
    time("backward 15", || ring::backward(&mut share[..n].to_vec()));
    time("vectors", || Vectors::new(&[1; 64], &[2; 64], 15, 32));
    let v = Vectors::new(&[1; 64], &[2; 64], 15, 32);
    time("inner", || v.inner(&share[..8_192]));
    time("quadratic", || v.quadratic(&share[8_192..]));
    time("adjoint", || v.adjoint(&share[..n]));
    let pairs = Pairs::new(&deal::members(17, 17, &[1; 32])[3], &Vec::from_iter(0..17));
    time("a pad among 17", || pairs.add_zero_q("pad", &[], &mut share[..n].to_vec()));
    time("noise", || d.chain("nz", 0, params::NOISE, n));
    time("product masks", || d.chain("pm", 0, params::PRODUCT, n));
    time("lift masks 97,000", || d.chain("w", 0, params::LIFT, 97_000));
    let toss = Coin::on([1; 64], 1, [2; 64]);
    time("matrix", || Matrix::read(&toss, n));
    let g = Matrix::read(&toss, n);
    time("K2", || g.short());
    time("G v", || g.times(&vec![1 << 50; n]));
    time("G^T chi", || g.back(&share[..48]));
    time("top bits", || share[..n].iter().map(|x| ring::top_bits(*x, 49)).sum::<u64>());
    time("dot 21,173", || zq::dot(&share[..21_173], &share[30_000..51_173]));
    let (mut a, mut b) = (vec![zq::four::Four::ZERO; 5_294], vec![zq::four::Four::ZERO; 5_294]);
    time("group 21,173", || zq::four::group(&share[..21_173], &mut a));
    zq::four::group(&share[30_000..51_173], &mut b);
    assert_eq!(zq::four::dot(&a, &b), zq::dot(&share[..21_173], &share[30_000..51_173]));
    time("dot on groups 21,173", || zq::four::dot(&a, &b));
    let table = code::encode(&share[..8_192]);
    time("encode", || code::encode(&share[..8_192]));
    time("encode in groups", || code::encode_grouped(&share[..8_192]));
    let five = Vec::from_iter((0..5).map(|l| code::encode_grouped(&share[8_192 * l..8_192 * (l + 1)])));
    time("one sum over lasting rows", || code::dots(&five[..1], &table));
    time("five sums", || code::dots(&five, &table));
    time("mul 100,000", || share[..100_000].iter().fold(Zq::ZERO, |s, x| s + *x * *x));
    let mut bytes = Vec::new();
    zq::pack(&share, &mut bytes);
    time("pack 143,360", || {
        let mut b = Vec::new();
        zq::pack(&share, &mut b);
        b
    });
    time("unpack 143,360", || zq::unpack(&bytes, share.len()));
}
