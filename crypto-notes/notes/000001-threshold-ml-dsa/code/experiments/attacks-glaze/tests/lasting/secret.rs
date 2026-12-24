//! Two long keys give the own secret, and the own secret opens samples.
use moulin_mpc::ring::I192;
use real::inner::{Label, Vectors, inner};
use real::params::COLUMNS;
use real::wide::{Modulus, reduce};

/// A long key is the digit times the own secret less a tag, so a column with two digits shows the own secret. Each
/// side holds digits and long keys.
pub fn own<T: Copy + Into<i64>>(a: (&[i32], &[T]), b: (&[i32], &[T])) -> Vec<i32> {
    let (c, n) = ((0..COLUMNS).find(|&c| a.0[c] != b.0[c]).expect("two digits"), a.1.len() / COLUMNS);
    let entry = |x: usize| (a.1[x].into() - b.1[x].into()) / (a.0[c] - b.0[c]) as i64;
    (n * c..n * (c + 1)).map(|x| entry(x).clamp(-256, 255) as i32).collect()
}

/// The values under samples at the first places of a label: each sample less its product with the own secret, rounded
/// to a cell.
pub fn open<M: Modulus>(label: &Label, own: &[i32], samples: &[I192]) -> Vec<M> {
    let public = Vectors::new(label, own.len() / 256, 0, samples.len());
    let held = inner(&public, &[public.all()], own);
    let near = |v: usize| samples[v].shl(M::CUT).add(I192::pow2(M::CUT - 1)).add(M::CELL.shr(1)).sub(held[v]);
    (0..samples.len()).map(|v| M::split(reduce(near(v))).0).collect()
}
