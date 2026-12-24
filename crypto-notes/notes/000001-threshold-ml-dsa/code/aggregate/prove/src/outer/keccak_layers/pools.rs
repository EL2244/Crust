//! Pools of buffers that the layers reuse, so that repeated proofs touch no new pages.
use super::*;
use std::sync::Mutex;

/// The accumulators of 64 sums, eight for each limb. A lane of a lower layer takes grid::TW such arrays.
pub type Acc = [Z; 8 * ED];
/// The pool of accumulators.
pub static POOL_ACC: Mutex<Vec<Vec<Acc>>> = Mutex::new(Vec::new());
/// The pool of weights.
pub static POOL_WT: Mutex<Vec<Vec<grid::Wt>>> = Mutex::new(Vec::new());
/// The pool of affine byte maps.
pub static POOL_FM: Mutex<Vec<Vec<[[Z; ED]; 8]>>> = Mutex::new(Vec::new());
/// The six values of a row of a lower layer.
pub type Row = [E8; 6];
/// The pool of rows.
pub static POOL_ROW: Mutex<Vec<Vec<Row>>> = Mutex::new(Vec::new());
/// A buffer of n copies of zero from a pool of reused allocations, so that later calls touch no new pages.
pub fn take<T: Copy>(pool: &Mutex<Vec<Vec<T>>>, n: usize, zero: T) -> Vec<T> {
    let got = {
        let mut p = pool.lock().unwrap();
        p.iter().position(|v| v.capacity() >= n).map(|i| p.swap_remove(i))
    };
    match got {
        Some(mut v) => {
            v.clear();
            v.resize(n, zero);
            v
        }
        None => vec![zero; n],
    }
}
/// A pooled buffer of at least n entries whose contents are whatever they were: for buffers written before they are
/// read. It is the shortest one that fits and keeps its length, so that a small layout proved after a large one does
/// not cost the next large one its buffers.
pub fn take_raw<T: Copy>(pool: &Mutex<Vec<Vec<T>>>, n: usize, zero: T) -> Vec<T> {
    let got = {
        let mut p = pool.lock().unwrap();
        (0..p.len()).filter(|&i| p[i].len() >= n).min_by_key(|&i| p[i].len()).map(|i| p.swap_remove(i))
    };
    got.unwrap_or_else(|| vec![zero; n])
}
/// Hands a buffer of take_raw back; a pool keeps its 16 longest.
pub fn give_raw<T>(pool: &Mutex<Vec<Vec<T>>>, v: Vec<T>) {
    let mut p = pool.lock().unwrap();
    p.push(v);
    if p.len() > 16 {
        let i = (0..p.len()).min_by_key(|&i| p[i].len()).unwrap();
        p.swap_remove(i);
    }
}
/// Hands a buffer of take back.
pub fn give<T>(pool: &Mutex<Vec<Vec<T>>>, v: Vec<T>) {
    let mut p = pool.lock().unwrap();
    if p.len() < 256 {
        p.push(v)
    }
}
