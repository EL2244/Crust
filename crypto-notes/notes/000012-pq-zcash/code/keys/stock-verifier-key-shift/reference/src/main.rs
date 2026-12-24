//! test N: all runs with N actions per set; time N: host times; rounding N: checks of the rounding; vectors N: device
//! vectors; matrix 87|65 BYTES: C header with the shared matrix.
mod base;
mod shift;
pub fn rng(tag: &str, i: usize) -> base::X {
    base::X::new(136, &[tag.as_bytes(), &(i as u64).to_le_bytes()])
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize, d: usize| a.get(i).map_or(d, |s| s.parse().unwrap());
    match a.get(1).map(|s| s.as_str()) {
        Some("time") => shift::time(n(2, 500)),
        Some("rounding") => shift::rounding(n(2, 1000)),
        Some("vectors") => shift::vecs(n(2, 20)),
        Some("matrix") => shift::matrix(n(2, 87), n(3, 4)),
        _ => shift::all(n(2, 20000)),
    }
}
