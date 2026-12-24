//! Times of a tower on real payments. Arguments: the design (sealed, standard or pinned), payments of one cell, payments of two cells, runs.
//! RAYON_NUM_THREADS=1 gives single-core times; PAYMENTS names a folder that keeps the wallet proofs, and MAKERS the threads that make them.
use authority::Wallet;
use step::System::Real;
use tower::{bench::*, *};
fn main() {
    let name = std::env::args().nth(1).unwrap_or_default();
    let arg = |i, d| std::env::args().nth(i).map_or(d, |x: String| x.parse().unwrap());
    let load = |stored: &[_]| { let (l, w) = design(&name); let r = l.load(w, Real, stored); r.c.iter().flatten().filter(|c| c.nnz() > 0).for_each(|c| { c.comp(); }); (l, r) };
    let report = |what, stored: &[_]| {
        let ((l, r), t) = timed(|| load(stored));
        let m = peak_mb();
        println!("set-up of {what}: {t:.2} s, peak {m} MB; start-up tests {:.2} s", timed(|| assert!(setup::start(&r, &l, &r.reg, &[]))).1);
        (l, r)
    };
    let file = std::env::var("PAYMENTS").ok().map(|d| format!("{d}/digests-{name}"));
    if let Some(b) = file.as_ref().and_then(|f| std::fs::read(f).ok()) {
        report("the wallet circuits", &base::words(&b).chunks(5).map(|c| (c[0] as usize, c[1..].try_into().unwrap())).collect::<Vec<_>>());
    }
    let (l, r) = report("all circuits", &[]);
    if let Some(f) = file { std::fs::write(f, base::bytes(&l.digests(&r).iter().flat_map(|d| [&[d.0 as u64][..], &d.1].concat()).collect::<Vec<_>>())).unwrap(); }
    let make = |n, c| match &r.entry(l.a).region {
        Some(q) => sample::standard(&r, &mldsa::MlDsa { ring: mldsa::Ring::Product, r: 3, region: q.clone() }, n, c),
        None => sample::sealed(&r, &Wallet::new(15, values::signature::Scheme::Ap), n, c),
    };
    let (one, two) = (make(arg(2, 64), 1), make(arg(3, 0), 2));
    if arg(4, 3) > 0 { run(&r, &l, &one, &two, &[1, 4, 16, 64, 512, 1024, 1536], arg(4, 3)); }
}
