//! inner_times [FORMAT READS]: sizes, calls and median times of the inner proofs, on paths of depth 13.
//! Without arguments it runs the six formats (numbered from 0) on several numbers of reads.
use inner::{columns, prove, toy::deep_table, verify, Format};
use std::time::Instant;

fn median(n: usize, mut f: impl FnMut(usize)) -> f64 {
    let mut t: Vec<f64> = (0..n)
        .map(|i| {
            let s = Instant::now();
            f(i);
            s.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    t.sort_by(f64::total_cmp);
    t[n / 2]
}
fn main() {
    let pk = [1, 2, 3, 4];
    let all = [
        ("H", Format::history(pk)),
        ("Sv", Format::service(pk)),
        ("H, 128 kB variant", Format::history_cube(pk)),
        ("Sv, 128 kB variant", Format::service_cube(pk)),
        ("H, unique decoding", Format::history_unique(pk)),
        ("Sv, unique decoding", Format::service_unique(pk)),
    ];
    let a: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    for (i, (name, f)) in all.iter().enumerate() {
        let reads: &[u64] = if f.service_kind() { &[0, 206, 824, 2054, 4094] } else { &[0, 104, 206, 1030, 2054, 4120, 16382] };
        for n in if a.is_empty() { reads } else { &a[1..1 + (a[0] == i as u64) as usize] }.iter().map(|n| n / 2) {
            let mut t = deep_table(f, 2, n, 13);
            let mut p = prove(f, &t).unwrap();
            let ms = median(if n > 3000 { 5 } else { 15 }, |i| {
                t.statement.free[1] = i as u64;
                p = prove(f, &t).unwrap();
            });
            let ok = verify(f, &t.statement, &p);
            let vs = median(15, |_| assert!(verify(f, &t.statement, &p) == ok));
            let c = columns(f, &t.statement, &p);
            println!(
                "{name}: {} reads, {} bytes, {} calls, accepted {ok}, prove {ms:.1} ms, verify {vs:.1} ms",
                2 * n,
                8 * p.len(),
                c.calls.len()
            );
        }
    }
}
