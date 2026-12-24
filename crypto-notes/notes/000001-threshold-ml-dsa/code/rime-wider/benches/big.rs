//! The time of a big key at 17 of 25 with the budget of Glaze's fit before recentring, with the rests of the first 17 parties and of all 25, on
//! threads that share the work. cargo bench -p rime-wider --bench big [-- 65 | 87]
use rime_wider::big;

fn main() {
    let set: u8 = if std::env::args().any(|a| a == "87") { 87 } else { 65 };
    let noise = [86.28, 143.3, 917.8, 976.4, 1333.0, 908.1, 428.7, 114.3];
    let rho2 = if set == 87 { [(1, 1), (439_569, 1_000_000)] } else { [(5184, 100), (2_175_625, 1_000_000)] };
    let spec = big::Spec {
        set,
        t: 17,
        n: 25,
        rho2,
        alpha: (1349, 100),
        noise: noise.iter().map(|&v: &f64| ((v * 100.0).round() as u64, 100)).collect(),
        recentre: None,
    };
    let s: u64 = (1 << 17) - 1;
    let mut asked: Vec<(u16, u64)> = (1..18).map(|i| (i, s)).collect();
    asked.extend((1..26).map(|i| (i, (1u64 << 25) - 1)));
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get());
    let start = std::time::Instant::now();
    let parts: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|from| {
                let (spec, asked) = (&spec, &asked);
                scope.spawn(move || big::partial(spec, &[3; 64], asked, from, threads).unwrap())
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let dealt = big::finish(&spec, &[3; 64], &asked, parts).unwrap();
    println!(
        "17 of 25, ML-DSA-{set}: {} rests in {:.1} s on {threads} threads; model rest variance {:?}",
        dealt.rests.len(),
        start.elapsed().as_secs_f64(),
        dealt.variance
    );
}
