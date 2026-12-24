//! bench_seal WORLD N0 N1 FORMAT REPS: size, times and memory of a seal over N0 value proofs and N1 authority proofs.
//! Up to 1,536 proofs a lane are distinct. Grinding is counted at its mean.
use sc_seal::{format::*, kernels::grinding, sample::*, seal::*, sealer::*};
use std::time::Instant;
fn status(key: &str) -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|l| l.strip_prefix(key))
        .unwrap()
        .trim()
        .trim_end_matches(" kB")
        .parse::<f64>()
        .unwrap()
        / 1e6
        * 1.024
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (n, reps): ([usize; 2], u8) = ([a[2].parse().unwrap(), a[3].parse().unwrap()], a[5].parse().unwrap());
    let per = n[0].max(n[1]) as f64;
    let w = World::named(&a[1]);
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    let r = Rules::new(w.reg.reg, 1, 1, w.lanes(), &[(Format::parse(&a[4]), 256 << a[4].starts_with('u') as usize)]);
    assert!(r.start());
    let f = &r.formats[0];
    println!(
        "{} {} + {} proofs, format {}, slots {} + {}, least bits {:.2}",
        a[1],
        n[0],
        n[1],
        a[4],
        f.format.slots(0),
        f.format.slots(1),
        f.levels.bits()
    );
    for l in &r.lanes {
        let p = &l.program;
        println!("program: calls {} auxiliary words {} constraints {}", p.calls.len(), p.aux, p.linear.len());
    }
    for v in &f.levels.lv {
        println!(
            "level: rows 2^{} dimension {} length {} queries {} pins {} grinding {} and {} bits {:.2} {:.2}",
            v.rounds,
            v.dim,
            v.len(),
            v.queries,
            v.pins,
            v.grind_q,
            v.grind_f + f.format.x,
            v.bits_q,
            v.bits_f
        );
    }
    println!(
        "time checker's start {:.0} ms, peak memory with the set-up of the circuits {:.2} GB",
        ms(t),
        status("VmHWM:")
    );
    let pay = w.payments(1536.min(per as usize));
    ready(&r, 0, &pay[0][0].0, &pay[0][0].1);
    ready(&r, 1, &pay[1][0].0, &pay[1][0].1);
    let t = Instant::now();
    let rd = [0, 1].map(|l| {
        (0..n[l])
            .map(|i| {
                let x = &pay[l][i % pay[l].len()];
                ready(&r, l, &x.0, &x.1)
            })
            .collect::<Vec<_>>()
    });
    println!("time on arrival {:.2} ms per payment", ms(t) / per);
    assert!(rd.iter().flatten().all(|x| x.slot.ok));
    drop(pay);
    let t = Instant::now();
    let mut s = Sealer::new(&r, 0);
    println!("time sealer's start {:.0} ms", ms(t));
    let (refs, facts) = (
        rd.each_ref().map(|v| v.iter().collect::<Vec<_>>()),
        rd.each_ref().map(|v| v.iter().map(|x| x.fact).collect::<Vec<_>>()),
    );
    let one = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    for i in 0..reps {
        let t = Instant::now();
        let seal = s.seal([&refs[0], &refs[1]], &[i; 32]);
        let (all, (spent, made, expected)) = (ms(t), grinding());
        let mean = all - spent + spent / made * expected;
        println!(
            "time seal {} bytes, {:.0} ms, {:.2} ms per payment; stages (ms, bytes) {}",
            seal.len(),
            mean,
            mean / per,
            s.log.iter().map(|x| format!("{} {:.0} {}", x.0, x.1, x.2)).collect::<Vec<_>>().join(", ")
        );
        let check = (0..5)
            .map(|_| {
                let t = Instant::now();
                assert!(one.install(|| r.check(&seal, [&facts[0], &facts[1]])));
                ms(t)
            })
            .fold(f64::MAX, f64::min);
        println!("time check {check:.1} ms");
    }
    println!("time peak memory {:.2} GB", status("VmHWM:"));
}
