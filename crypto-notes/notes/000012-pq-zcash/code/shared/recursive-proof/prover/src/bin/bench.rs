//! bench [DIR]: times the provers on full tables, and prints a digest of each proof, which must not depend on the instructions
//! that the build uses. With LAPS set it prints the stages. With a folder of circuits it times the decider and the fold.
use prover::{field::*, fold::Folder, hash::*, matrix::*, node::*, prove::*, registry::*, shape::Shape, wide};
use std::time::Instant;
#[path = "../../tests/common/sample.rs"]
mod sample;
#[path = "../../tests/common/wide_sample.rs"]
mod wide_sample;

fn median(n: usize, mut f: impl FnMut()) -> f64 {
    let mut t: Vec<f64> = (0..n).map(|_| (Instant::now(), f()).0.elapsed().as_secs_f64() * 1e3).collect();
    t.sort_by(f64::total_cmp);
    t[n / 2]
}
fn provers() {
    for (name, sh) in [("Pool", Shape::pool()), ("Seal", Shape::seal())] {
        let (c, t) = sample::sample(&sh);
        let (pr, mut i, mut all) = (Prover::new(c), 0, vec![]);
        let ms = median(9, || {
            i += 1;
            all.extend(prove(&pr, &[i; 4], t.clone(), sh.zk.then(|| Coins::from_key(&sh, &[i; 8])), 0).unwrap())
        });
        println!("{name}: {ms:.0} ms, digest {:016x}", plain(bytes_of(&all))[0]);
    }
    for (name, sh, kb) in [("Big", Shape::big(), 6), ("Mid", Shape::mid(), 0)] {
        let (c, t) = wide_sample::sample(&sh, kb, sh.cap());
        let (pr, mut mem, mut all) = (wide::Prover::new(&c), wide::Memory::new(&sh), vec![]);
        let ms = median(3, || all.extend(pr.prove(&mut mem, &[1; 4], &t, 0).unwrap()));
        println!("{name}: {ms:.0} ms, digest {:016x}", plain(bytes_of(&all))[0]);
    }
}
fn main() {
    prover::keep_memory();
    let Some(dir) = std::env::args().nth(1) else { return provers() };
    let specs = sixteen();
    let cs: Vec<Circuit> = specs.iter().map(|s| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).unwrap()).collect();
    let stored: usize = cs.iter().flat_map(|c| c.rep.iter().chain(&c.top)).map(|m| m.ent.len()).sum();
    let all: usize = cs.iter().map(|c| (0..NS).map(|s| (c.rep[s].ent.len() << c.kb) + c.top[s].ent.len()).sum::<usize>()).sum();
    println!("entries {all}, stored {stored}");
    let t = Instant::now();
    let lines: Vec<Line> =
        specs.iter().zip(&cs).map(|(s, c)| Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit: c }).collect();
    println!("key {:016x?} in {:.2} s", key(&lines), t.elapsed().as_secs_f64());
    let t = Instant::now();
    let reg = Registry::new(&cs.iter().collect::<Vec<_>>());
    println!("compiled in {:.2} s", t.elapsed().as_secs_f64());
    let (w, t) = (reg.to_words(), Instant::now());
    let reg = Registry::from_words(&w);
    println!("stored in {:.1} MB, read in {:.3} s", w.len() as f64 * 8e-6, t.elapsed().as_secs_f64());
    let size = reg.parts.iter().fold([0; 4], |s, p| std::array::from_fn(|i| s[i] + p.size()[i]));
    println!("{} parts; groups, pairs, patterns and their terms: {size:?}", reg.parts.len());
    let point = |n: usize, seed: u64| elems(&prg(&[seed; 4], 1, 3 * n));
    let d = Dims { ng: 19, nb: 17, ib: 5 };
    let child = |id, seed| {
        let bits = Claim::Bits {
            wide: false,
            rows: point(8, seed),
            z: F::Y,
            alpha: F::Y2,
            ell: point(8, seed + 1),
            s: point(64, seed + 2),
        };
        [
            Claim::Point(d, point(54, seed)),
            bits,
            Claim::Glue { id, coef: point(32, seed), rows: point(14, seed + 1), cols: point(20, seed + 2) },
        ]
    };
    for (name, c) in ["decider", "v1", "v2"].iter().zip(child(11, 1)) {
        println!("{name} {:.2} ms", median(301, || assert!(!reg.value(&c).is_zero())));
    }
    for (n, runs) in [(1, 101), (2, 21), (64, 5)] {
        let claims: Vec<Claim> = (0..n).flat_map(|i| child(11, 10 * i)).collect();
        let mu = powers(F::Y2 + F::ONE, claims.len());
        println!(
            "fold of {n}: {:.1} ms",
            median(runs, || assert!(!Folder::new(&reg).fold(d, &claims, &mu, &mut |h| h[0] + h[1] + F::Y).is_zero()))
        );
    }
}
