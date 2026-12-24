//! self_test SET quick | slow | digest: runs a form of the self-test and times it, or hashes all outputs on 10,000 cases
use delivery::{hash::*, *};
use std::time::Instant;
macro_rules! set { ($m:ident) => { fn $m(form: &str) -> bool {
    use delivery::$m::*;
    let t = Instant::now();
    let r = match form {
        "quick" => self_test(),
        "slow" => slow_tests(),
        _ => {
            let mut all = vec![];
            for n in 0..10000u64 {
                let x = g("case", &[&n.to_le_bytes()]);
                let (k, d, mu): (_, D, _) = (Gauss::key(&x), fa(&x, "d", &[]), Gauss::seed(fa(&x, "mu", &[])));
                let ek = Gauss::addr(&k, &d, &x);
                let c = Gauss::enc(&d, &x, &ek, &mu, &x);
                let mut bad = c.clone();
                let bit = (x[0] % (8 * c.len() as u64)) as usize;
                bad[bit / 8] ^= 1 << (bit % 8);
                let mut o = [ek, c.clone()].concat();
                for y in [c, bad, Gauss::fill(&x)] { for r in [Gauss::inner(&k, &|_| x, &y, &x), Gauss::dec(&k, &|_| x, &y, &x)] { o.push(r.0 as u8); o.extend(r.1); o.extend(r.2) } }
                all.extend(ga::<32>("case", &[&o]))
            }
            println!("{:016x?}", g("case", &[&all]));
            return true
        }
    };
    println!("{} {form}: {} in {:.2} s", stringify!($m), r.err().unwrap_or("passed"), t.elapsed().as_secs_f64());
    r.is_ok()
} } }
set!(l34);
set!(l35);
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ok = (match &a[1][..] { "l34" => l34, "l35" => l35, _ => panic!("set") })(&a[2]);
    std::process::exit(!ok as i32)
}
