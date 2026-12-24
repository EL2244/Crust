//! Times of single calls: cargo test --release -p graupel-fhe --lib speed -- --ignored --nocapture
use super::*;
use crate::bgv::PRIMES;
use crate::memory::Limbs;
use std::time::Instant;

fn time(name: &str, mut work: impl FnMut()) {
    let once = |_| {
        let start = Instant::now();
        (0..50).for_each(|_| work());
        start.elapsed().as_secs_f64() * 1e6 / 50.0
    };
    print!("{name} {:.0}  ", (0..10).map(once).fold(f64::MAX, f64::min));
}

#[test]
#[ignore = "prints times"]
fn speed() {
    for i in [0, 7, 9, 16, 19, 30] {
        let (p, kernel, mut a) = (PRIMES[i], Kernel::new(&[5, 7, 11], PRIMES[i]), Limbs::zeros(20));
        a.iter_mut()
            .flatten()
            .enumerate()
            .for_each(|(j, x)| *x = (j as u64 * 2_654_435_761 % 13_000_000) as u32);
        let (mut out, extension) = (Limbs::zeros(3), Extension::new(&PRIMES[29..], p));
        print!("{p}: ");
        time("ntt", || kernel.ntt(&mut out[0]));
        time("intt", || kernel.intt(&mut out[0], 5));
        let a = a.slices();
        time("extend", || kernel.extend(&mut out[0], &extension, &a[..5], false));
        let keyed = Vec::from_iter((0..5).map(|g| (Term::Extended(a[g]), [a[5 + g], a[10 + g]])));
        let [o0, o1, o2] = &mut out.slices_mut()[..] else { unreachable!() };
        time("accumulate", || {
            kernel.accumulate([o0, o1], [Some(3); 2], &keyed, 5, [Some((Term::Extended(a[17]), 7)); 2])
        });
        time("tensor", || {
            kernel.tensor(Some([o0, o1]), o2, [&a[..1], &a[1..2]], [&a[2..3], &a[3..4]], None, 7)
        });
        time("leaves", || {
            kernel.leaf_products(&mut [[o0, o1, o2]], [&a[..8], &a[8..16]], [&a[..7], &a[9..16]], &[7; 72])
        });
        time("dot2", || kernel.dot2(o0, o1, &a[..6], &a[6..12], &a[12..18]));
        println!("us");
    }
}
