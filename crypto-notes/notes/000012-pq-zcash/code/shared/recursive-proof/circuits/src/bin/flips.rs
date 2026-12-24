//! flips DIR: makes an object of each circuit, flips one bit in each word of its output, accumulator and proof, and
//! runs Check. Past the first 4,000 words of a Big object it takes every seventh. It also writes the objects, as DIR/o.NAME.
use circuits::{
    host::{setting, System},
    trial,
};
use prover::fold::Folder;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let (net, frames) = setting(&dir);
    let system = System::load(&net, &dir, frames);
    let (frames, key, reg) = (&system.proofs.frames, &system.proofs.key, &system.proofs.registry);
    let wide = frames.spec(16).slots.len() + 1;
    let mut total = [0; 2];
    for s in trial::steps(&system, &net, wide) {
        let (a, spec) = (&s.object, frames.spec(s.object.id));
        trial::save(&format!("{dir}/o.{}", spec.name), a);
        assert!(frames.check(key, a, &mut Folder::new(reg)));
        let (n, big) = (4 + a.acc.len() + a.proof.len(), matches!(a.id, 16 | 17));
        let places: Vec<usize> = (0..n).filter(|i| !big || *i < 4000 || i % 7 == 0).collect();
        let (next, refused) = (AtomicUsize::new(0), AtomicUsize::new(0));
        std::thread::scope(|t| {
            for _ in 0..std::thread::available_parallelism().unwrap().get() {
                t.spawn(|| {
                    while let Some(&i) = places.get(next.fetch_add(1, Relaxed)) {
                        let mut b = a.clone();
                        let w = b.out.iter_mut().chain(&mut b.acc).chain(&mut b.proof).nth(i).unwrap();
                        *w ^= 1 << (i * 37 % 64);
                        refused.fetch_add(!frames.check(key, &b, &mut Folder::new(reg)) as usize, Relaxed);
                    }
                });
            }
        });
        println!("{:>4}: {n} words, {} flips, {} refused", spec.name, places.len(), refused.load(Relaxed));
        total = [total[0] + places.len(), total[1] + refused.load(Relaxed)];
    }
    println!("in all {} flips, {} refused", total[0], total[1]);
}
