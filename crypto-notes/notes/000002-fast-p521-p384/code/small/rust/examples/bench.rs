//! bench [cpu mask]: warm times in nanoseconds, the median of 15 runs, as tests/bench.c
use fastp::*;
use std::{hint::black_box, time::Instant};

fn time(name: &str, n: usize, mut call: impl FnMut(usize)) {
    let mut r: Vec<_> = (0..15)
        .map(|_| {
            let t = Instant::now();
            (0..n).for_each(&mut call);
            t.elapsed().as_nanos() as usize / n
        })
        .collect();
    r.sort();
    print!(" {name} {}", r[7]);
}

fn bench<const L: usize>(cpu: Cpu) {
    let (mut storage, mut words) = (vec![0; CURVE_WORDS], vec![0; KEY_WORDS]);
    let w = &mut Work::new();
    let scalar =
        |i: usize| Secret::<L>(std::array::from_fn(|j| if j == 0 { 1 } else { (((i + 3) * (j + 77) * 2654435761) >> 13) as u8 }));
    print!("rust {L} {cpu:?}:");
    time("init", 2, |_| {
        Curve::<L>::new(&mut storage, w, cpu).unwrap();
    });
    let (c, d, e, mut x) = (Curve::<L>::new(&mut storage, w, cpu).unwrap(), scalar(999), [7; 64], Secret::zero());
    let q = &c.public_key(w, &d).unwrap();
    let rs: Vec<_> = (0..64).map(|i| c.sign(w, &d, &scalar(i), &e).unwrap()).collect();
    time("keygen", 200, |i| {
        black_box(c.public_key(w, &scalar(i)).unwrap());
    });
    time("ecdh", 50, |i| c.ecdh(w, &mut x, &scalar(i), q, &Secret([7; 32])).unwrap());
    time("sign", 192, |i| {
        black_box(c.sign(w, &d, &scalar(i), &e).unwrap());
    });
    time("verify", 64, |i| c.verify(w, q, &e, &rs[i]).unwrap());
    time("prepare", 2, |_| {
        c.prepare_key(w, &mut words, q).unwrap();
    });
    let key = c.prepare_key(w, words, q).unwrap();
    time("prepared", 192, |i| c.verify_prepared(w, &key, &e, &rs[i % 64]).unwrap());
    let mut words = vec![0; PEER_WORDS];
    time("prepare_peer", 2, |_| {
        c.prepare_peer(w, &mut words, q, &Secret([7; 32])).unwrap();
    });
    let peer = c.prepare_peer(w, words, q, &Secret([7; 32])).unwrap();
    time("ecdh_prepared", 200, |i| c.ecdh_prepared(w, &mut x, &scalar(i), &peer).unwrap());
    println!();
}

fn main() {
    let cpu = Cpu::detect().only(std::env::args().nth(1).map_or(!0, |s| s.parse().unwrap()));
    bench::<66>(cpu);
    bench::<48>(cpu);
}
