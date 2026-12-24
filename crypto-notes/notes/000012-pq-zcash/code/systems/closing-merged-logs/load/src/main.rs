//! load SHAPE COPIES PARTS in=.. out=.. bit=.. square=.. product=.. dot=.. linear=..
//! Proves a circuit with the given numbers of BLAKE3 calls and field operations for a payment, and prints the time.
//! The circuit has COPIES equal pieces, each with the share 1/PARTS of a payment.
//! The operands come from the calls' outputs and from earlier results. The circuit has the size of one that closes a log, not its wiring.
use prover::{circuit::*, hash::*, prove::*, verify::*};
use std::{collections::HashMap, time::Instant};

fn payment(c: &mut Cx, n: &HashMap<String, usize>, seed: u64) -> Kv {
    let mut link: Dv = c.digest(&[seed, 1, 2, 3]);
    let mut block = vec![];
    for i in 0..n["in"] {
        let (t, q) = (c.ck(i as u64), link.clone());
        let r = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&q[j]) } else { In::New(seed ^ (i * 8 + j) as u64) }));
        (block, link) = (r.0.to_vec(), r.1);
    }
    let mut words = vec![];
    for i in 0..n["out"] {
        let t = c.ck(i as u64);
        words.extend(c.xofl(&t, LFD, &block));
    }
    let mut pool: Vec<Fv> = words.chunks_exact(2).map(|w| Fv::pack(&[w[0].clone(), w[1].clone(), Kv::default()])).collect();
    let mut at = 0usize;
    let mut next = |len: usize| { at = (at + 7919) % len; at };
    for w in words.iter().cycle().take(n["bit"] / 64) { c.bits(w, 0, 64); }
    for _ in 0..n["square"] { let a = pool[next(pool.len())].clone(); let s = c.mul(&a, &a); pool.push(s); }
    for _ in 0..n["product"] { let (a, b) = (pool[next(pool.len())].clone(), pool[pool.len() - 1].clone()); let s = c.mul(&a, &b); pool.push(s); }
    for _ in 0..n["linear"] {
        let mut s = Fv::default();
        for k in 0..8 { s.acc(&pool[next(pool.len())].scalek(3 << k)); }
        let e = c.elem(s.v);
        c.eq(&e, &s);
        pool.push(e);
    }
    let mut sum = Fv::default();
    for _ in 0..n["dot"] / 8 {
        let terms: Vec<(usize, usize)> = (0..8).map(|_| (next(pool.len()), next(pool.len()))).collect();
        sum = c.dot(terms.iter().map(|&(a, b)| (&pool[a], &pool[b])), &sum);
    }
    let parts = [c.word(sum.v.0[0]), c.word(sum.v.0[1]), c.word(sum.v.0[2])];
    c.eq(&Fv::pack(&parts), &sum);
    parts[0].clone()
}

fn build(c: &mut Cx, n: &HashMap<String, usize>, copies: usize, seed: u64) {
    c.parallel(16, copies);
    let mut all = Kv::default();
    for i in 0..copies { all = all.xor(&c.copy(i, |c| payment(c, n, seed + i as u64))); }
    c.public(1, &all);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 11 { eprintln!("usage: load SHAPE COPIES PARTS in=.. out=.. bit=.. square=.. product=.. dot=.. linear=.."); std::process::exit(2); }
    let (shape, copies, parts): (_, usize, usize) = (Shape::parse(&args[1]), args[2].parse().unwrap(), args[3].parse().unwrap());
    let n: HashMap<String, usize> = args[4..].iter().map(|a| a.split_once('=').unwrap()).map(|(k, v)| (k.into(), v.parse::<usize>().unwrap().div_ceil(parts))).collect();
    let mut c = Cx::new(Mode::Setup, &shape);
    build(&mut c, &n, copies, 1);
    let count = c.n.clone();
    let circuit = c.finish().1.unwrap();
    let mut times = vec![];
    for run in 0..4 {
        let start = Instant::now();
        let mut c = Cx::compact(&shape, circuit.cache.1.lock().unwrap().pop().unwrap_or_default());
        build(&mut c, &n, copies, 100 * run);
        let witness = c.finish().0;
        let (x, filled) = (witness.x, start.elapsed().as_secs_f64());
        let proof = prove_dbg(&circuit, &circuit.vk, witness, &[0; 4], false, &mut Dbg::default()).unwrap();
        let all = start.elapsed().as_secs_f64();
        assert!(verify(&circuit, &x, &proof).0);
        let mut other = x;
        other[1] ^= 1;
        assert!(!verify(&circuit, &other, &proof).0);
        if run > 0 { times.push((all, filled, proof.len() * 8)); }
    }
    times.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let (all, filled, bytes) = times[1];
    let payments = copies as f64 / parts as f64;
    println!("{:.1} bits, room for {} calls, {:.2} payments, {:?}: {:.0} ms a payment ({:.0} for the witness), {:.1} us a call, proof {} kB",
        shape.bits(), shape.cap(), payments, count, 1e3 * all / payments, 1e3 * filled / payments, 1e6 * all / count.hash as f64, bytes / 1000);
}
