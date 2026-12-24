//! The price of one BLAKE3 call, one field product and one committed bit in a proof over GF(2^192).
use call_rates::shape::*;
use prover::{circuit::*, field::*, hash::*};
use rowcarry::field::F256;

#[derive(Clone, Copy)]
enum Extra {
    None,
    Words(usize),
    Products(usize),
    Dots(usize),
    Wide(usize),
}

/// A product in GF(2^256) = GF(2^64)[y] / (y^4 + y^3 + (X + 1) y + 1), on four words, by two sums of four products.
fn wide(c: &mut Cx, a: &Dv, b: &Dv) -> Dv {
    let mut m = vec![b.clone()];
    for i in 0..3 {
        let p = &m[i];
        m.push([p[3].clone(), p[0].xor(&p[3].scale(3)), p[1].clone(), p[2].xor(&p[3])]);
    }
    let v = |x: &Dv| F256(std::array::from_fn(|i| x[i].v()));
    let o = c.digest(&(v(a) * v(b)).0);
    let low: Vec<Fv> = m.iter().map(|p| Fv::pack(p)).collect();
    c.dot_eq(&(0..4).map(|i| (a[i].f(), &low[i])).collect::<Vec<_>>(), &Fv::pack(&o));
    c.dot_eq(&(0..4).map(|i| (a[i].f(), m[i][3].f())).collect::<Vec<_>>(), o[3].f());
    o
}

/// A hash chain that fills the shape, with extra work beside each call.
fn chain(c: &mut Cx, n: usize, e: Extra) {
    let mut a = c.cd(&[0; 4]);
    let mut p = c.elem(F([3, 5, 7]));
    let mut q = c.digest(&[1, 2, 3, 4]);
    for i in 0..n {
        let t = c.ck(tweak(T_APP, 0, 0, i as u64));
        let (iv, o) = c.h(
            &t,
            &std::array::from_fn(|j| if j < 4 { In::Wire(&a[j]) } else { In::New((i * 12 + j) as u64 * 0x9e37_79b9) }),
        );
        let (x, y) = (Fv::pack(&iv[4..7]), Fv::pack(&o[..3]));
        match e {
            Extra::None => {}
            Extra::Words(k) => {
                for j in 0..k {
                    c.word(o[j % 4].v() ^ j as u64);
                }
            }
            Extra::Products(k) => {
                for j in 0..k {
                    p = c.mul(&p, if j % 2 == 0 { &x } else { &y });
                }
            }
            Extra::Dots(k) => {
                for _ in 0..k {
                    let q = p.clone();
                    p = c.dot((0..8).map(|j| if j % 2 == 0 { (&q, &x) } else { (&x, &y) }), &y);
                }
            }
            Extra::Wide(k) => {
                for _ in 0..k {
                    q = wide(c, &q, &o);
                }
            }
        }
        a = o;
    }
    for i in 0..4 {
        c.public(1 + i, &a[i]);
    }
}

/// Nanoseconds per product, over a vector that stays in cache.
fn products<T: Copy + std::ops::Mul<Output = T>>(mut v: Vec<T>, c: T) -> f64 {
    (0..200)
        .map(|_| {
            let t = std::time::Instant::now();
            for x in v.iter_mut() {
                *x = *x * c;
            }
            std::hint::black_box(&v);
            t.elapsed().as_secs_f64() * 1e9 / v.len() as f64
        })
        .fold(f64::MAX, f64::min)
}

fn main() {
    println!("processor: {}, one thread; least of several runs, witness generation included", cpu());
    let w = prg(&[1; 4], 0, 4096);
    let (a, b) = (
        products(w.chunks(4).map(|c| F([c[0], c[1], c[2]])).collect(), F([w[0], w[1], w[2]])),
        products(w.chunks(4).map(|c| F256([c[0], c[1], c[2], c[3]])).collect(), F256([w[0], w[1], w[2], w[3]])),
    );
    println!("field product outside the proof: {a:.2} ns in GF(2^192), {b:.2} ns in GF(2^256), ratio {:.2}", b / a);
    for (nb, runs) in [(12, 20), (15, 5)] {
        for lr in [2, 4] {
            let run = |rows, lanes, e| {
                let s = shape(nb, rows, lanes, lr);
                let n = s.cap() - 1;
                (time(&s, runs, |c| chain(c, n, e)), n as f64, s)
            };
            let (b, n, s) = run(49, 1, Extra::None);
            let unit = b.total / n;
            println!(
                "2^{nb} calls, rate 1/{}: {:.1} us a call ({:.1} of it witness); {:.1} bits; proof {} kB; verifier {} calls, {} products, {} sums of 8 products",
                1 << lr,
                unit * 1e6,
                b.witness / n * 1e6,
                s.bits(),
                b.bytes / 1000,
                b.verifier.hash,
                b.verifier.mul,
                b.verifier.dot
            );
            let w = (run(64, 1, Extra::Words(60)).0.total - b.total) / n / (60. * 64.);
            println!("  60 more words a call: {:.2} ns a bit, {:.0} bits a call-equivalent", w * 1e9, unit / w);
            let p = (run(55, 2, Extra::Products(8)).0.total - b.total) / n / 8.;
            println!("  8 products a call: {:.2} us a product, {:.3} calls", p * 1e6, p / unit);
            let d = (run(52, 1, Extra::Dots(4)).0.total - b.total) / n / 32.;
            println!("  4 sums of 8 products a call: {:.2} us a product, {:.3} calls", d * 1e6, d / unit);
            let d = (run(51, 1, Extra::Wide(2)).0.total - b.total) / n / 2.;
            println!("  2 products in GF(2^256) a call: {:.2} us a product, {:.3} calls", d * 1e6, d / unit);
        }
    }
}
