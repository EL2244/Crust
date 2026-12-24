//! recursive_times DIR: the same jobs in the recursive design, on the circuits that code/shared/recursive-proof/circuits.sh writes for the variant seeded.
use circuits::host::*;
use ledger::{fixture::Fixture, stamp::Host};
use std::time::Instant;
fn time<T>(s: &str, n: usize, per: usize, mut f: impl FnMut() -> T) -> T {
    let mut r = None;
    let mut t: Vec<f64> = (0..n)
        .map(|_| {
            let x = Instant::now();
            r = Some(f());
            x.elapsed().as_secs_f64() / per as f64
        })
        .collect();
    t.sort_by(f64::total_cmp);
    println!("{s}: {:.4} s (least {:.4}, most {:.4}, {n} runs)", t[n / 2], t[0], t[n - 1]);
    r.unwrap()
}
fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    let (net, specs) = setting(dir);
    let system = System::load(&net, dir, specs);
    let h = &mut Host::new(&net, Timed { system: &system, times: vec![] });
    let mut f = Fixture::new(&net, 75, 0, 0);
    let x = f.payments(&net);
    let (f, a) = (&f, &f.anchor);
    let s: Vec<_> = x
        .iter()
        .map(|p| {
            let v = f.before(h, p);
            f.after(h, p, &v)
        })
        .collect();
    let r: Vec<_> = s.iter().collect();
    let v = time("wallet before the last approval", 9, 1, || f.before(h, &x[0]));
    time("wallet after it", 9, 1, || f.after(h, &x[0], &v));
    let (four, two) = (h.gather(f, a, &r[..4]).unwrap(), h.gather(f, a, &r[4..6]).unwrap());
    let six = time("merging lists of 4 and 2 words", 9, 1, || h.merge(f, a, &four, &two).unwrap());
    let b = time("cutting and closing", 9, 1, || {
        let c = h.cut(f, a, &six, |b| *b != six.bodies[2]).unwrap();
        h.seal(&c)
    });
    time("block of 1", 5, 1, || {
        let c = h.cut(f, a, &s[0], |_| true).unwrap();
        h.seal(&c)
    });
    time("per payment, block of 10", 5, 10, || {
        let c = h.gather(f, a, &r[..10]).unwrap();
        h.seal(&c)
    });
    time("per payment, block of 75", 3, 75, || {
        let mut l: Vec<_> = r.chunks(16).map(|c| h.gather(f, a, c).unwrap()).collect();
        while l.len() > 1 {
            let (p, q) = (l.remove(0), l.remove(0));
            l.push(h.merge(f, a, &p, &q).unwrap());
        }
        h.seal(&l[0])
    });
    time("per payment, block of 75, merging 64 at once", 3, 75, || {
        let c = h.merge_wide(f, a, &r).unwrap();
        h.seal(&c)
    });
    for (n, t, k) in [(&s[0], "single stamp", false), (&six, "list stamp", false), (&b, "block proof", true)] {
        let e = n.node.object.bytes();
        time(&format!("Check, {t} of {} bytes", e.len()), 21, 1, || {
            assert!(system.check(&net, &n.bodies, &n.node.anchor, k, &e))
        });
    }
}
