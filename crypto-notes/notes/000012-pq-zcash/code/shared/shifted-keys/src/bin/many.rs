//! vectors N | witness I | matrix | verify (stdin) | means N | time N, for the many-message key
use shifted_keys::{keccak::*, many::*, ring::*, words::*};
use std::{io::BufRead, time::Instant};
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}
fn ints(n: &str, x: &[Poly]) {
    println!("{n} {}", x.iter().flatten().map(|v| v.to_string()).collect::<Vec<_>>().join(" "))
}
struct Case {
    seed: Word,
    build: Word,
    rnd: Word,
    ex: Export,
    q: Request,
    s: Shift,
    tries: usize,
    reply: Vec<u8>,
    trials: usize,
}
fn case(p: &Params, i: usize) -> Case {
    let mut x = shake256(&[b"case", &[4], &(i as u64).to_le_bytes()]);
    let (seed, build, rnd, ob, m, n) = (x.take(), x.take(), x.take(), x.take(), x.take(), (i % 2) as u8);
    let ex = Secret::new(p, &seed).export(p);
    let (theta, s, tries) = draw(p, &ex, &ob, n, &mut x);
    let q = Request { theta, ob, n, kd: s.kd, m };
    let (reply, trials) = answer(p, &seed, &build, &rnd, &q, Quirk::default(), false).unwrap();
    Case { seed, build, rnd, ex, q, s, tries, reply, trials }
}
impl Case {
    fn row(&self) -> Vec<u8> {
        [&key_bytes(&self.s.t1)[..], &self.reply[..SIG]].concat()
    }
}
/// Whether (z1 - z1') / (z0 - z0') is the shifted secret s1 + r.
fn reads(k: &Secret, s: &Shift, a: &RowWitness, b: &RowWitness) -> bool {
    let d = ntt(&std::array::from_fn(|i| a.z0[i] - b.z0[i]));
    a.z0 != b.z0 && (0..10).all(|j| mul(&d, &ntt(&std::array::from_fn(|i| k.s[j][i] + s.r[j][i]))) == std::array::from_fn(|i| a.z1[j][i] - b.z1[j][i]))
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = a.get(2).and_then(|s| s.parse::<usize>().ok()).unwrap_or(1);
    let p = &Params::new(Chain { net: 1, id: [0x11; 32] });
    match a.get(1).map_or("", |s| s) {
        // 4, pid, signer seed, build, rnd, request, trials, reply, export, shifted key
        "vectors" => {
            for i in 0..n {
                let c = case(p, i);
                println!(
                    "4 {} {} {} {} {} {} {} {} {}",
                    hex(&p.pid),
                    hex(&c.seed),
                    hex(&c.build),
                    hex(&c.rnd),
                    hex(&c.q.bytes()),
                    c.trials,
                    hex(&c.reply),
                    hex(&c.ex.bytes()),
                    hex(&key_bytes(&c.s.t1))
                )
            }
        }
        "witness" => {
            let c = case(p, n);
            let (l, w) = (Link::new(&c.ex, &c.s), verify(p, &c.row(), &c.q.m, c.q.n).unwrap());
            for (k, v) in [
                ("pid", &p.pid[..]),
                ("request", &c.q.bytes()),
                ("salt", &l.salt),
                ("lk", &l.lk(p)),
                ("kd", &c.s.kd),
                ("mu", &p.mu(&c.s.kd, &c.q.m, c.q.n)),
                ("row", &c.row()),
            ] {
                println!("{k} {}", hex(v))
            }
            ints("h", &l.h);
            ints("t1", &l.t1);
            ints("r", &l.r);
            ints("e", &l.e);
            ints("z0", &[w.z0]);
            ints("z1", &w.z1);
            ints("rho", &w.rho);
            ints("w1", &w.w1)
        }
        "matrix" => {
            println!("rho {}", hex(&p.rho));
            ints("transform", p.a.as_flattened());
            ints("coefficients", &p.a.as_flattened().iter().map(intt).collect::<Vec<_>>())
        }
        // each line: export, request, reply
        "verify" => {
            for l in std::io::stdin().lock().lines() {
                let l = l.unwrap();
                let v: Vec<&str> = l.split(' ').collect();
                let ok = || {
                    let (e, q, r) = (Export::parse(&unhex(v[0]))?, Request::parse(&unhex(v[1]))?, unhex(v[2]));
                    let s = q.shift(p, &e)?;
                    if r.len() != SIG + 64 || r[SIG..] != reply_tag(p, &e.kappa0, &s, &q.m, q.n) {
                        return None;
                    }
                    verify(p, &[&key_bytes(&s.t1)[..], &r[..SIG]].concat(), &q.m, q.n)
                };
                println!("{}", ok().is_some() as u8)
            }
        }
        "means" => {
            let th = std::thread::available_parallelism().unwrap().get();
            let r: Vec<[usize; 8]> = std::thread::scope(|s| {
                (0..th)
                    .map(|t| {
                        s.spawn(move || {
                            (t..n)
                                .step_by(th)
                                .map(|i| {
                                    let c = case(p, i);
                                    let l = Link::new(&c.ex, &c.s);
                                    let (k, mu, w) = (Secret::new(p, &c.seed), p.mu(&c.s.kd, &c.q.m, c.q.n), verify(p, &c.row(), &c.q.m, c.q.n));
                                    // the same randomness, or fresh randomness, with a fault in one step of the accepted trial
                                    let fault = |rnd: &Word, replay| {
                                        sign(p, &k, &c.s, &c.build, &mu, rnd, replay, Quirk { step: Some((c.trials - 1, i % 256)), no_final: false })
                                            .ok()
                                            .and_then(|g| verify(p, &[&key_bytes(&c.s.t1)[..], &g.0].concat(), &c.q.m, c.q.n))
                                            .is_some_and(|v| reads(&k, &c.s, w.as_ref().unwrap(), &v)) as usize
                                    };
                                    let f = if i < n / 10 { [1, fault(&c.rnd, false), fault(&c.seed, false), fault(&c.rnd, true)] } else { [0; 4] };
                                    [
                                        (w.is_some() && l.holds(p) && l.lk(p) == c.ex.lk(p)) as usize,
                                        c.tries,
                                        c.trials,
                                        counted(p, &k, &c.s, &c.build, &mu, &c.rnd, false, Quirk::default()).unwrap().2,
                                        f[0],
                                        f[1],
                                        f[2],
                                        f[3],
                                    ]
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .flat_map(|h| h.join().unwrap())
                    .collect()
            });
            let s = |j: usize| r.iter().map(|x| x[j]).sum::<usize>();
            println!(
                "scheme 4: {} of {n} rows verify with their links; row {ROW} bytes, reply {}, export {EXPORT}; tries {:.3}; trials {:.3}",
                s(0),
                SIG + 64,
                s(1) as f64 / n as f64,
                s(2) as f64 / n as f64
            );
            let r = s(3) as f64 / s(2) as f64;
            println!(
                "exact test: passes at rate {r:.4} over {} trials, {:.1} standard deviations from 1/2.747303",
                s(2),
                (r - 1. / 2.747303) / (r * (1. - r) / s(2) as f64).sqrt()
            );
            println!("one faulted step: two rows on one message give s1 to the host in {} of {} runs with repeated randomness (control), {} with fresh randomness, {} with repeated randomness and a replay", s(5), s(4), s(6), s(7))
        }
        "time" => {
            let mut t = [0f64; 3];
            for i in 0..n {
                let c = case(p, i);
                let r = c.row();
                for j in 0..3 {
                    let z = Instant::now();
                    match j {
                        0 => {
                            let s = draw(p, &c.ex, &c.q.ob, 0, &mut shake256(&[&c.rnd])).1;
                            std::hint::black_box(Link::new(&c.ex, &s).lk(p));
                        }
                        1 => {
                            std::hint::black_box(answer(p, &c.seed, &c.build, &c.rnd, &c.q, Quirk::default(), false).unwrap());
                        }
                        _ => assert!(verify(p, &r, &c.q.m, c.q.n).is_some()),
                    }
                    t[j] += z.elapsed().as_secs_f64() * 1e6 / n as f64
                }
            }
            println!("scheme 4: microseconds (means), draw with link witness {:.0}, reply {:.0}, verify a row {:.0}", t[0], t[1], t[2])
        }
        _ => eprintln!("usage: vectors N | witness I | matrix | verify | means N | time N"),
    }
}
