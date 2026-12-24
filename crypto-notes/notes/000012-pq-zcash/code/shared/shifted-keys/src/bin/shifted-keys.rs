//! vectors N | witness SCHEME I | matrix | verify (stdin) | means N | time N
use shifted_keys::{keccak::*, ring::*, signer::*, wire::*, words::*};
use std::{io::BufRead, time::Instant};
const CHAIN: Chain = Chain { net: 1, id: [0x11; 32] };
const SCHEMES: [Scheme; 3] = [Scheme::Tower, Scheme::Debt, Scheme::Twice];
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}
fn ints(n: &str, x: &[Poly]) {
    println!("{n} {}", x.iter().flatten().map(|v| v.to_string()).collect::<Vec<_>>().join(" "))
}
/// Test case i of a scheme. In scheme 3 it is row i mod 2 of a payment with two rows.
fn case(p: &Params, i: usize) -> Result<Sample, Refusal> {
    let mut x = shake256(&[b"case", &[p.scheme as u8], &(i as u64).to_le_bytes()]);
    let (seed, build, theta, phi, n) = (x.take(), x.take(), x.take(), x.take(), (i % 2) as u8);
    let q = match p.scheme {
        Scheme::Tower => Request::Tower { build, theta, a: 0, n, kd: ZERO, phi },
        Scheme::Debt => Request::Debt { build, theta, a: 0, kd: ZERO, m: phi, iota: x.take() },
        Scheme::Twice => {
            let draw = Draw { theta, zeta: x.take(), seats: [2, 0, 3, 255] };
            let mut words = vec![x.take(); 2];
            words[n as usize] = draw.word(n, &build, &phi);
            Request::Twice { build, draw, a: 0, n, kd: ZERO, phi, words }
        }
    };
    Sample::new(p, Signer::new(seed, build), q)
}
fn check(p: &Params, s: &Sample) -> Option<RowWitness> {
    let (mu, head) = s.request.mu(p, &s.shift);
    verify(p, &s.shift.key, &mu, &s.reply[head.len()..])
}
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize| a.get(i).and_then(|s| s.parse::<usize>().ok()).unwrap_or(1);
    let ps: Vec<Params> = SCHEMES.iter().map(|&s| Params::new(s, CHAIN)).collect();
    match a.get(1).map_or("", |s| s) {
        // scheme, pid, signer seed, request, trials, reply, export, shifted key; net 1, chain 0x11...
        "vectors" => {
            for p in &ps {
                for i in 0..n(2) {
                    let s = case(p, i).unwrap();
                    println!(
                        "{} {} {} {} {} {} {} {}",
                        p.scheme as u8,
                        hex(&p.pid),
                        hex(&s.signer.seed),
                        hex(&s.request.bytes()),
                        s.trials,
                        hex(&s.reply),
                        hex(&s.export.bytes()),
                        hex(&s.shift.key)
                    )
                }
            }
        }
        "witness" => {
            let p = &ps[n(2) - 1];
            let s = case(p, n(3)).unwrap();
            let w = check(p, &s).unwrap();
            for (k, v) in [
                ("pid", &p.pid[..]),
                ("request", &s.request.bytes()),
                ("salt", &s.link.salt),
                ("lk", &s.link.lk(p)),
                ("kd", &s.shift.kd),
                ("mu", &s.request.mu(p, &s.shift).0),
                ("ct", &w.ct),
                ("row", &s.row()),
            ] {
                println!("{k} {}", hex(v))
            }
            ints("h", &s.link.h);
            ints("t1", &w.t1);
            ints("r", &s.link.r);
            ints("e", &s.link.e);
            ints("z", &w.z);
            ints("u", &w.u);
            ints("w1", &w.w1);
            ints("c", &[w.c])
        }
        "matrix" => {
            println!("rho {}", hex(&ps[0].rho));
            ints("transform", ps[0].a.as_flattened());
            ints("coefficients", ps[0].matrix().as_flattened())
        }
        // each line: scheme, export, request, reply
        "verify" => {
            for l in std::io::stdin().lock().lines() {
                let l = l.unwrap();
                let v: Vec<&str> = l.split(' ').collect();
                let p = &ps[v[0].parse::<usize>().unwrap() - 1];
                let ok = || {
                    let (e, q, r) = (Export::parse(&unhex(v[1]))?, Request::parse(&unhex(v[2]))?, unhex(v[3]));
                    let s = q.shift(p, &e)?;
                    let (mu, head) = q.mu(p, &s);
                    if !r.starts_with(&head) {
                        return None;
                    }
                    verify(p, &s.key, &mu, &r[head.len()..])
                };
                println!("{}", ok().is_some() as u8)
            }
        }
        "means" => {
            let l1 = ps[0].matrix().iter().map(|r| r.iter().flatten().map(|v| v.abs() as i64).sum::<i64>()).max().unwrap();
            println!(
                "matrix: log2 of Z max|A_k|_1 + 2^32 is {:.4} (scheme 1) and {:.4} (scheme 3); limits 51, and {:.4} under a top",
                ((ps[0].z as i64 * l1 + (1 << 32)) as f64).log2(),
                ((ps[2].z as i64 * l1 + (1 << 32)) as f64).log2(),
                48. + 7f64.log2()
            );
            for p in &ps {
                let m = n(2);
                let th = std::thread::available_parallelism().unwrap().get();
                let r: Vec<[i64; 8]> = std::thread::scope(|s| {
                    (0..th)
                        .map(|t| {
                            s.spawn(move || {
                                (t..m)
                                    .step_by(th)
                                    .map(|i| match case(p, i) {
                                        Err(_) => [0, 0, 0, 0, 0, 0, 0, 1],
                                        Ok(s) => {
                                            let w = check(p, &s);
                                            let ok = w.is_some() && s.link.holds(p) && s.link.lk(p) == s.export.lk(p);
                                            let (z, u) = w.map_or((0, 0), |w| (inf(&w.z), inf(&w.u)));
                                            [
                                                ok as i64,
                                                s.shift.a as i64 + 1,
                                                s.trials as i64,
                                                *s.reply.last().unwrap() as i64,
                                                z as i64,
                                                u as i64,
                                                s.row().len() as i64,
                                                0,
                                            ]
                                        }
                                    })
                                    .collect::<Vec<_>>()
                            })
                        })
                        .collect::<Vec<_>>()
                        .into_iter()
                        .flat_map(|h| h.join().unwrap())
                        .collect()
                });
                let col = |j: usize| {
                    let mut v: Vec<i64> = r.iter().map(|x| x[j]).collect();
                    v.sort();
                    v
                };
                let mean = |j| col(j).iter().sum::<i64>() as f64 / m as f64;
                println!("scheme {}: {} of {m} rows verify with their links, {} refused; row {} bytes, export {EXPORT}; tries {:.2}; trials {:.2}, 99th percentile {}; hints {:.1}, at most {}; largest |z| {} of {}, |u| {} of {U}",
                    p.scheme as u8, col(0).iter().sum::<i64>(), col(7).iter().sum::<i64>(), col(6)[m - 1], mean(1), mean(2), col(2)[m * 99 / 100], mean(3), col(3)[m - 1], col(4)[m - 1], p.z, col(5)[m - 1])
            }
        }
        "time" => {
            for p in &ps {
                let mut t = vec![vec![]; 4];
                for i in 0..n(2) {
                    let s = case(p, i).unwrap();
                    for j in 0..4 {
                        let z = Instant::now();
                        match j {
                            0 => {
                                std::hint::black_box(s.signer.export(p));
                            }
                            1 => {
                                let (_, h) = s.request.clone().draw(p, &s.export);
                                std::hint::black_box(Link::new(p, &s.export, &h).lk(p));
                            }
                            2 => {
                                std::hint::black_box(s.signer.answer(p, &s.request).unwrap());
                            }
                            _ => {
                                let (r, mu) = (s.row(), |kd: Word| s.request.mu(p, &Shift { kd, ..s.shift.clone() }));
                                let (mu, h) = mu(p.kd(s.shift.n, &r[..KEY]));
                                assert!(verify(p, &r[..KEY], &mu, &r[KEY + h.len()..]).is_some())
                            }
                        }
                        t[j].push(z.elapsed().as_secs_f64() * 1e6)
                    }
                }
                let mean = |j: usize| t[j].iter().sum::<f64>() / t[j].len() as f64;
                println!(
                    "scheme {}: microseconds, export {:.0}, draw with link witness {:.0} (mean), reply {:.0} (mean), verify a row {:.0}",
                    p.scheme as u8,
                    median(t[0].clone()),
                    mean(1),
                    mean(2),
                    median(t[3].clone())
                )
            }
        }
        _ => eprintln!("usage: vectors N | witness SCHEME I | matrix | verify | means N | time N"),
    }
}
