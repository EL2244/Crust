//! Two proofs joined by the linear wrap link. Side A: a Ligero-style proof over F_q, q = 8380417. Side B: the binary
//! prover, through an adapter.
//! Results go to stdout, and times and the size of side B's proof to stderr.
mod ligero;
mod link;
mod replay;
use ligero::*;
use link::*;
use prover::{circuit::*, field::*, hash::*, prove::*, verify::*};
use std::time::Instant;
const FILL: usize = 500;
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}
fn circuit(sh: &Shape, n: usize, pr: Option<Par>) -> (Circuit, Count) {
    let (mut c, z) = (Cx::new(Mode::Setup, sh), vec![F([0; 3]); pr.map_or(0, |p| p.keys)]);
    let o = Opening { p: z.clone(), secret: [0; 8] };
    side_b(&mut c, &vec![0; n / 64], FILL, pr.map(|p| (p, &o, &z[..], &z[..])));
    let n = c.n.clone();
    (c.finish().1.unwrap(), n)
}
fn targets(am: &[u64], w: &[u64]) -> Vec<u64> {
    am.chunks(w.len()).map(|r| r.iter().zip(w).map(|(a, b)| a * b).sum::<u64>() % Q).collect()
}
#[derive(Default)]
struct Cost {
    commit: f64,
    tag: f64,
    prove: f64,
    verify: f64,
    weights: f64,
    prove_b: f64,
    verify_b: f64,
    bytes: usize,
    bytes_b: usize,
    restarts: u64,
}
/// One run; returns the outcomes of the public test, side A and side B. Mode 0 is honest. The others cheat:
/// 1 w' differs, tag as side A computes it; 2 w' differs, parities forced to side B's; 3 w has an entry 2; 4 as 2,
/// skipping all bad rows;
/// 5 as 2, bad rows shifted by q; 6 a wrong parity of a pad; 7 as 2, with pads in [M, q); 8 as 2, with the d skips
/// spent on bad rows;
/// 9 as 2, with each L_i shifted to the right sum.
fn run(pr: Par, am: &[u64], ci: &Circuit, it: u64, mode: u32, co: &mut Cost) -> (bool, bool, bool) {
    let (n, (nb, nd), host) = (pr.n, pr.rows(), [it, 1, 2, pr.n as u64]);
    let mut wb = prg(&host, 1, n / 64)[..n / 64].to_vec();
    if mode == 3 {
        wb[0] &= !1
    }
    let mut w = bits(&wb);
    if mode == 3 {
        w[0] = 2
    }
    let t = targets(am, &w);
    if [1, 2, 4, 5, 7, 8, 9].contains(&mode) {
        wb[it as usize % (n / 64)] ^= 1 << (it % 64)
    }
    let mut restarts = 0;
    let (sd, y, o, st, cb, k, mut z) = loop {
        let t0 = Instant::now();
        let sd = randomness(&host, pr, &t, &w, &wb, restarts);
        let (mut y, o) = pads(&sd, pr, &wb);
        let cb = commit_b(pr, &wb, &o).0;
        co.tag += ms(t0);
        if mode == 6 {
            y[66] ^= 1
        }
        if mode == 7 {
            for x in &mut y {
                *x += 2 << pr.lm
            }
        }
        let t0 = Instant::now();
        let st = commit(&table(&w, &y), nb, &hs(6, &sd));
        co.commit += ms(t0);
        let t0 = Instant::now();
        let k = key(&st.tree[1], &cb, pr);
        let z = tag(&k, &w, &y, pr);
        co.tag += ms(t0);
        if test(&z, pr) || mode > 0 {
            break (sd, y, o, st, cb, k, z);
        }
        restarts += 1;
    };
    co.restarts += restarts;
    if [2, 4, 5, 7, 8, 9].contains(&mode) {
        let (tb, mut left) =
            (tag(&k, &bits(&wb), &y, pr), pr.d - z.iter().filter(|&&x| x <= n as u64).count().min(pr.d));
        for r in 0..pr.m() {
            if (tb[r] ^ z[r]) & 1 == 1 {
                z[r] = match mode {
                    8 if left > 0 => {
                        left -= 1;
                        tb[r] & 1
                    }
                    2 | 7 | 8 | 9 => z[r] ^ 1,
                    5 if z[r] >= n as u64 => z[r] + Q,
                    _ => tb[r] & 1,
                }
            }
        }
    }
    let (ak, at) = (&k, &t);
    let claims = |z: Vec<u64>| {
        (hs(8, &[&pr.id[..], &cb, &z, &t].concat()), move |s: &Dg| {
            let (mut wv, mut b) = own_weights(s, am, at, n, nd);
            link_weights(s, ak, &z, pr, &mut wv, &mut b);
            (wv, b)
        })
    };
    let (ctx, wt) = claims(z.clone());
    let shift = |p: &mut Pf, b: &[u64]| {
        for (l, b) in p.li.iter_mut().zip(b) {
            l[0] = (b * pw(K as u64, Q - 2) + 2 * Q - l[K] - l[2 * K]) % Q
        }
    };
    let t0 = Instant::now();
    let pf = if mode == 9 { qprove_with(&st, &ctx, &wt, &shift) } else { qprove(&st, &ctx, &wt) };
    co.prove += ms(t0);
    let t0 = Instant::now();
    let ok_a = qverify(&st.tree[1], nb, nd, &ctx, &wt, &pf);
    co.verify += ms(t0);
    let t0 = Instant::now();
    let (mut wv, mut b) = (vec![vec![0; nd * K]; SL], vec![0; SL]);
    link_weights(&ctx, &k, &z, pr, &mut wv, &mut b);
    std::hint::black_box(&wv);
    co.weights += ms(t0);
    let t0 = Instant::now();
    let mut c = Cx::new(Mode::Witness, &ci.sh);
    side_b(&mut c, &wb, FILL, Some((pr, &o, &k, &parities(&z))));
    let pb = prove(ci, &ci.vk, c.finish().0, &hs(7, &sd), false);
    co.prove_b += ms(t0);
    let own = (0..FILL).fold(wb[..4].try_into().unwrap(), |a: Dg, i| h(tweak(T_APP, 0, 0, i as u64), &a, &[0; 8]));
    let d = statement_b(&own, &cb, &k, &parities(&z));
    let t0 = Instant::now();
    let ok_b = pb.as_ref().is_some_and(|p| verify(ci, &[1, d[0], d[1], d[2], d[3], 0, 0, 0], p).0);
    co.verify_b += ms(t0);
    co.bytes += pf.bytes();
    co.bytes_b += pb.map_or(0, |p| 8 * p.len());
    if mode == 0 && it == 0 {
        // Tampering with a finished proof. A flipped tag changes the hashed context and so every challenge; modes 1 to
        // 9 test the link's equations.
        let tags = (0..F_BITS)
            .filter(|&i| {
                let mut z2 = z.clone();
                z2[i] ^= 1 << (i as u32 % pr.lm);
                let (cx, w2) = claims(z2);
                !qverify(&st.tree[1], nb, nd, &cx, &w2, &pf)
            })
            .count();
        let proofs = (0..60)
            .filter(|&i| {
                let mut q = pf.clone();
                match i % 6 {
                    0 => q.px[i % SP][i] ^= 1,
                    1 => q.li[i % SL][i] ^= 1,
                    2 => q.qu[i % SL][i] ^= 1,
                    3 => q.cols[i][1] ^= 1,
                    4 => q.salts[i] ^= 1,
                    _ => q.sib[i][0] ^= 1,
                }
                !qverify(&st.tree[1], nb, nd, &ctx, &wt, &q)
            })
            .count();
        // One polynomial altered before the columns are opened, so that the Merkle paths hold: a wrong, an unreduced or
        // an extra coefficient. Then a spare sibling.
        let reopened = (0..75)
            .filter(|&i| {
                let alter = |p: &mut Pf, _: &[u64]| {
                    let f = p.px.iter_mut().chain(&mut p.li).chain(&mut p.qu).nth(i % 25).unwrap();
                    match i / 25 {
                        0 => f[1] = (f[1] + 1) % Q,
                        1 => f[1] += Q,
                        _ => f.extend([0, 0]),
                    }
                };
                !qverify(&st.tree[1], nb, nd, &ctx, &wt, &qprove_with(&st, &ctx, &wt, &alter))
            })
            .count();
        let spare = {
            let mut q = pf.clone();
            q.sib.push([0; 4]);
            !qverify(&st.tree[1], nb, nd, &ctx, &wt, &q)
        };
        println!(
            "  tag flips rejected {tags}/{F_BITS}, proof flips rejected {proofs}/60, altered and reopened {reopened}/75, spare sibling {spare}"
        );
        if pr.ad == Adapter::Hash {
            // Controls. If the key did not hash c_B, a pad chosen after the key would link another value. Two keys on
            // one pad confirm a guess of w.
            let (mut w2, mut c) = (wb.clone(), Cx::native());
            w2[0] ^= 1;
            side_b(
                &mut c,
                &w2,
                0,
                Some((pr, &Opening { p: vec![o.p[0] + k[0]], secret: o.secret }, &k, &parities(&z))),
            );
            println!("  mutant: a key without c_B is forged: {}", c.ok);
            let (k2, y0) = (key(&st.tree[1], &[1; 4], pr), vec![0; pr.m()]);
            let sum = |y: &[u64]| (parities(&tag(&k, &w, y, pr))[0] + parities(&tag(&k2, &w, y, pr))[0]).0;
            println!("  mutant: a reused pad confirms w: {}", sum(&y) == sum(&y0));
        }
    }
    (test(&z, pr), ok_a, ok_b)
}
fn main() {
    assert!(pw(root(N), N as u64 / 2) == Q - 1 && pw(10, N as u64) != 1);
    let (sh, r) = (Shape::parse("10,49,1,1,8,0,192,6,13,34,18,4,12,24,20"), 10);
    let f = r as f64;
    println!("side B: round error 2^-{:.1}", sh.bits());
    for n in [256, 16384] {
        let am = fq(&[7; 4], 0, NEQ * n);
        let (ci, cn) = circuit(&sh, n, None);
        let mut co = Cost::default();
        for it in 0..r {
            let sd = [it, 3, 2, 1];
            let wb = prg(&sd, 1, n / 64)[..n / 64].to_vec();
            let w = bits(&wb);
            let t = targets(&am, &w);
            let wt = |s: &Dg| own_weights(s, &am, &t, n, n / K);
            let t0 = Instant::now();
            let st = commit(&table(&w, &[]), n / K, &sd);
            co.commit += ms(t0);
            let t0 = Instant::now();
            let pf = qprove(&st, &sd, &wt);
            co.prove += ms(t0);
            let t0 = Instant::now();
            assert!(qverify(&st.tree[1], n / K, n / K, &sd, &wt, &pf));
            co.verify += ms(t0);
            let t0 = Instant::now();
            let mut c = Cx::new(Mode::Witness, &sh);
            side_b(&mut c, &wb, FILL, None);
            let pb = prove(&ci, &ci.vk, c.finish().0, &sd, false).unwrap();
            co.prove_b += ms(t0);
            co.bytes += pf.bytes();
            co.bytes_b += 8 * pb.len();
        }
        println!(
            "n={n} no link: side B has {} hash calls, {} products; mean bytes of side A {:.0}",
            cn.hash,
            cn.mul,
            co.bytes as f64 / f
        );
        eprintln!(
            "n={n} no link: A commit {:.1} prove {:.1} verify {:.1} ms; B prove {:.0} ms, {:.0} bytes",
            co.commit / f,
            co.prove / f,
            co.verify / f,
            co.prove_b / f,
            co.bytes_b as f64 / f
        );
        // (keys, log M, d, adapter); the last line has a small M, so that honest provers often restart
        let sets = if n == 256 {
            vec![(1, 14, 12, Adapter::Hash), (3, 13, 35, Adapter::List), (1, 11, 22, Adapter::Hash)]
        } else {
            vec![(1, 21, 10, Adapter::Hash), (3, 20, 31, Adapter::List)]
        };
        for (keys, lm, d, ad) in sets {
            let (ci, cn) = circuit(&sh, n, Some(Par::new(n, keys, lm, d, ad, &[])));
            let prog = [&hs(4, &am)[..], &ci.vk, &sh.encode()].concat();
            let pr = Par::new(n, keys, lm, d, ad, &prog);
            let name = format!("n={n} {ad:?} adapter, m={} log M={lm} d={d}", pr.m());
            println!(
                "{name}: side B has {} hash calls, {} products; tag and c_B {} bytes",
                cn.hash,
                cn.mul,
                pr.bytes()
            );
            let mut co = Cost::default();
            let ok = (0..r).filter(|&it| run(pr, &am, &ci, it, 0, &mut co) == (true, true, true)).count();
            println!("  honest {ok}/{r}, restarts {}, mean bytes of side A {:.0}", co.restarts, co.bytes as f64 / f);
            if lm == 11 {
                continue;
            }
            eprintln!(
                "{name}: A commit {:.1} prove {:.1} verify {:.1} ms (weights {:.2}); tag and c_B {:.2} ms; B prove {:.0} verify {:.1} ms, {:.0} bytes",
                co.commit / f,
                co.prove / f,
                co.verify / f,
                co.weights / f,
                co.tag / f,
                co.prove_b / f,
                co.verify_b / f,
                co.bytes_b as f64 / f
            );
            for mode in 1..10 {
                let v: Vec<_> = (100..105).map(|it| run(pr, &am, &ci, it, mode, &mut Cost::default())).collect();
                println!(
                    "  cheat {mode}: (test, A, B) {:?}, accepted {}/5",
                    v[0],
                    v.iter().filter(|x| **x == (true, true, true)).count()
                )
            }
            if (n, ad) == (256, Adapter::Hash) {
                replay::replay(&am, &prog)
            }
        }
    }
}
