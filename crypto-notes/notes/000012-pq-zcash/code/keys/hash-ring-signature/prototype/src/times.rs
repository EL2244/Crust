// Timings, in milliseconds on one core.
use crate::*;
fn ms(t: T) -> f64 {
    1e3 * t.elapsed().as_secs_f64()
}
fn at(v: &[f64], q: f64) -> f64 {
    let mut v = v.to_vec();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[(q * (v.len() - 1) as f64).round() as usize]
}
fn mean(v: &[f64]) -> f64 {
    v.iter().sum::<f64>() / v.len() as f64
}
// One size. Every figure is a median over the runs, each with new challenges, except the two means.
//   make    a key or note with one invoice (21 runs)
//   prove   the whole prover, with the pass (in the split form, the server's answer)
//   pass    that pass alone, and rest the prover without it
//   verify  the verifier with the table
//   hint    making the hint
//   check   the verifier with a hint and its sketch
//   junk    rejecting a copy with one bit of pi changed, the last field tested before the table
//   hash    hashing the ring at 32 bytes per key (one run)
pub fn times(set: &str, p: Par, sh: Sh, lg: usize, runs: usize) {
    assert!(runs < 256);
    let rows = 1 << lg;
    let mut l = Ledger::new(p, sh);
    l.rows.reserve_exact(rows + 16);
    junk(&mut l, rows / 2);
    let make: Vec<f64> = (0..21)
        .map(|_| {
            let t = T::now();
            wal(&l, 1);
            ms(t)
        })
        .collect();
    let a = wal(&l, 6);
    let (ab, o, fee) = if sh.ring {
        l.push(&[[0, 0, a.i[0].al[0], a.i[0].al[1], 0]]);
        junk(&mut l, rows / 2 - 1);
        ([0, 0], vec![], 0)
    } else {
        let o = [(a.i[2].clone(), 5000), (a.i[3].clone(), 999)];
        let tx = mk(&l, &a, [0, 1], 0, &o, &l.st(1, -6000), false, None, &id).unwrap();
        assert!(l.apply(&tx, &M));
        junk(&mut l, rows / 2 - 2);
        ([2, 3], vec![(a.i[4].clone(), 4989), (a.i[5].clone(), 1000)], 10)
    };
    // the wallet knows its rows, so finding them is not timed
    let ins: Vec<In> = (0..sh.nin()).map(|s| l.input(&a.n[ab[s]], &a.i[ab[s]], 0, rows)).collect();
    let st = l.st(fee, 0);
    let mut v = vec![vec![]; 7];
    for i in 0..runs {
        // another start of the counters gives new challenges
        unsafe { SKIP = (i as u32) << 24 }
        let ps = std::cell::Cell::new(0.);
        let pass = |r: &[K; 2], s: &[Sel]| {
            let t = T::now();
            let f = if sh.split { l.hint(r, s) } else { fold(&l.rows, l.nb(), r, s) };
            ps.set(ms(t));
            if sh.split { l.sk.check(rows, r, s, &f) } else { Some(f) }
        };
        let t = T::now();
        let tx = prove(&p, &sh, &st, &rnd(), &ins, &o, &pass, false, None).unwrap();
        let tp = ms(t);
        let ps = ps.get();
        let t = T::now();
        assert!(l.check(&tx, &M).is_some());
        let tv = ms(t);
        let h = vsk(&l, &tx, 0);
        assert!(h.0);
        let b = 8 * tx.len() - sh.nin() * (256 + 8 * p.ka * p.topen + 256 * p.tau) - 32 - p.tau * p.l - 64;
        let mut bad = tx.clone();
        bad[b / 8] ^= 1 << (b % 8);
        let t = T::now();
        assert!(l.check(&bad, &M).is_none());
        let tj = ms(t);
        for (x, y) in v.iter_mut().zip([tp, ps, tp - ps, tv, 1e3 * h.2, 1e3 * h.1, tj]) {
            x.push(y)
        }
    }
    unsafe { SKIP = 0 }
    let mut hash = 0.;
    if sh.ring {
        let mut h = blake3::Hasher::new();
        for c in l.rows.chunks(1 << 15) {
            let b = kb(&c.iter().flat_map(|r| [r[2], r[3]]).collect::<Vec<_>>());
            let t = T::now();
            h.update(&b);
            hash += ms(t)
        }
        std::hint::black_box(h.finalize());
    }
    let m = |i: usize| at(&v[i], 0.5);
    println!(
        "time set={} form={} shape={},{},{},{} lg={} kappa={} runs={} make={:.1} prove={:.1} prove_mean={:.1} pass={:.1} rest={:.1} rest_mean={:.1} verify={:.1} hint={:.1} check={:.1} junk={:.1} hash={:.1}",
        set,
        if sh.ring {
            "R"
        } else if sh.split {
            "S"
        } else {
            "D"
        },
        p.mb,
        p.db,
        p.mt,
        p.dt,
        lg,
        8 * p.ka,
        runs,
        at(&make, 0.5),
        m(0),
        mean(&v[0]),
        m(1),
        m(2),
        mean(&v[2]),
        m(3),
        m(4),
        m(5),
        m(6),
        hash
    )
}
// The forger of reopen gives up after this many queries for the opening challenge.
pub const FORGER_QUERIES: u32 = 1 << 28;
pub fn reopen_trials(n: usize) {
    let (mut q, mut s) = (vec![], vec![]);
    for i in 0..n {
        let r = reopen();
        match r {
            Some(r) => println!("trial {}: forged after 2^{:.1} queries, {:.2} s", i, (r.0 as f64).log2(), r.1),
            None => println!("trial {}: no forgery", i),
        }
        q.push(r.map_or(f64::INFINITY, |r| (r.0 as f64).log2()));
        s.push(r.map_or(f64::INFINITY, |r| r.1))
    }
    println!(
        "ring of 1,001 keys, small set: {} of {} trials forged within 2^28 queries; median over all trials 2^{:.1} queries, {:.1} s; {} within 10 s",
        q.iter().filter(|x| x.is_finite()).count(),
        n,
        at(&q, 0.5),
        at(&s, 0.5),
        s.iter().filter(|x| **x <= 10.).count()
    )
}
// The verifier's pass for two inputs at P2, beside the same pass at P1. At P2 a row has seven elements
// of GF(2^128), and challenges lie in GF(2^256) = GF(2^128)[y]/(y^2+y+B).
type L = [K; 2];
const B: K = 1 << 121;
fn mul2(a: L, b: L) -> L {
    let h = mul(a[1], b[1]);
    [mul(a[0], b[0]) ^ mul(h, B), mul(a[0], b[1]) ^ mul(a[1], b[0]) ^ h]
}
fn fold2(t: &[[K; 7]], r: &[L; 3], sel: &[Vec<L>]) -> Vec<[L; 2]> {
    let e: Vec<[L; 2]> = t
        .iter()
        .map(|x| {
            let mut a = [Acc::new(); 4];
            for i in 0..2 {
                a[i].mac(r[0][i], x[4]);
                a[i].mac(r[1][i], x[5]);
                a[i].mac(r[2][i], x[6]);
                a[2 + i].mac(r[0][i], x[1]);
                a[2 + i].mac(r[1][i], x[2])
            }
            [[a[0].get() ^ x[3], a[1].get()], [a[2].get() ^ x[0], a[3].get()]]
        })
        .collect();
    sel.iter()
        .map(|s| {
            let mut a = [[Acc::new(); 3]; 2];
            for (x, y) in s.iter().zip(&e) {
                for i in 0..2 {
                    a[i][0].mac(x[0], y[i][0]);
                    a[i][1].mac(x[1], y[i][1]);
                    a[i][2].mac(x[0] ^ x[1], y[i][0] ^ y[i][1])
                }
            }
            a.map(|a| {
                let (l, h, m) = (a[0].get(), a[1].get(), a[2].get());
                [l ^ mul(h, B), m ^ l]
            })
        })
        .collect()
}
pub fn pass_p2() {
    let (mut x, mut tr) = (B, 0);
    for _ in 0..128 {
        tr ^= x;
        x = mul(x, x)
    }
    assert!(tr == 1); // y^2+y+B is irreducible
    let (nb, n) = (1035, 1 << 24);
    let w = xk(99, &[], 7 * n);
    let t2: Vec<[K; 7]> = w.chunks(7).map(|c| c.try_into().unwrap()).collect();
    let t1: Vec<Row> = w.chunks(7).map(|c| c[..5].try_into().unwrap()).collect();
    drop(w);
    let c = xk(98, &[], 6 + 4 * nb);
    let r = [[c[0], c[1]], [c[2], c[3]], [c[4], c[5]]];
    let s2: Vec<Vec<L>> = c[6..].chunks(2 * nb).map(|v| v.chunks(2).map(|x| [x[0], x[1]]).collect()).collect();
    let s1: Vec<Sel> = c[6..].chunks(nb).take(2).map(|v| sparse(v.to_vec())).collect();
    // the fast fold against the definition, on one tile
    let ad = |a: L, b: L| [a[0] ^ b[0], a[1] ^ b[1]];
    let mut y = [[0; 2]; 2];
    for (x, s) in t2[..nb].iter().zip(&s2[0]) {
        let k = |i: usize| [x[i], 0];
        let f1 = ad(ad(k(3), mul2(r[0], k(4))), ad(mul2(r[1], k(5)), mul2(r[2], k(6))));
        let f2 = ad(k(0), ad(mul2(r[0], k(1)), mul2(r[1], k(2))));
        y = [ad(y[0], mul2(*s, f1)), ad(y[1], mul2(*s, f2))]
    }
    assert!(fold2(&t2[..nb], &r, &s2)[0] == y);
    let (mut a, mut b) = (vec![], vec![]);
    for _ in 0..9 {
        let t = T::now();
        std::hint::black_box(fold(&t1, nb, &[c[0], c[1]], &s1));
        a.push(ms(t));
        let t = T::now();
        std::hint::black_box(t2.chunks(nb).map(|t| fold2(t, &r, &s2)).collect::<Vec<_>>());
        b.push(ms(t))
    }
    let (a, b) = (at(&a, 0.5), at(&b, 0.5));
    println!("pass lg=24 runs=9 p1={:.1} p2={:.1} ratio={:.2}", a, b, b / a)
}
// Wallet time in the split form, over 200 runs, without the server. The shape is that of 2^26 rows,
// which fill 64,839 tiles of 1,035. The sketch and fold are all zero, so no table is built; the
// prover does the same work, but its proofs are only timed.
pub fn wallet() {
    for nm in ["s", "f"] {
        let p = par(nm, (46, 2, 75, 3));
        let sh = Sh { split: true, ring: false };
        let mut l = Ledger::new(p, sh);
        junk(&mut l, 1035);
        let a = wal(&l, 4);
        let nt = 64839;
        l.sk.w = xk(1, &[], nt);
        l.sk.s = vec![[0; 5]; 1035];
        let r0 = nt * 1035;
        let mut ins: Vec<In> = (0..2).map(|s| l.input(&a.n[s], &a.i[s], 0, 1035)).collect();
        for i in ins.iter_mut() {
            i.ti = nt / 2;
            i.tile = l.rows.clone();
            i.top = unrank(nt / 2, 75, 3);
            i.bot = 3
        }
        let f = vec![vec![[0 as K; 2]; nt]; 2];
        let mut v = vec![];
        for _ in 0..200 {
            let t = T::now();
            prove(
                &p,
                &sh,
                &St { r0, ..l.st(0, 0) },
                &rnd(),
                &ins,
                &[(a.i[2].clone(), 0), (a.i[3].clone(), 0)],
                &|r, s| l.sk.check(r0, r, s, &f),
                true,
                None,
            )
            .unwrap();
            v.push(ms(t))
        }
        println!(
            "wallet set={} form=S lg=26 runs=200 median={:.1} mean={:.1} p95={:.1}",
            nm,
            at(&v, 0.5),
            mean(&v),
            at(&v, 0.95)
        )
    }
}
