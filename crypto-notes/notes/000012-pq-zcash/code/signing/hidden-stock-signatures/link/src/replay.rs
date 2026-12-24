//! What repeated randomness reveals, and rank checks on side A's masks.
use crate::{ligero::*, link::*};
use prover::{field::*, hash::*};
/// One host seed under several shapes, programs, contexts, batch roots and witnesses, for n = 256 and the hash adapter.
/// derived: the randomness of Proposition 2; otherwise the seed is used as it is.
pub fn replay(am: &[u64], prog: &[u64]) {
    let n = 256;
    let host = [5, 5, 5, 5];
    let wb0 = prg(&[6; 4], 1, 4);
    let rec = |derived: bool, pr: Par, wb: &[u64], lab: u64, rt: u64| {
        let w = bits(wb);
        let mut t: Vec<u64> = (0..NEQ).map(|e| (0..n).map(|j| am[e * n + j] * w[j]).sum::<u64>() % Q).collect();
        t.push(lab);
        let sd = if derived { randomness(&host, pr, &t, &w, wb, 0) } else { host };
        let (y, o) = pads(&sd, pr, wb);
        let msg = table(&w, &y);
        let st = if derived { commit(&msg, 1, &hs(6, &sd)) } else { commit0(&msg, 1, &hs(6, &sd)) };
        let cb = commit_b(pr, wb, &o).0;
        let a = key(&st.tree[1], &if rt == 0 { cb.clone() } else { hs(5, &[&cb[..], &[rt; 4]].concat()).to_vec() }, pr);
        let z = tag(&a, &w, &y, pr);
        let ctx = hs(8, &[&pr.id[..], &cb, &z, &t].concat());
        let pf = qprove(&st, &ctx, &|s: &Dg| {
            let (mut wv, mut b) = own_weights(s, am, &t, n, 2);
            link_weights(s, &a, &z, pr, &mut wv, &mut b);
            (wv, b)
        });
        let js = pos(&hs(2, &[st.tree[1], ctx].concat()), &pf);
        (a[0], z, pf, js, st, cb)
    };
    let w = bits(&wb0);
    let par = |lm, d, prog: &[u64]| Par::new(n, 1, lm, d, Adapter::Hash, prog);
    let p0 = par(14, 12, prog);
    let tags = |v: &[(F, Vec<u64>)]| {
        let c: Vec<_> = v.iter().map(|x| cols(x.0, n)).collect();
        let mut m = vec![];
        let mut tr = 0; // differences of tags, public data only
        for k in 1..v.len() {
            for r in 0..F_BITS {
                let mut e: Vec<u64> = (0..n)
                    .map(|j| (Q + (c[k][j].0[r / 64] >> (r % 64) & 1) - (c[0][j].0[r / 64] >> (r % 64) & 1)) % Q)
                    .collect();
                let d = (v[k].1[r] + (1 << 15) + 8192 - v[0].1[r]) & 16383;
                e.push((d + Q - 8192) % Q);
                tr += (e.iter().zip(&w).map(|(a, b)| a * b).sum::<u64>() % Q == e[n]) as usize;
                m.push(e)
            }
        }
        let l = m.len();
        let rk = rank(&mut m, n);
        format!(
            "true equations {}/{}, rank {}, bits solved {}/256",
            tr,
            l,
            rk,
            if rk == n { (0..n).filter(|&j| m[j][n] == w[j]).count() } else { 0 }
        )
    };
    for derived in [false, true] {
        let az = |x: (F, Vec<u64>, Pf, Vec<usize>, St, Vec<u64>)| (x.0, x.1);
        let sh: Vec<_> =
            [p0, par(14, 11, prog), par(15, 12, prog)].iter().map(|&p| az(rec(derived, p, &wb0, 0, 0))).collect();
        println!("derived={} 2 shapes: {}; 3 shapes: {}", derived, tags(&sh[..2]), tags(&sh));
        let pg: Vec<_> = (0..3).map(|i| az(rec(derived, par(14, 12, &[prog, &[i]].concat()), &wb0, 0, 0))).collect();
        println!("derived={} 3 programs: {}", derived, tags(&pg));
        let ro: Vec<_> = (1..4).map(|i| az(rec(derived, p0, &wb0, 0, i))).collect();
        println!("derived={} 3 batch roots (chosen after the commitments): {}", derived, tags(&ro));
        let mut pt = std::collections::BTreeMap::new();
        let mut c2 = 0;
        for l in 0..4 {
            let r = rec(derived, p0, &wb0, l, 0);
            for (c, &j) in r.2.cols.iter().zip(&r.3) {
                pt.insert(j, c[0]);
            }
            if l == 1 {
                c2 = pt.len()
            }
        }
        let mut m: Vec<Vec<u64>> = pt
            .iter()
            .take(KP)
            .map(|(&j, &v)| {
                let x = 10 * pw(root(N), j as u64) % Q;
                let mut e = vec![1; KP + 1];
                for i in 1..KP {
                    e[i] = e[i - 1] * x % Q
                }
                e[KP] = v;
                e
            })
            .collect();
        rank(&mut m, KP);
        let mut f: Vec<u64> = (0..K).map(|i| (m[i][KP] + m[i + K][KP]) % Q).collect();
        ntt(&mut f, root(K));
        println!(
            "derived={} contexts: columns after 2 = {}, after 4 = {}, bits interpolated {}/256",
            derived,
            c2,
            pt.len(),
            (0..n).filter(|&j| f[j] == w[j]).count()
        );
        let mut w2 = wb0.clone();
        w2[3] ^= 1;
        let (a, b) = (rec(derived, p0, &wb0, 0, 0), rec(derived, p0, &w2, 0, 0));
        println!(
            "derived={} 2 witnesses: shared mask rows {}/{}, shared salts {}",
            derived,
            (0..a.4.co.len()).filter(|&i| a.4.co[i][K..] == b.4.co[i][K..]).count(),
            a.4.co.len(),
            a.4.salt == b.4.salt
        );
        let c = rec(derived, p0, &wb0, 0, 0);
        println!("derived={} exact replay identical: {}", derived, a.1 == c.1 && a.2 == c.2 && a.5 == c.5);
        if derived {
            for lin in [true, false] {
                let xs: Vec<u64> = a.3.iter().map(|&j| 10 * pw(root(N), j as u64) % Q).collect(); // rank of mask pair -> (sent polynomial, opened columns)
                let img = |i: usize| {
                    let (h, c) = (i / KP, i % KP);
                    let mut e = vec![0; 768 + 2 * T];
                    e[c + h * K] = 1;
                    for (k, &x) in xs.iter().enumerate() {
                        e[768 + h * T + k] = pw(x, c as u64)
                    }
                    e
                };
                let mut m: Vec<Vec<u64>> = (lin as usize..2 * KP)
                    .map(|i| {
                        let mut e = img(i);
                        if lin && i % K == 0 {
                            for (x, y) in e.iter_mut().zip(img(0)) {
                                *x = (*x + Q - y) % Q
                            }
                        }
                        e
                    })
                    .collect();
                println!(
                    "ZK rank mask pair lin={} {} (needed {})",
                    lin,
                    rank(&mut m, 768 + 2 * T),
                    768 + T - lin as usize
                )
            }
            let mut m: Vec<Vec<u64>> = (0..K)
                .map(|c| {
                    a.3.iter()
                        .map(|&j| {
                            let x = 10 * pw(root(N), j as u64) % Q;
                            (pw(x, K as u64) + Q - 1) * pw(x, c as u64) % Q
                        })
                        .collect()
                })
                .collect();
            println!("ZK rank data row {} (needed {})", rank(&mut m, T), T)
        }
    }
}
