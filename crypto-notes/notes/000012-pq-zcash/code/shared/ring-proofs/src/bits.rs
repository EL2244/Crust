//! Bit gadgets of a region: Keccak-f and SampleInBall.
use prover::hash::{RC, RHO};
use prover::region::*;
fn and(r: &mut Region, a: N, b: N) -> N {
    let w = r.and(a, b, 0);
    r.id(w)
}
fn never(r: &mut Region, a: N, b: N) {
    r.rows.push([a, b, 0]);
}
fn kon(r: &mut Region, f: impl Fn(usize) -> bool) -> N {
    r.leaf(0, (0..64).fold(0, |s, l| s | (f(l) as u64) << l), 0)
}
/// A lane of Keccak's state: a committed word (0 for none) plus a constant.
pub type Lane = (u32, u64);
fn pi(i: usize) -> usize {
    i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
}
fn rot(x: Lane, k: u8) -> [(u32, u64, u8); 2] {
    [(x.0, if x.0 == 0 { 0 } else { !0 }, k % 64), (0, x.1.rotate_left(k as u32), 0)]
}
/// Keccak-f; returns the first n lanes, lane i xored with next[i].
pub fn keccak(r: &mut Region, mut a: Vec<Lane>, n: usize, next: &[N]) -> Vec<Lane> {
    for t in 0..24 {
        let m = if t == 23 { n } else { 25 };
        r.begin(1);
        let col = |x: usize, k: u8| -> Vec<_> {
            (0..5).flat_map(|y| [rot(a[(x + 4) % 5 + 5 * y], k), rot(a[(x + 1) % 5 + 5 * y], k + 1)].concat()).collect()
        };
        let mut b = [0; 25];
        for i in 0..25 {
            if pi(i) / 5 * 5 < m {
                b[pi(i)] = r.sum([rot(a[i], RHO[i] as u8).to_vec(), col(i % 5, RHO[i] as u8)].concat());
            }
        }
        a = (0..m)
            .map(|i| {
                let (u, mut c) = (r.not(b[i / 5 * 5 + (i + 1) % 5]), b[i]);
                if t == 23 {
                    c = r.xor(c, *next.get(i).unwrap_or(&0));
                }
                if i == 0 {
                    let k = r.leaf(0, RC[t], 0);
                    c = r.xor(c, k);
                }
                (r.and(u, b[i / 5 * 5 + (i + 2) % 5], c), 0)
            })
            .collect();
        r.end();
    }
    a
}
pub fn padded(mut a: Vec<Lane>) -> Vec<Lane> {
    a.push((0, 31));
    a.resize(25, (0, 0));
    a[16].1 ^= 1 << 63;
    a
}
/// 128-lane right shift of two committed words
fn shr(r: &mut Region, w: [u32; 2], k: u32) -> [N; 2] {
    if k == 64 {
        [r.id(w[1]), 0]
    } else {
        [r.sum(vec![(w[0], !0 << k, 64 - k as u8), (w[1], !(!0 << k), 64 - k as u8)]), r.leaf(w[1], !0 << k, 64 - k as u8)]
    }
}
pub fn spread(r: &mut Region, f: impl Fn(usize) -> (u32, usize)) -> N {
    r.gather1((0..64).map(|l| {
        let (w, s) = f(l);
        B::W(w, s as u8, false)
    }))
}
/// SampleInBall on 17 committed lanes; rej = two input words marking rejected bytes. Returns c + 1 in two planes,
/// as the first word for each 64 coefficients. There is a solution just when the sampler ends within these 136 bytes.
pub fn ball_in(r: &mut Region, tau: usize, s: &[u32], rej: [u32; 2]) -> Vec<u32> {
    let by: Vec<[N; 2]> = (0..8).map(|b| [0, 1].map(|u| spread(r, |l| (s[1 + 8 * u + l / 8], l % 8 * 8 + b)))).collect();
    let mut m = rej.map(|w| {
        let x = r.id(w);
        r.not(x)
    });
    let mut x: Vec<[N; 2]> = by.iter().map(|b| [and(r, b[0], m[0]), and(r, b[1], m[1])]).collect();
    let (mut mk, mut d) = (rej, vec![]);
    // mk marks the rejections whose rank is a multiple of 2^k; p = parity of the marks below a lane = bit k of the number of earlier rejections
    for k in 0..7 {
        let p = [0, 1]
            .map(|u| r.sum((1..64).map(|j| (mk[u], !0 >> j, j)).chain((0..64 * u as u8).map(|j| (mk[0], !0, j))).collect()));
        let p = p.map(|x| {
            let w = r.and(0, 0, x);
            r.id(w)
        });
        d.push(p);
        let mv = [r.and(p[0], m[0], 0), r.and(p[1], m[1], 0)];
        let g = mv.map(|w| r.id(w));
        for y in [&mut m].into_iter().chain(&mut x).enumerate() {
            let t = if y.0 == 0 { mv } else { [r.and(y.1[0], g[0], 0), r.and(y.1[1], g[1], 0)] };
            let h = shr(r, t, 1 << k);
            for u in 0..2 {
                let e = r.id(t[u]);
                let e = r.xor(e, h[u]);
                y.1[u] = r.xor(y.1[u], e);
            }
        }
        if k < 6 {
            mk = [0, 1].map(|u| {
                let e = r.id(mk[u]);
                r.and(e, p[u], 0)
            });
        }
    }
    for u in 0..2 {
        let c = (0..9)
            .map(|i| {
                let mut v = vec![kon(r, |l| (255 + tau - 64 * u - l) >> i & 1 == 1)];
                if i < 8 {
                    v.push(by[i][u]);
                }
                if i < 7 {
                    v.push(d[i][u]);
                }
                v
            })
            .collect();
        let o = r.columns(c, 1023)[9];
        let e = r.id(rej[u]);
        let e = r.xor(o, e);
        r.zero(e);
    }
    let (e, k) = (r.not(m[0]), kon(r, |l| l < tau));
    never(r, e, k);
    let ind: Vec<Vec<u32>> = (0..2)
        .map(|h| {
            let q: Vec<[N; 4]> = (0..2)
                .map(|g| {
                    let (a, b) = (x[4 * h + 2 * g][0], x[4 * h + 2 * g + 1][0]);
                    let p = and(r, a, b);
                    let (a, b) = (r.xor(a, p), r.xor(b, p));
                    let n = r.xor(a, b);
                    let n = r.xor(n, p);
                    [r.not(n), a, b, p]
                })
                .collect();
            (0..16).map(|v| r.and(q[0][v % 4], q[1][v / 4], 0)).collect()
        })
        .collect();
    let (mut nz, mut sg) = ([0; 4], [0; 4]);
    for t in 0..tau {
        let e = r.gather1((0..33).map(|l| B::W(if l < 32 { ind[l / 16][l % 16] } else { s[0] }, t as u8, false)));
        let x: Vec<N> = nz.iter().map(|&x| r.not(x)).collect();
        r.begin(4);
        let e = r.and(0, 0, e);
        let (a, sn, mut p, mut o) =
            (spread(r, |l| (e, l % 16)), spread(r, |_| (e, 32)), vec![(0, 1, 0), (e, 1 << 32, 33)], vec![]);
        for u in 0..4 {
            let b = spread(r, |l| (e, 16 + 4 * u + l / 16));
            let (on, y) = (and(r, a, b), r.xor(sg[u], sn));
            let (x, y) = (r.and(on, x[u], 0), r.and(on, y, 0));
            for l in 0..64 {
                p.push((x, 1 << l, (64 - l) % 64));
                p.push((y, 1 << l, (65 - l) % 64));
            }
            o.push((x, y));
        }
        let p = r.sum(p);
        let p = r.and(0, 0, p);
        r.end();
        let i = (64 - tau + t) as u8;
        for u in 0..4 {
            let m = (u == 3) as u64;
            let (x, y) = (r.sum(vec![(o[u].0, !0, 0), (p, m, i)]), r.sum(vec![(o[u].1, !0, 0), (p, 2 * m, i - 1)]));
            nz[u] = r.xor(nz[u], x);
            sg[u] = r.xor(sg[u], y);
        }
    }
    (0..4)
        .map(|u| {
            let (a, b) = (r.not(nz[u]), r.xor(nz[u], sg[u]));
            let w = r.and(0, 0, a);
            r.and(0, 0, b);
            w
        })
        .collect()
}
/// The words rej for a stream of 136 bytes.
pub fn rejected(tau: usize, b: &[u8]) -> [u64; 2] {
    let (mut i, mut o) = (256 - tau, [0; 2]);
    for (p, x) in b[8..136].iter().enumerate() {
        if *x as usize > i {
            o[p / 64] |= 1 << (p % 64);
        } else {
            i += 1;
        }
    }
    o
}
