//! Form X, bit constraints: the key's hash (Lemma T), the candidates (A), rejection sampling (J) and the comparison with E (D).
use mldsa::native::{pi, rc, Q, RHO};
use mldsa::Lane;
use prover::region::{Region, N};
use std::collections::BTreeMap;

/// A committed bit: word and position in it.
type Bit = (u32, usize);

/// The word whose bit l is the committed bit f(l), or zero.
fn gather(r: &mut Region, f: impl Fn(usize) -> Option<Bit>) -> N {
    let mut masks: BTreeMap<(u32, u8), u64> = BTreeMap::new();
    for l in 0..64 {
        if let Some((w, s)) = f(l) {
            *masks.entry((w, ((l + 64 - s) % 64) as u8)).or_default() |= 1 << s;
        }
    }
    r.sum(masks.into_iter().map(|((w, rot), m)| (w, m, rot)).collect())
}

fn and(r: &mut Region, a: N, b: N) -> N {
    let w = r.and(a, b, 0);
    r.id(w)
}

fn or(r: &mut Region, a: N, b: N) -> N {
    let c = r.xor(a, b);
    let w = r.and(a, b, c);
    r.id(w)
}

/// Keccak-f (Lemma K) as one segment, so that the prover treats like permutations together.
/// Returns the first n lanes, with next[i] XORed into lane i.
fn keccak(r: &mut Region, tag: u32, mut a: Vec<Lane>, n: usize, next: &[N]) -> Vec<Lane> {
    let rot = |x: Lane, k: u8| [(x.0, if x.0 == 0 { 0 } else { !0 }, k % 64), (0, x.1.rotate_left(k as u32), 0)];
    r.begin(tag);
    for t in 0..24 {
        let m = if t == 23 { n } else { 25 };
        let mut b = [0; 25];
        for i in (0..25).filter(|i| pi(*i) / 5 * 5 < m) {
            let theta = (0..5).flat_map(|y| [rot(a[(i + 4) % 5 + 5 * y], RHO[i]), rot(a[(i + 1) % 5 + 5 * y], RHO[i] + 1)]);
            b[pi(i)] = r.sum(theta.chain([rot(a[i], RHO[i])]).flatten().collect());
        }
        a = (0..m)
            .map(|i| {
                let (u, mut c) = (r.not(b[i / 5 * 5 + (i + 1) % 5]), b[i]);
                if t == 23 {
                    c = r.xor(c, *next.get(i).unwrap_or(&0));
                }
                if i == 0 {
                    let iota = r.leaf(0, rc(t), 0);
                    c = r.xor(c, iota);
                }
                (r.and(u, b[i / 5 * 5 + (i + 2) % 5], c), 0)
            })
            .collect();
    }
    r.end();
    a
}

/// Lemma T. t1[i][u] is the first of ten planes; bit l of its words belongs to coefficient 64u + l.
pub fn key_hash(r: &mut Region, rho: u32, t1: &[[u32; 4]], tr: u32) {
    let mut msg: Vec<N> = (0..4).map(|i| r.id(rho + i)).collect();
    for poly in t1 {
        for j in 0..40 {
            msg.push(gather(r, |l| {
                let (c, b) = ((64 * j + l) / 10, (64 * j + l) % 10);
                Some((poly[c / 64] + b as u32, c % 64))
            }));
        }
    }
    let (pad, last) = (r.leaf(0, 0x1f, 0), r.leaf(0, 1 << 63, 0));
    msg.push(pad);
    msg.resize(20 * 17 - 1, 0);
    msg.push(last);
    let mut state: Vec<Lane> = (0..17).map(|i| if i < 4 { (rho + i as u32, 0) } else { (r.and(0, 0, msg[i]), 0) }).collect();
    state.resize(25, (0, 0));
    for block in msg[17..].chunks(17) {
        state = keccak(r, 40, state, 25, block);
    }
    for (i, lane) in keccak(r, 40, state, 8, &[]).iter().enumerate() {
        let (a, b) = (r.id(lane.0), r.id(tr + i as u32));
        let d = r.xor(a, b);
        r.zero(d);
    }
}

/// Lemma A: the 105 words of the first five blocks of SHAKE128(rho, j, i).
pub fn stream(r: &mut Region, rho: u32, i: usize, j: usize) -> Vec<u32> {
    let mut state: Vec<Lane> = (0..4).map(|k| (rho + k, 0)).collect();
    state.resize(25, (0, 0));
    state[4].1 = j as u64 | (i as u64) << 8 | 0x1f << 16;
    state[20].1 = 1 << 63;
    let mut out = vec![];
    for block in 0..5 {
        state = keccak(r, 41 + block, state, if block < 4 { 25 } else { 21 }, &[]);
        out.extend(state[..21].iter().map(|x| x.0));
    }
    out
}

/// One bit for each of 280 positions takes five words. Position 4l + u < 256 is bit l of word u, and position 256 + l is bit l of word 4.
fn position(u: usize, l: usize) -> usize {
    if u < 4 { 4 * l + u } else { 256 + l }
}

fn place(w: &[u32], c: usize) -> Bit {
    if c < 256 { (w[c % 4], c / 4) } else { (w[4], c - 256) }
}

/// The five words that hold src(c + d) at position c, and zero beyond the last position.
fn shifted(r: &mut Region, d: usize, src: impl Fn(usize) -> Bit) -> Vec<N> {
    (0..5).map(|u| gather(r, |l| Some(position(u, l) + d).filter(|c| *c < 280).map(&src))).collect()
}

/// Lemma J. Returns the words of the 23 planes: [plane][u].
pub fn rej_ntt_poly(r: &mut Region, stream: &[u32]) -> Vec<Vec<u32>> {
    let candidate = |b: usize| move |c: usize| (stream[(24 * c + b) / 64], (24 * c + b) % 64);
    let planes: Vec<Vec<N>> = (0..23).map(|b| shifted(r, 0, candidate(b))).collect();
    let mut mk: Vec<u32> = (0..5)
        .map(|u| {
            let high = (14..23).fold(planes[13][u], |x, b| and(r, x, planes[b][u]));
            let low = (1..13).fold(planes[0][u], |x, b| or(r, x, planes[b][u]));
            r.and(high, low, 0)
        })
        .collect();
    let mut m: Vec<N> = (0..5).map(|u| r.sum(vec![(mk[u], !0, 0), (0, if u < 4 { !0 } else { (1 << 24) - 1 }, 0)])).collect();
    let mut a: Vec<Vec<u32>> = vec![];
    for k in 0..5 {
        // p: the parity of the marks below each position
        let all = r.sum((0..4).map(|u| (mk[u], !0, 0)).collect());
        let all = r.and(0, 0, all);
        let mut p = vec![r.sum((1..64).map(|j| (all, !0 >> j, j)).collect())];
        for u in 1..4 {
            let x = r.id(mk[u - 1]);
            p.push(r.xor(p[u - 1], x));
        }
        p.push(r.sum((0..64).map(|j| (all, !0, j)).chain((1..24).map(|j| (mk[4], !0 >> j, j))).collect()));
        let mv: Vec<u32> = (0..5).map(|u| r.and(p[u], m[u], 0)).collect();
        let sel = shifted(r, 1 << k, |c| place(&mv, c));
        for u in 0..5 {
            let x = r.id(mv[u]);
            let x = r.xor(x, sel[u]);
            m[u] = r.xor(m[u], x);
        }
        let used = if k < 4 { 5 } else { 4 };
        a = (0..23)
            .map(|b| {
                let (here, above) = if k == 0 {
                    (planes[b].clone(), shifted(r, 1, candidate(b)))
                } else {
                    (a[b].iter().map(|w| r.id(*w)).collect(), shifted(r, 1 << k, |c| place(&a[b], c)))
                };
                (0..used)
                    .map(|u| {
                        let d = r.xor(here[u], above[u]);
                        r.and(sel[u], d, here[u])
                    })
                    .collect()
            })
            .collect();
        if k < 4 {
            mk = (0..5)
                .map(|u| {
                    let x = r.id(mk[u]);
                    r.and(x, p[u], 0)
                })
                .collect();
        }
    }
    for u in 0..4 {
        let empty = r.not(m[u]);
        r.zero(empty);
    }
    a
}

/// Lemma D, for 64 entries: a[b] and x + b are planes of the sampled coefficient and of the entry of E, and k is the prover's word.
pub fn compare(r: &mut Region, a: &[u32], x: u32, mask: i64, k: u32) {
    let (c0, c1) = (mask % Q, mask % Q - Q + (1 << 23));
    let on = |v: i64, b: usize| if v >> b & 1 == 1 { !0 } else { 0 };
    let mut rows = vec![];
    for b in 0..23 {
        let s = r.sum(vec![(x + b as u32, !0, 0), (0, on(mask, b), 0)]);
        let c = r.sum(vec![(k, on(c0 ^ c1, b), 0), (0, on(c0, b), 0)]);
        let a = r.id(a[b]);
        let (sc, sa) = (r.xor(s, c), r.xor(s, a));
        rows.push((sc, sa, r.xor(sc, a)));
    }
    r.zero(rows[0].2);
    for b in 0..23 {
        let next = if b < 22 { rows[b + 1].2 } else { r.id(k) };
        let c = r.xor(rows[b].2, next);
        r.row(rows[b].0, rows[b].1, c);
    }
}
