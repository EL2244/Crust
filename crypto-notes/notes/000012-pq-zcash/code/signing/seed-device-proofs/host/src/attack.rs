//! Key recovery from two replies that were made from one trace and one set of masks (Proposition 4, with the trace's linear constraints).
use crate::{prove::first, *};
struct View { r: Vec<F>, y: Vec<F>, ga: [F; 3], eu: Vec<F>, la: F, /** index, and the entries of W_0 to W_31 and G */ cols: Vec<(usize, Vec<u64>)> }
fn view(t: usize, p: &[u64]) -> View { let (kp, mut st, mut n, mut at, mut last) = (t + 45, start(t), 0, 0, (Z, [0; 8]));
    let mut ab = |k: usize| { for c in p[at..at + k].chunks(8) { let m = std::array::from_fn(|i| *c.get(i).unwrap_or(&0)); last = (st, m); st = h(t_chain(t, n, 0), &st, &m); n += 1; } at += k; (st, [1, 2].map(|s| h(t_chain(t, n - 1, s), &last.0, &last.1)), at) };
    let fs = |w: &[u64]| -> Vec<F> { w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }; ab(40); let (s, sb, a) = ab(16 * t); let ga = [first(&s), first(&sb[0]), first(&sb[1])]; let r = fs(&p[a..a + 9 * kp]); ab(9 * kp);
    for _ in 0..33 { ab(6); } for _ in 0..6 { ab(3); } let u: Vec<F> = (0..5).map(|_| first(&ab(6).0)).collect(); let (s, _, a) = ab(6); let (la, y, eu) = (first(&s), fs(&p[a..a + 3 * kp]), eq_table(&u, F::ONE)); ab(3 * kp); for _ in 0..5 { ab(6); }
    let (s, sb, a) = ab(1); let cols = (0..t).map(|q| { let (ix, w) = (opened(&s, &sb[0], q), &p[a + 48 * q..][..32]); let ch = chi(ix, kp);
        let g = la.inv() * (0..32).fold((0..kp).fold(F::ZERO, |a, c| a + y[c].mulk(ch[c])), |a, l| a + eu[l].mulk(w[l])); (ix, [w, &g.0].concat()) }).collect(); View { r, y, ga, eu, la, cols } }
/// Reduces the first n columns of a matrix over K; returns the pivot columns.
fn reduce(m: &mut Vec<Vec<u64>>, n: usize) -> Vec<usize> { let mut piv = vec![]; for c in 0..n { let k = piv.len(); if let Some(p) = (k..m.len()).find(|&i| m[i][c] != 0) { m.swap(k, p); let iv = kinv(m[k][c]); for x in &mut m[k] { *x = kmul(*x, iv); }
    let q = m[k].clone(); for (i, r) in m.iter_mut().enumerate() { if i != k && r[c] != 0 { let g = r[c]; for j in c..q.len() { r[j] ^= kmul(g, q[j]); } } } piv.push(c); } } piv }
/// A basis of the null space of the first n columns, and the solution for each further column that is zero at the free positions.
fn solve(mut m: Vec<Vec<u64>>, n: usize) -> (Vec<usize>, Vec<Vec<u64>>, Vec<Vec<u64>>) { let piv = reduce(&mut m, n); let free: Vec<usize> = (0..n).filter(|c| !piv.contains(c)).collect();
    let from = |c: usize| { let mut v = vec![0; n]; for (i, &p) in piv.iter().enumerate() { v[p] = m[i][c]; } v };
    (free.clone(), free.iter().map(|&f| { let mut v = from(f); v[f] = 1; v }).collect(), (n..m[0].len()).map(from).collect()) }
/// bit i = Tr(kappa xi^i w)
fn unpack(w: u64) -> u64 { let x = w.reverse_bits(); (0..4).fold(x, |a, i| a ^ (x >> i & 1) * (dual()[i] ^ 1 << (63 - i)).reverse_bits()) }
pub struct Outcome { pub columns: usize, pub unknowns: usize, pub open: usize, pub ask: Option<Dg> }
/// swap: the second build reads D_1 and D_2 in the other order. nk: the attacker knows the nullifier key.
pub fn recover(t: usize, a: &[u64], b: &[u64], swap: bool, nk: Option<Dg>) -> Outcome { let (kp, s, v) = (t + 45, Stmt::read(a), [view(t, a), view(t, b)]);
    let mut cols: Vec<_> = v.iter().flat_map(|x| x.cols.clone()).collect(); cols.sort(); cols.dedup_by_key(|c| c.0);
    // each of the 35 rows over K is known up to the polynomials that vanish at the opened points
    let (free, nul, part) = solve(cols.iter().map(|c| [chi(c.0, kp), c.1.clone()].concat()).collect(), kp);
    // at the free positions, Y, Y' and the sums of the R_e tie the rows together
    let mut e: Vec<Vec<u64>> = vec![]; let mut put = |w: Vec<F>, g: F, rhs: Vec<F>| for i in 0..3 { e.push(w.iter().map(|x| x.0[i]).chain((0..3).map(|j| (g * zeta(j)).0[i])).chain(rhs.iter().map(|x| x.0[i])).collect()); };
    for x in &v { put(x.eu.clone(), x.la, free.iter().map(|&c| x.y[c]).collect()); }
    for i in 0..3 { let j = if swap && i < 2 { 1 - i } else { i }; let pw = |g: F, n: usize| (0..n).fold(F::ONE, |a, _| a * g); let (g, f) = (v[0].ga[i], v[1].ga[j]);
        put((0..32).map(|l| (pw(g, 12 - l / 3) + pw(f, 12 - l / 3)) * zeta(l % 3)).collect(), g + f, free.iter().map(|&c| v[0].r[i * kp + c] + v[1].r[j * kp + c]).collect()); }
    let (_, mix, base) = solve(e, 35); let (na, nb) = (nul.len(), mix.len()); let nw = na * nb + 1;
    // every trace bit as an affine function of the remaining bits; the last word holds the constant
    let mut x = vec![0u64; 65536 * nw]; let ix = |i: usize, l: usize, w: usize| (i + 64 * l + 2048 * w) * nw;
    for w in 0..32 { for l in 0..32 { let c = (0..na).fold(part[l][t + 1 + w], |s, a| s ^ kmul(nul[a][t + 1 + w], base[a][l])); let c = unpack(c); for i in 0..64 { x[ix(i, l, w) + nw - 1] = c >> i & 1; }
        for a in 0..na { for b in 0..nb { let y = kmul(nul[a][t + 1 + w], mix[b][l]); let z = unpack(y) as u128 | (unpack(kmul(kmul(y, 1 << 63), 2)) as u128) << 64; for i in 0..64 { x[ix(i, l, w) + a * nb + b] = (z >> i) as u64; } } } } }
    let mut m: Vec<u64> = vec![]; let mut eqn = |bits: &mut dyn Iterator<Item = usize>, c: u32| { let o = m.len(); m.resize(o + nw, 0); for q in bits { for j in 0..nw { m[o + j] ^= x[q + j]; } } m[o + nw - 1] ^= c as u64; };
    let known = nk.map(|nk| trace(&Keys { zk: Z, ask: Z, nk, cs: Z }, &s)); let calls = if nk.is_some() { 2 } else { 4 };
    for j in 0..8 { for l in 0..32 { eqn(&mut [ix(16, l, POS[j])].into_iter(), 0); } } // the target: the key of call 1
    if let Some(k) = known { for i in 32..64 { for w in 0..32 { for l in 0..32 { eqn(&mut [ix(i, l, w)].into_iter(), k[i][w] >> l & 1); } } } }
    for c in 0..calls { for w in 0..32 { for l in 0..32 { eqn(&mut [ix(16 * c + 15, l, w)].into_iter(), 0); } }
        for hh in 1..15 { for j in 0..4 { let at = |e: Ex, l: usize| -> Vec<usize> { e.iter().map(|&(s, r)| { let (g, w) = place(hh, j, s); ix(16 * c + g, (l + r as usize) % 32, w) }).collect() };
            for e in LIN { for l in 0..32 { eqn(&mut at(e, l).into_iter(), 0); } } for a in ADD { eqn(&mut a.iter().flat_map(|e| at(e, 0)), 0); } } } }
    for n in 0..17 { let p = short(&unit_pub(&s, n).0); for j in 0..8 { for l in 0..32 { eqn(&mut UNITS[n].iter().flat_map(|&(c, u)| unit_words(u, j).into_iter().map(move |(g, w)| ix(16 * c + g, l, w))), p[j] >> l & 1); } } }
    drop(x); eliminate(&mut m, nw, 256); let open = (0..256).filter(|i| m[i * nw..(i + 1) * nw - 1].iter().any(|w| *w != 0)).count();
    let ask: Dg = std::array::from_fn(|q| (0..64).fold(0, |a, i| a | (m[(64 * q + i + 1) * nw - 1] & 1) << i));
    Outcome { columns: cols.len(), unknowns: 64 * (nw - 1), open, ask: (open == 0 && h(ROLE[1], &ask, &join(&s.m, &s.t)) == s.tg).then_some(ask) } }
/// Elimination over GF(2), eight columns at a time. The first keep rows are reduced but never serve as pivots.
fn eliminate(m: &mut [u64], nw: usize, keep: usize) { let (rows, mut top, mut tab) = (m.len() / nw, keep, vec![0u64; 256 * nw]);
    for c in 0..8 * (nw - 1) { let (w, sh) = (c / 8, 8 * (c % 8)); let byte = |m: &[u64], r: usize| (m[r * nw + w] >> sh & 255) as usize; let mut piv: Vec<usize> = vec![]; let mut r = top;
        while r < rows && piv.len() < 8 { let mut b = byte(m, r); for (k, &p) in piv.iter().enumerate() { if b >> p & 1 == 1 { b ^= byte(m, top + k); } }
            if b != 0 { for (k, &p) in piv.iter().enumerate() { if byte(m, r) >> p & 1 == 1 { for j in w..nw { m[r * nw + j] ^= m[(top + k) * nw + j]; } } }
                let (d, p) = (top + piv.len(), b.trailing_zeros() as usize); for j in w..nw { m.swap(r * nw + j, d * nw + j); }
                for k in 0..piv.len() { if byte(m, top + k) >> p & 1 == 1 { for j in w..nw { m[(top + k) * nw + j] ^= m[d * nw + j]; } } } piv.push(p); } r += 1; }
        for b in 1..256usize { let p = b.trailing_zeros() as usize; let (lo, hi) = tab.split_at_mut(b * nw); let prev = &lo[(b & (b - 1)) * nw..];
            match piv.iter().position(|&q| q == p) { Some(k) => for j in w..nw { hi[j] = prev[j] ^ m[(top + k) * nw + j]; }, None => hi[w..nw].copy_from_slice(&prev[w..nw]) } }
        top += piv.len(); for r in (0..keep).chain(top..rows) { let b = byte(m, r); if b != 0 { let (row, q) = (&mut m[r * nw + w..(r + 1) * nw], &tab[b * nw + w..(b + 1) * nw]); for j in 0..row.len() { row[j] ^= q[j]; } } } } }
