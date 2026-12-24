//! Tests of hiding: solving for masks under another table, the simulator that programs one call, and repeated masks.
use crate::copy;
use prover::{circuit::*, field::*, hash::prg, pcs::tensor, product::wpad, prove::*, verify::P_STAR};
use proving::bridge::Second;
use reference::verify::Options;

/// The zone's words and the row G.
type Masks = (Vec<u64>, Vec<F>);
fn masks(sh: &Shape, seed: u64) -> Masks {
    (prg(&[seed, 1, 0, 0], 0, sh.zb() * sh.stride()), prg(&[seed, 1, 0, 0], 1, 3 << sh.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect())
}
fn run(c: &Circuit, w: &Witness, r: &Masks, replay: &[u64], seed: u64) -> Option<(Vec<u64>, Dbg)> {
    let mut d = Dbg { rnd: Some(r.clone()), replay: replay.to_vec(), force: true, ..Default::default() };
    Some((prove_dbg(c, &c.vk, copy(w), &[seed; 4], false, &mut d)?, d))
}
/// Subsets of v that sum to each target.
fn subsets(v: &[F], targets: &[F]) -> Vec<Vec<bool>> {
    let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut pivot: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let reduce = |pivot: &[Option<(F, Vec<bool>)>], x: &mut F, c: &mut Vec<bool>| loop {
        let t = top(x)?;
        let Some((y, d)) = &pivot[t] else { return Some(t) };
        *x += *y;
        c.iter_mut().zip(d).for_each(|(a, b)| *a ^= b);
    };
    for (k, e) in v.iter().enumerate() {
        let (mut x, mut c) = (*e, vec![false; v.len()]);
        c[k] = true;
        if let Some(t) = reduce(&pivot, &mut x, &mut c) { pivot[t] = Some((x, c)); }
    }
    targets.iter().map(|t| {
        let (mut x, mut c) = (*t, vec![false; v.len()]);
        assert!(reduce(&pivot, &mut x, &mut c).is_none(), "the masks do not span the field");
        c
    }).collect()
}
/// Rows of a linear system over K, with n unknowns and the right-hand sides after them.
fn eliminate(m: &mut [Vec<u64>], n: usize) {
    for i in 0..n {
        let k = (i..m.len()).find(|&k| m[k][i] != 0).expect("distinct points");
        m.swap(i, k);
        let v = kinv(m[i][i]);
        m[i].iter_mut().for_each(|x| *x = kmul(*x, v));
        let row = m[i].clone();
        for (k, r) in m.iter_mut().enumerate() {
            let u = r[i];
            if k != i && u != 0 { r.iter_mut().zip(&row).for_each(|(x, y)| *x ^= kmul(u, *y)); }
        }
    }
}

/// A pad that the solver may not use.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Deleted { None, G(usize), W(usize) }
pub struct Explained {
    /// The words in which the two proofs differ, outside step 0 and the openings of level 0.
    pub differ: Vec<usize>,
    pub same_row: bool, pub same_columns: bool,
    /// The place of e0, and of the message under each G-pad and each W-pad.
    pub e0: usize, pub g_pads: Vec<usize>, pub w_pads: Vec<usize>,
    pub pads_distinct: bool,
}
/// Proves from table a, and solves for masks under which table b, with a's statement, gives the same view.
/// The stages are those of the lemma on hiding with lanes (standard-parts G.5).
pub fn explain(c: &Circuit, a: &Witness, b: &Witness, seed: u64, deleted: Deleted) -> Explained {
    let sh = &c.sh;
    let (st, lo, words) = (sh.stride(), sh.lo(), sh.words());
    let mut r = masks(sh, seed);
    let (p, d) = run(c, a, &r, &[], seed).unwrap();
    let mut b = copy(b);
    b.x = a.x;
    let again = |r: &Masks| run(c, &b, r, &p, seed + 1).unwrap();
    let gap = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]);
    let at = |row: usize, position: usize| (position >> lo) * st + (row << lo) + (position & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let least = d.pads.iter().map(|x| x.1).min().unwrap().min(64);
    let padded: Vec<usize> = (least..64).chain(97..256).collect();
    // the sums s'
    let q = again(&r).0;
    for (i, s) in subsets(&d.mw, &(0..64).map(|i| gap(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() {
        for (k, bit) in s.iter().enumerate() { r.0[((64 >> lo) + k / words) * st + k % words] ^= (*bit as u64) << i; }
    }
    // pads, the folded row where pads lie, and phi, until they settle
    for _ in 0..8 {
        let q = again(&r).0;
        let mut moved = false;
        for (i, &(o, position, weight)) in d.pads.iter().enumerate() {
            if deleted != Deleted::G(i) { moved |= !gap(&q, o).is_zero(); r.1[position] += gap(&q, o) * weight.inv(); }
        }
        for (i, &(o, pad, weight)) in d.wpads.iter().enumerate() {
            let ((row, position), y) = (wpad(pad), gap(&q, o) * weight.inv());
            if deleted != Deleted::W(i) { moved |= !y.is_zero(); for k in 0..3 { r.0[at(row + k, position)] ^= y.0[k]; } }
        }
        let e = again(&r).1;
        let mut targets: Vec<F> = padded.iter().map(|i| e.f[*i] + d.f[*i]).collect();
        targets.push((e.inner + d.inner) * d.astar.inv());
        moved |= targets.iter().any(|t| !t.is_zero());
        for (s, position) in subsets(&span, &targets).iter().zip(padded.iter().chain([&P_STAR])) {
            for (k, bit) in s.iter().enumerate() { r.0[at(k / 64, *position)] ^= (*bit as u64) << (k % 64); }
        }
        if !moved { break; }
    }
    // the opened columns
    let (e, t) = (again(&r).1, d.xs.len());
    let mut m: Vec<Vec<u64>> = (0..t).map(|j| tensor(d.xs[j], 6)[..t].iter().copied().chain((0..sh.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()).collect();
    eliminate(&mut m, t);
    for i in 0..t { for q in 0..sh.rows { r.0[at(q, i)] ^= m[i][t + q]; } }
    // the rest of the folded row
    let (e, inverse) = (again(&r).1, d.l3.inv());
    for i in (0..r.1.len()).filter(|i| !padded.contains(i)) { r.1[i] += (e.f[i] + d.f[i]) * inverse; }
    let (q, e) = again(&r);
    let mut places: Vec<usize> = d.pads.iter().map(|x| x.1).collect();
    places.sort();
    places.dedup();
    let last = d.pads.last().unwrap().0;
    Explained { differ: (4 + sh.nkey()..d.open0.0).chain(d.open0.1..p.len()).filter(|i| p[*i] != q[*i]).collect(),
        same_row: e.f == d.f, same_columns: e.cols == d.cols, e0: last + 3, g_pads: d.pads.iter().map(|x| x.0).collect(),
        w_pads: d.wpads.iter().map(|x| x.0).collect(), pads_distinct: places.len() == d.pads.len() && t <= least }
}

/// The simulator of Theorem Z (standard-parts C.2) on a fixed table and any statement. The answer that it writes at the
/// new point is the one that its own run drew at the old one. Returns the verdicts with and without that point programmed.
pub fn simulate(c: &Circuit, second: &Second, table: &Witness, x: &[u64; 8], seed: u64) -> [bool; 2] {
    use reference::field::{inner, F as G};
    let mut w = copy(table);
    w.x = *x;
    let (mut p, d) = run(c, &w, &masks(&c.sh, seed), &[], seed).unwrap();
    let r = second.tables(x, &p, &Options::default());
    let (l, o, row): (_, _, Vec<G>) = (r.lambda[2], r.mask_offset, d.f.iter().map(|e| G(e.0)).collect());
    let e0 = inner(&row, &r.omega1) + l * r.theta + l * l * G::at(&p[o + 3..]);
    p[o..o + 3].copy_from_slice(&e0.0);
    let mut point = r.mask_call.0.clone();
    point[4..7].copy_from_slice(&e0.0);
    let programmed = Options { programmed: Some((point, r.mask_call.1)), ..Default::default() };
    [second.summed(x, &p, &programmed).accepts(), second.accepts(x, &p) || prover::verify::verify(c, x, &p).0]
}

/// A prover proves table a several times on the same masks, and starts its search for nonces at different places.
/// Returns the least number of proofs from whose opened columns an observer tells table a from table b, by testing
/// whether the columns differ from the table's encoding by polynomials of the zone's degree.
pub fn repeated_masks(c: &Circuit, a: &Witness, b: &Witness) -> usize {
    let r = masks(&c.sh, 1);
    let other = masks(&c.sh, 2);
    let mut seen: Vec<(u64, [u64; 2])> = vec![];
    for n in 1.. {
        let mut d = Dbg { rnd: Some(r.clone()), nonce0: n << 32, ..Default::default() };
        let p = prove_dbg(c, &c.vk, copy(a), &[1; 4], false, &mut d).unwrap();
        let guess = [a, b].map(|w| { let mut w = copy(w); w.x = a.x; run(c, &w, &other, &p, 2).unwrap().1 });
        for (j, x) in d.xs.iter().enumerate() {
            if seen.iter().all(|s| s.0 != *x) { seen.push((*x, [0, 1].map(|g| d.cols[j][0] ^ guess[g].cols[j][0]))); }
        }
        if seen.len() <= 256 { continue; }
        // the divided difference of order 256 vanishes on polynomials of degree below 256
        let points: Vec<u64> = seen[..257].iter().map(|s| omega(s.0)).collect();
        let fits = [0, 1].map(|g| 0 == points.iter().zip(&seen).fold(0, |s, (x, v)| {
            s ^ kmul(v.1[g], kinv(points.iter().filter(|y| *y != x).fold(1, |m, y| kmul(m, x ^ y))))
        }));
        assert!(fits == [true, false]);
        return n as usize;
    }
    unreachable!()
}

/// log2 of epsilon(1) of sealed-cell C.2: eight attempts, N leaves, and the padded fold's term if there is one.
pub fn epsilon(sh: &Shape, padded: bool) -> f64 { ((16 * ((sh.lv[0].t << sh.lv[0].d) + padded as usize)) as f64).log2() / 2. - 128. }
