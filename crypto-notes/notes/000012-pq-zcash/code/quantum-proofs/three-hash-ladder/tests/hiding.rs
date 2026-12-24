//! Witness indistinguishability on the Keccak block. Two witnesses have the same d. Given the proof for the first,
//! we solve for masks under which the second gives the same messages, folded vector and opened entries.
use ladder::{format::*, value::*};
use prover::prove::{prove_dbg, Dbg};
use prover::verify::P_STAR;
use prover::{field::*, hash::prg, pcs::tensor};

/// For each target, the subset of v that sums to it over F2.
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
        if let Some(t) = reduce(&pivot, &mut x, &mut c) {
            pivot[t] = Some((x, c));
        }
    }
    targets.iter().map(|t| {
        let (mut x, mut c) = (*t, vec![false; v.len()]);
        assert!(reduce(&pivot, &mut x, &mut c).is_none());
        c
    }).collect()
}
/// Gaussian elimination over GF(2^64) on the first n columns.
fn eliminate(m: &mut [Vec<u64>], n: usize) {
    for i in 0..n {
        let k = (i..n).find(|&k| m[k][i] != 0).unwrap();
        m.swap(i, k);
        let inv = kinv(m[i][i]);
        m[i].iter_mut().for_each(|x| *x = kmul(*x, inv));
        let row = m[i].clone();
        for k in (0..n).filter(|&k| k != i) {
            let u = m[k][i];
            m[k].iter_mut().zip(&row).for_each(|(x, y)| *x ^= kmul(u, *y));
        }
    }
}

#[test]
fn another_witness_explains_the_view() {
    let f = format(&keccak_shape(shape("PK")));
    let s = f.shape();
    let (stride, lo, words) = (s.stride(), s.lo(), s.words());
    let mut r = base::Rng::new(1);
    let policies = [[r.dg(), r.dg()], [r.dg(), r.dg()]];
    let first = cells(&mut r, &policies, 9).remove(1);
    // a cell after the first commits to a second word that nothing reads
    let mut second = first.clone();
    (second.e[1], second.e_mask[1]) = (77, values::sample::mask(&mut r));
    assert_eq!(check(&second), Ok(digest(&first)));

    type Masks = (Vec<u64>, Vec<F>);
    let run = |w, masks: &Masks, replay: &[u64]| {
        let t = f.witness(|c| {
            circuit(c, w);
        });
        let mut d = Dbg { rnd: Some(masks.clone()), replay: replay.to_vec(), ..Default::default() };
        (prove_dbg(&f.circuit, &f.circuit.vk, t, &[1; 4], false, &mut d).unwrap(), d)
    };
    let g = prg(&[1; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    let mut m: Masks = (prg(&[1; 4], 0, s.zb() * stride), g);
    let (p, d) = run(&first, &m, &[]);
    assert!(f.verify(&digest(&first), &p));
    let gap = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]);
    let at = |row: usize, pos: usize| (pos >> lo) * stride + (row << lo) + (pos & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();

    // the 64 values of the ring switch
    let q = run(&second, &m, &p).0;
    assert_ne!(q[d.s_off..d.s_off + 192], p[d.s_off..d.s_off + 192]);
    for (i, c) in subsets(&d.mw, &(0..64).map(|i| gap(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() {
        for (k, &b) in c.iter().enumerate() {
            m.0[((64 >> lo) + k / words) * stride + k % words] ^= (b as u64) << i;
        }
    }
    // the inner product, at the position p*
    let e = run(&second, &m, &p).1;
    for (k, &b) in subsets(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() {
        m.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64);
    }
    // the padded messages
    for _ in 0..2 {
        let q = run(&second, &m, &p).0;
        d.pads.iter().for_each(|&(o, pos, c)| m.1[pos] += gap(&q, o) * c.inv());
    }
    // the folded vector where the pads lie
    let e = run(&second, &m, &p).1;
    for (i, c) in subsets(&span, &(97..256).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() {
        for (k, &b) in c.iter().enumerate() {
            m.0[at(k / 64, 97 + i)] ^= (b as u64) << (k % 64);
        }
    }
    // the opened row entries
    let (e, t) = (run(&second, &m, &p).1, d.xs.len());
    let mut a: Vec<Vec<u64>> = (0..t).map(|j| {
        tensor(d.xs[j], 6)[..t].iter().copied().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()
    }).collect();
    eliminate(&mut a, t);
    for i in 0..t {
        (0..s.rows).for_each(|q| m.0[at(q, i)] ^= a[i][t + q]);
    }
    // the rest of the folded vector
    let e = run(&second, &m, &p).1;
    (0..m.1.len()).for_each(|i| m.1[i] += (e.f[i] + d.f[i]) * d.l3.inv());

    let (q, e) = run(&second, &m, &p);
    let start = d.pads[0].0;
    assert!(e.f == d.f && e.cols == d.cols);
    assert_eq!(q[start..d.open0.0], p[start..d.open0.0]);
    assert_eq!(q[d.open0.1..], p[d.open0.1..]);
}
