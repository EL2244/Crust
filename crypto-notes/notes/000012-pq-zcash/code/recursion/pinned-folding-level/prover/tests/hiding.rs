//! The baseline's Theorem 3 with D2 and D3, and Theorem C, checked constructively. Given a proof and a second witness, we solve for the coins with which
//! that witness gives the same messages, f_1 and opened columns under the same challenges. Only the first root, its key and its paths differ.
use pinned::{circuit::*, prove::*, shape::Shape, verify::verify};
use prover::circuit::{Cx, Fv, Kv};
use prover::field::*;
use prover::hash::*;
use prover::pcs::tensor;
use prover::verify::P_STAR;

/// for each target, coefficients over F2 that give it from v
fn solve(v: &[F], targets: &[F]) -> Vec<Vec<bool>> {
    let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut pivots: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let reduce = |pivots: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop {
        let t = top(x)?;
        let Some((y, d)) = &pivots[t] else { return Some(t) };
        *x += *y;
        c.iter_mut().zip(d).for_each(|(a, b)| *a ^= b);
    };
    for (k, e) in v.iter().enumerate() {
        let (mut x, mut c) = (*e, vec![false; v.len()]);
        c[k] = true;
        if let Some(t) = reduce(&pivots, &mut x, &mut c) {
            pivots[t] = Some((x, c));
        }
    }
    let one = |t: &F| {
        let (mut x, mut c) = (*t, vec![false; v.len()]);
        assert!(reduce(&pivots, &mut x, &mut c).is_none());
        c
    };
    targets.iter().map(one).collect()
}
/// a circuit with a secret start and a constant statement
fn gadget(c: &mut Cx, secret: u64) {
    let mut a = c.digest(&[secret, 1, 2, 3]);
    for i in 0..30 {
        a = c.hw(tweak(T_APP, 0, 0, i), &a);
        let u = Fv::pack(&a);
        c.mul(&u, &u);
        c.alu(&a[0], &a[1], &Kv::default());
        c.dot([(&u, &u), (&u, a[3].f())], &u);
    }
    let k = c.ck(5);
    c.public(1, &k);
}

#[test]
fn any_witness_explains_the_view() {
    let shapes = [
        "F:8,53,1,1,8,0,48,6,8,8,2,4,6,6,3/5,70,2",
        "F:8,53,1,1,8,0,512,6,8,8,2/9,560,3",
        "L:8,80,1,1,8,0,48,6,8,8,2,3,6,6,3/5,70,2",
        "L:8,79,1,1,8,0,24,7,7,8,2,3,6,6,3/5,50,2",
        "L:9,73,2,1,8,0,28,8,7,8,2,3,6,6,3/5,50,2",
        "L:9,73,1,1,8,0,100,9,6,8,2/9,130,2",
        "L:8,73,1,1,8,1,200,7,7,8,2/9,230,3",
    ];
    for s in shapes {
        let sh = Shape::parse(s);
        let (st, layered, rows) = (sh.stride(), sh.opt.layered, sh.rows());
        let ci = setup(&sh, 0, |c| gadget(c, 0)).0;
        type Coins = (Vec<u64>, Vec<F>, Vec<u64>);
        let run = |secret: u64, coins: &Coins, replay: &[u64]| {
            let mut h = Hooks { coins: Some(coins.clone()), replay: replay.to_vec(), ..Default::default() };
            (attempt(&ci, &ci.vk, witness(&ci, |c| gadget(c, secret)).0, &[secret; 4], false, &mut h).unwrap(), h)
        };
        let g = prg(&[1; 4], 1, 3 * sh.dim(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
        let mut r: Coins = (prg(&[1; 4], 0, sh.zb() * st), g, prg(&[1; 4], 2, if sh.has_u0() { sh.len_g() } else { 0 }));
        let (p, d) = run(11, &r, &[]);
        assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
        let gap = |q: &[u64], o: usize| F(std::array::from_fn(|i| p[o + i] ^ q[o + i]));
        let at = |row: usize, position: usize| sh.place(row, position).0 * st + sh.place(row, position).1;
        // adds the given amounts to the folded witness at the given columns, through the words of these rows
        let shift = |r: &mut Coins, rows: &[usize], columns: &[usize], by: &[F]| {
            let span: Vec<F> = rows.iter().flat_map(|q| (0..64).map(|i| d.rows[*q].mulk(1 << i)).collect::<Vec<_>>()).collect();
            for (c, column) in solve(&span, by).iter().zip(columns) {
                c.iter().enumerate().for_each(|(k, b)| r.0[at(rows[k / 64], *column)] ^= (*b as u64) << (k % 64));
            }
        };
        // 1. the mask
        let q = run(22, &r, &p).0;
        assert_ne!(q[d.slices..d.slices + 192], p[d.slices..d.slices + 192]);
        for (i, c) in solve(&d.mask, &(0..64).map(|i| gap(&q, d.slices + 3 * i)).collect::<Vec<_>>()).iter().enumerate() {
            c.iter().enumerate().for_each(|(k, b)| r.0[(sh.mask().1 + k / sh.words) * st + k % sh.words] ^= (*b as u64) << i);
        }
        // 2 and 3. the cells
        for _ in 0..2 * layered as usize {
            let q = run(22, &r, &p).0;
            for &(o, pad, k) in d.pads.iter().filter(|x| x.0 < d.slices) {
                let e = gap(&q, o) * k.inv();
                (0..3).for_each(|i| r.0[(sh.first_cell() + 3 * (pad / 64) + i) * st + pad % 64] ^= e.0[i]);
            }
        }
        // 4. the star words, or p*
        let star_rows: Vec<usize> =
            if layered { rows.iter().copied().filter(|q| (64..72).contains(&sh.place(*q, 0).1)).collect() } else { rows[..4].to_vec() };
        let e = run(22, &r, &p).1;
        shift(&mut r, &star_rows, &[if layered { sh.star_column() } else { P_STAR }], &[(e.inner + d.inner) * d.star.inv()]);
        // 5. the pads in G
        for _ in 0..2 {
            let q = run(22, &r, &p).0;
            for &(o, pad, k) in d.pads.iter().filter(|x| !layered || x.0 > d.slices) {
                r.1[pad] += gap(&q, o) * k.inv();
            }
        }
        // 6. f_1 on P, the opened rows, and f_1 off P
        let pad_columns: Vec<usize> =
            if layered { (sh.first_pad_column()..sh.star_column()).collect() } else { (P_STAR + 1..256).collect() };
        let e = run(22, &r, &p).1;
        shift(&mut r, &star_rows, &pad_columns, &pad_columns.iter().map(|i| e.f1[*i] + d.f1[*i]).collect::<Vec<_>>());
        let (e, t) = (run(22, &r, &p).1, d.points.len());
        let line = |j: usize| {
            tensor(d.points[j], 6)[..t].iter().copied().chain((0..rows.len()).map(|q| e.columns[j][q] ^ d.columns[j][q])).collect()
        };
        let mut m: Vec<Vec<u64>> = (0..t).map(line).collect();
        for i in 0..t {
            let k = (i..t).find(|&k| m[k][i] != 0).unwrap();
            m.swap(i, k);
            let v = kinv(m[i][i]);
            m[i].iter_mut().for_each(|x| *x = kmul(*x, v));
            for k in (0..t).filter(|k| *k != i) {
                let (u, pivot) = (m[k][i], m[i].clone());
                m[k].iter_mut().zip(pivot).for_each(|(x, y)| *x ^= kmul(u, y));
            }
        }
        (0..t).for_each(|i| rows.iter().enumerate().for_each(|(q, row)| r.0[at(*row, i)] ^= m[i][t + q]));
        let e = run(22, &r, &p).1;
        r.1.iter_mut().enumerate().for_each(|(i, g)| *g += (e.f1[i] + d.f1[i]) * d.l3.inv());
        // 7. U_0
        let (q, after_key) = (run(22, &r, &p).0, 4 + sh.key_words());
        r.2.iter_mut().enumerate().for_each(|(i, u)| *u ^= p[after_key + i] ^ q[after_key + i]);
        let (q, e) = run(22, &r, &p);
        assert!(e.f1 == d.f1 && e.columns == d.columns, "{s}");
        assert!(q[after_key..d.opening.0] == p[after_key..d.opening.0] && q[d.opening.1..] == p[d.opening.1..], "{s}");
    }
}
