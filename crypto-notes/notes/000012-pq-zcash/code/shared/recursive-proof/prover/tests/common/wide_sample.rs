//! A sample wide circuit with a table that satisfies it.
use prover::{field::*, hash::*, matrix::*, shape::Shape};

pub fn col(u: usize, j: usize) -> u32 {
    (256 * u + j) as u32
}
/// 2^kb chains of calls in the blocks below n, with selected digests, products, sums of products and linear rows.
pub fn sample(sh: &Shape, kb: usize, n: usize) -> (Circuit, Table) {
    let (mut c, mut t, k) = (Circuit::empty(16, sh), Table::new(sh), 1 << kb);
    (c.kb, c.tb) = (kb, if kb > 0 { k } else { 0 });
    let r = prg(&[9; 4], 0, 64 * n);
    for i in 1..8 {
        t.set(col(0, 168 + i), [0, 11, 12, 13, 14, 16, 2, 0][i]);
    }
    let elem = |u: usize, j: usize| [(col(u, j), F::ONE), (col(u, j + 1), F::Y), (col(u, j + 2), F::Y2)];
    let mut cv = vec![[1, 2, 3, 4]; k];
    let lf = LF | 1 << 56 | 12 << 57;
    for u in k..n / k * k {
        let b = t.block_mut(u);
        b[..46].copy_from_slice(&r[64 * u..][..46]);
        b[1] = lf;
        b[2..6].copy_from_slice(&cv[u % k]);
        b[14..18].copy_from_slice(&cv[u % k]);
        let o = compress64(b[10..14].try_into().unwrap(), b[2..10].try_into().unwrap(), b[0], LF);
        cv[u % k] = std::array::from_fn(|i| o[0][i] ^ o[1][i]);
        let (x, y, m) = (F::at(&b[28..]), F::at(&b[31..]), F::k(b[7]));
        b[34..37].copy_from_slice(&(x * y).0);
        b[37..40].copy_from_slice(&((x + m + F::k(11)) * y.mulk(7) + x * x).0);
        if u % k == 0 {
            let m = if kb > 0 { &mut c.rep } else { &mut c.top };
            for (s, j) in [(0, 194), (1, 197), (2, 200), (S_DC, 203), (S_DA + 5, 194), (S_DB + 5, 194)] {
                m[s].push(&elem(u, j));
            }
            m[S_DA].push(&[&elem(u, 194)[..], &[(col(u, 173), F::ONE), (col(0, 169), F::ONE)]].concat());
            m[S_DB].push(&elem(u, 197).map(|e| (e.0, e.1.mulk(7))));
            (1..8).filter(|i| *i != 5).for_each(|i| [S_DA + i, S_DB + i].iter().for_each(|s| m[*s].push(&[])));
            m[3].push(&[(col(u, 167), F::ONE), (sh.one(), F::k(lf))]);
            if u > k {
                let link =
                    |i: usize| [180 + i, 184 + i, 190 + i].map(|j| (col(if j < 184 { u } else { u - k }, j), F::Y.frob(i)));
                m[3].push(&[link(0), link(1), link(2)].concat());
            }
        }
        if u % 97 == 0 {
            (0..3).for_each(|s| c.top[s].push(&elem(u, 194 + 3 * s)));
        }
    }
    (c, t)
}
