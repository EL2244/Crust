//! A sample circuit with a table that satisfies it.
use prover::{block::*, field::*, hash::*, matrix::*, shape::Shape};

/// A chain of calls through all blocks, with products, sums of products and linear rows on free words; some rows are stored once for two copies.
pub fn sample(sh: &Shape) -> (Circuit, Table) {
    let (mut c, mut t, zb) = (Circuit::empty(5, sh), Table::new(sh), sh.zb());
    (c.kb, c.tb) = (1, zb + 2);
    let col = |u: usize, j: usize| (256 * u + j) as u32;
    let r = prg(&[9; 4], 0, 64 * sh.cap());
    for i in 1..8 {
        t.set(col(zb, 168 + i), [0, 11, 12, 13, 14, 5, 2, 0][i]);
    }
    let elem = |u: usize, j: usize| [(col(u, j), F::ONE), (col(u, j + 1), F::Y), (col(u, j + 2), F::Y2)];
    let mut cv = [1, 2, 3, 4];
    for u in zb + 2..sh.cap() {
        let (b, r) = (t.block_mut(u), &r[64 * u..]);
        b[J_T..200].copy_from_slice(&r[..34]);
        b[J_LF] = LF | 1 << CTL;
        b[J_K..J_K + 4].copy_from_slice(&cv);
        cv = compress(&cv, b[J_M..J_M + 8].try_into().unwrap(), b[J_T], LF);
        let (x, y, m) = (F::at(&b[193..]), F::at(&b[168..]), F::k(b[J_M]));
        b[196..199].copy_from_slice(&(x * y).0);
        b[J_CUR..J_CUR + 3].copy_from_slice(&((x + m) * y.mulk(7) + x * x).0);
        if u > zb + 2 {
            c.top[3].push(
                &(0..3)
                    .flat_map(|i| [(col(u, J_K + i), F::Y.frob(i)), (col(u - 1, J_OUT + i), F::Y.frob(i))])
                    .collect::<Vec<_>>(),
            );
        }
        if u % 2 == 0 {
            for (s, j) in [(0, 193), (1, 168), (2, 196), (S_DC, J_CUR), (S_DA + 5, 193), (S_DB + 5, 193)] {
                c.rep[s].push(&elem(u, j));
            }
            c.rep[S_DA].push(&[&elem(u, 193)[..], &[(col(u, J_M), F::ONE)]].concat());
            c.rep[S_DB].push(&elem(u, 168).map(|e| (e.0, e.1.mulk(7))));
            c.rep[3].push(&[(col(u, J_LF), F::ONE), (sh.one(), F::k(LF | 1 << CTL))]);
        }
    }
    (c, t)
}
