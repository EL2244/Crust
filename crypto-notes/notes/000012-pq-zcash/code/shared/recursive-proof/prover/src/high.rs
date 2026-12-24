//! The prover's rounds on the block index for a region without a product lane, whose copies lie on the high bits.
use crate::bits::{bit_sums, Group};
use crate::bits8::*;
use crate::field::*;
use crate::lane::{sum2, Plan, Words};
use crate::prove::{fold1, sum_msg};
use crate::block::RW;
use crate::matrix::Table;
use crate::region::{Node, Region};
use crate::shape::Ring;

/// As Plan::rounds. Until the low bits are bound, the region's share is that of one copy whose bits are the sums of
/// all copies' bits under eq(x, copy). These are the rounds of Plan::rounds on the interleaved table, after rounds on
/// the copy whose challenges are the coordinates of x themselves.
#[allow(clippy::too_many_arguments)]
pub fn rounds(
    pl: &Plan,
    g: Ring,
    c: [F; 3],
    x: &[F],
    lz: &[F],
    mm: &[F],
    mut val: Vec<F>,
    w: &Words,
    mut send: impl FnMut([F; 2]) -> F,
) -> (Vec<F>, Vec<F>, Vec<F>) {
    let (st, size, copies) = (w.stride, 1 << g.s, g.copies(w.used));
    assert!(x.len() == 8 + g.s + g.kc && w.used == copies << g.s);
    // the ordinary blocks: their weights, and the values of all blocks under the ordinary matrices
    let mut e = eq_table(&x[8..], F::ONE);
    val.resize(e.len(), F::ZERO);
    let mp: Vec<Plane> = (0..w.nw).map(|j| plane(|l| mm[256 * l + j]).map(prepare)).collect();
    for b in (0..w.used).step_by(8) {
        let mut s = acc0();
        (0..w.nw).for_each(|j| gather(&mut s, &mp[j], &w.col(b, j, 8)));
        for (u, v) in (b..).zip(gathered(&s).un()).filter(|p| g.owns(p.0)) {
            (e[u], val[u]) = (F::ZERO, v);
        }
    }
    (w.used..e.len()).filter(|&u| g.owns(u)).for_each(|u| e[u] = F::ZERO);
    let mut mixed = vec![0u64; st << (g.s + g.kc)];
    for (i, b) in w.w[..w.used * st].chunks(st).enumerate() {
        mixed[((i % size) << g.kc | i >> g.s) * st..][..st].copy_from_slice(b);
    }
    let (high, low) = (&x[8 + g.s..], &x[8..8 + g.s]);
    let (words, mut n) = (Words { w: &mixed, stride: st, nw: w.nw, used: size << g.kc }, 0);
    let none = (vec![F::ZERO; mm.len()], vec![]);
    let (rs, m, _) = pl.rounds(g.kc, c, &[&x[..8], high, low].concat(), lz, &none.0, none.1, &words, None, |h| {
        n += 1;
        if n <= g.kc {
            return high[n - 1];
        }
        let r = send(sum2(h, sum_msg(&e, &val)));
        (e, val) = (fold1(&e, r), fold1(&val, r));
        r
    });
    drop(mixed);
    // the bits of each copy, summed over its blocks, and the rounds on the copy
    let mut rs = rs[g.kc..].to_vec();
    let eb = eq_table(&rs, F::ONE);
    let sums: Vec<Vec<F>> = w.w[..w.used * st].chunks(size * st).map(|b| bit_sums(b, st, &eb)).collect();
    let (mut ec, mut each): (_, Vec<F>) = (eq_table(high, F::ONE), sums.iter().map(|s| dot(s, &m)).collect());
    each.resize(ec.len(), F::ZERO);
    for _ in 0..g.kc {
        let r = send(sum2(sum_msg(&ec, &each), sum_msg(&e, &val)));
        (e, val, ec, each) = (fold1(&e, r), fold1(&val, r), fold1(&ec, r), fold1(&each, r));
        rs.push(r);
    }
    let mut z = vec![W8::zero(); mm.len() / 8];
    for (s, k) in sums.iter().zip(eq_table(&rs[g.s..], F::ONE)) {
        z.iter_mut().enumerate().for_each(|(i, z)| z.fma(F8::load(&s[8 * i..]), F8::all(&k)));
    }
    let m = m.iter().zip(mm).map(|(a, b)| *a * ec[0] + *b * e[0]).collect();
    (rs, m, z.iter().flat_map(|z| z.red().un()).collect())
}

/// The factors (a, b) of the region's rows in all copies, written to their places. The caller checks the proof.
pub fn factors(q: &Region, g: Ring, t: &Table, copies: usize, ab: &mut [Group]) {
    type Lanes = [u64; 32];
    let st = t.stride;
    let mut w: Vec<Lanes> = vec![[0; 32]; st << g.s];
    for (u, o) in w.chunks_mut(st).enumerate() {
        (0..copies).for_each(|n| o.iter_mut().zip(t.block(g.block(u, n))).for_each(|(o, x)| o[n] = *x));
    }
    let at = |word: u32| &w[(q.pos[word as usize] >> 8) as usize * st + (q.pos[word as usize] & 255) as usize];
    let value = |n: u32| -> Lanes {
        match q.nodes[n as usize] {
            Node::Id(j) => *at(j),
            Node::Sum(a, b) => q.lf[a as usize..b as usize].iter().fold([0; 32], |s, &(j, t)| {
                let ((m, r), x) = (q.tau[t as usize], at(j));
                std::array::from_fn(|l| s[l] ^ (x[l] & m).rotate_left(r as u32))
            }),
            Node::Xor(..) => unimplemented!("sums of nodes"),
        }
    };
    let mut row = vec![None; RW << g.s];
    q.rows.iter().zip(&q.rpos).for_each(|(r, p)| row[g.base * RW + *p as usize] = Some(r));
    for (i, rows) in row.chunks(8 * RW).enumerate() {
        for (j, k) in (0..RW).flat_map(|j| [(j, 0), (j, 1)]) {
            let v: [Option<Lanes>; 8] = std::array::from_fn(|u| rows[u * RW + j].map(|r| value(r[k])));
            for n in 0..copies {
                let o = &mut ab[(n << g.s) / 8 + i][k][j];
                o.iter_mut().zip(&v).for_each(|(o, v)| *o = v.as_ref().map_or(*o, |v| v[n]));
            }
        }
    }
}
