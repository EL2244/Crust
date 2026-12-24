//! The constraints evaluated directly on a table, for tests.
use crate::format::*;
use crate::table::Table;
use prover::field::kmul;
use prover::hash::keccak_p;

/// Whether the table meets all the constraints of Appendix A.
pub fn satisfied(f: &Format, t: &Table) -> bool {
    let (sw, zero) = (t.statement.words(), vec![0; t.width]);
    let line = |i: usize| t.words.get(i * t.width..(i + 1) * t.width).unwrap_or(&zero);
    let mut starts = (0..PORTS).fold(0, |s, j| s ^ kmul(sw[11 + 6 * j], 1 << j));
    for i in 0..(t.lines() + 1).min(4 << f.lr) {
        let x = line(i);
        let (mut a, mut b, mut c) = ([0u64; 128], [[0u64; 9]; 128], [[0u64; 9]; 128]);
        for lam in 0..16 {
            let mut s = [0; 25];
            if lam < 15 {
                (0..21).for_each(|n| s[n] = x[lane_source(lam, n)]);
            }
            keccak_p(&mut s, 12);
            (0..5).for_each(|q| b[16 * q + lam][..4].copy_from_slice(&s[..4]));
        }
        for e in &f.terms {
            let w = match e.src {
                Source::One => 1,
                Source::Statement(k) => sw[k],
                Source::Word(k) => line(i + e.row % 2)[k],
            };
            let y = kmul(if e.bit { w >> e.j & 1 } else { w & e.mask() }, e.co);
            match (e.table, e.row) {
                (_, 2) => starts ^= y,
                (0, _) => a[e.place()] ^= y,
                (1, _) => b[e.place()][e.comp] ^= y,
                _ => c[e.place()][e.comp] ^= y,
            }
        }
        if (0..128).any(|p| (0..9).any(|j| a[p] * b[p][j] != c[p][j])) {
            return false;
        }
        let mut v: Vec<u32> = x[G..].iter().flat_map(|w| [*w as u32, (*w >> 32) as u32]).collect();
        for g in &f.gates {
            match *g {
                Gate::Rot { x, y, r } => v.push((v[x] ^ v[y]).rotate_right(r)),
                Gate::Add { i, x, y } => {
                    let (s, x, y) = (v[sum_half(i)], x.map_or(0, |x| v[x]), y.map_or(0, |y| v[y]));
                    let k = s ^ x ^ y;
                    if (s ^ y) << 1 & (s ^ x) << 1 != k ^ k << 1 {
                        return false;
                    }
                }
            }
        }
        for n in 0..8 {
            let (p, q, d) =
                (x[if n < 4 { ZL + n } else { G + n - 4 }], x[if n < 4 { G + n } else { ZH + n - 4 }], x[BORROWS + n]);
            let k = d << 1 | if n % 4 > 0 { x[BORROWS + n - 1] >> 63 } else { 0 };
            if (p ^ k) & (q ^ k) != q ^ d {
                return false;
            }
        }
    }
    starts == 0
}
