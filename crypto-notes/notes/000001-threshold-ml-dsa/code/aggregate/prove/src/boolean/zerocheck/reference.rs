//! The reference prover of the zerocheck of the Boolean half (specs/aggregate-inner-proof.md, section 8).
//! It reads every round state from the witness.
//! The tests compare its proofs with those of the fast prover, on true round states and on a false one.
use super::*;
use crate::boolean::circuit::Term;
use crate::boolean::circuit::WordExpr;
use crate::boolean::tests::{filled, two_units, words};

/// A row of the zerocheck: one plane `y` of a chi round of a unit, or a generic row.
#[derive(Clone, Copy)]
enum Row {
    Chi { unit: usize, round: usize, y: usize },
    Gen(usize),
}
/// The byte weight of lane column `x` in the linear part of a chi row.
/// It is `GAMMA[x] + GAMMA[(x + 3) % 5]`, plus the square of `DELTA[1]` at `x = 1`.
const LIN_B: [u8; 5] = {
    let mut t = [0u8; 5];
    let mut x = 0;
    while x < 5 {
        t[x] = GAMMA[x] ^ GAMMA[(x + 3) % 5];
        x += 1;
    }
    t[1] ^= f8_mul(DELTA[1], DELTA[1]);
    t
};
/// The lane columns of a plane whose words, weighted by `DELTA`, give the four factors of a chi row.
const PAIRS: [[usize; 2]; 4] = [[2, 4], [0, 3], [1, 2], [0, 1]];
/// The value of an expression on one slot. The constant counts only if `on` is set.
fn eval_on(e: &WordExpr, z: impl Fn(usize) -> u64, on: bool) -> u64 {
    e.terms.iter().fold(if on { e.konst } else { 0 }, |a, t| {
        a ^ match *t {
            Term::Rot { word, mask, rot } => (z(word as usize) & mask).rotate_left(rot as u32),
            Term::Spread { word, bit, mask } => ((z(word as usize) >> bit) & 1).wrapping_neg() & mask,
        }
    })
}
/// Every row with its place `(y, t)`.
/// A chi row has plane `y` at `t = t0 + round`, and generic row `g` has `y = Y_GEN + g % 16` at `t = g / 16`.
fn rows(c: &Circuit) -> Vec<(usize, usize, Row)> {
    let mut v = vec![];
    for (unit, u) in c.units.iter().enumerate() {
        for round in 0..u.rc.len() {
            for y in 0..5 {
                v.push((y, u.t0 + round, Row::Chi { unit, round, y }));
            }
        }
    }
    for g in 0..c.gen_rows.len() {
        v.push((Y_GEN + g % 16, g / 16, Row::Gen(g)));
    }
    v
}

/// Evaluates an expression at each bit position on a table of weights, entry `64 word + bit`.
/// The weight `kc` counts for each set bit of the constant.
pub fn expr_on_table(e: &WordExpr, tab: &[E], kc: E) -> [E; 64] {
    let mut o = [E::ZERO; 64];
    for s in 0..64 {
        if (e.konst >> s) & 1 == 1 {
            o[s] = kc;
        }
    }
    for t in &e.terms {
        match *t {
            Term::Rot { word, mask, rot } => {
                let mut m = mask;
                while m != 0 {
                    let s = m.trailing_zeros() as usize;
                    o[(s + rot as usize) & 63] += tab[word as usize * 64 + s];
                    m &= m - 1;
                }
            }
            Term::Spread { word, bit, mask } => {
                let v = tab[word as usize * 64 + bit as usize];
                let mut m = mask;
                while m != 0 {
                    o[m.trailing_zeros() as usize] += v;
                    m &= m - 1;
                }
            }
        }
    }
    o
}

/// The linear layer of Keccak (theta, rho, pi) on the state that enters the given round, on a table.
fn b_on_table(c: &Circuit, unit: usize, round: usize, tab: &[E], kc: E) -> Vec<[E; 64]> {
    let u = &c.units[unit];
    let a: Vec<[E; 64]> = (0..25)
        .map(|l| {
            if round == 0 {
                expr_on_table(&u.input[l], tab, kc)
            } else {
                let j = c.word(l, u.t0 + round - 1) * 64;
                tab[j..j + 64].try_into().unwrap()
            }
        })
        .collect();
    let col: Vec<[E; 64]> = (0..5)
        .map(|x| {
            crate::boolean::arr::from_fn(|s| {
                a[x][s] + a[x + 5][s] + a[x + 10][s] + a[x + 15][s] + a[x + 20][s]
            })
        })
        .collect();
    (0..25)
        .map(|i| {
            let src = keccak::PI_SRC[i];
            let x = src % 5;
            let r = keccak::RHO[src] as usize;
            crate::boolean::arr::from_fn(|s| {
                let z = (s + 64 - r) & 63;
                a[src][z] + col[(x + 4) % 5][z] + col[(x + 1) % 5][(z + 63) & 63]
            })
        })
        .collect()
}

/// The linear part of all rows at each bit position, on a table, with `kc` as in `expr_on_table`.
/// Rows are weighted by `kappa` at their plane and by `eq` at `r_t` at their step.
pub fn lin_on_s(c: &Circuit, tab: &[E], r_t: &[E], kc: E) -> [E; 64] {
    let (kap, eq) = (kappa(), eq_table(r_t));
    let slots: Vec<(usize, usize)> =
        c.units.iter().enumerate().flat_map(|(i, u)| (0..u.rc.len()).map(move |r| (i, r))).collect();
    let cb: Vec<E> = (0..25).map(|l| kap[l / 5] * f8_to_k(LIN_B[l % 5])).collect();
    let cs: Vec<E> = (0..25).map(|l| kap[l / 5] * f8_to_k(GAMMA[l % 5])).collect();
    let add = |a: [E; 64], b: [E; 64]| -> [E; 64] { crate::boolean::arr::from_fn(|s| a[s] + b[s]) };
    let chi = slots
        .iter()
        .map(|&(unit, round)| {
            let b = b_on_table(c, unit, round, tab, kc);
            let u = &c.units[unit];
            let t = u.t0 + round;
            crate::boolean::arr::from_fn(|s| {
                // The chi weights lie in `K`, so each term is a product by one word.
                let mut a = EAcc::default();
                for l in 0..25 {
                    a.add_prod_k(b[l][s], K(cb[l].0[0]));
                    a.add_prod_k(tab[c.word(l, t) * 64 + s], K(cs[l].0[0]));
                }
                let mut v = a.reduce();
                if (u.rc[round] >> s) & 1 == 1 {
                    v += cs[0] * kc;
                }
                v * eq[t]
            })
        })
        .fold([E::ZERO; 64], add);
    let r#gen = c
        .gen_rows
        .iter()
        .enumerate()
        .map(|(g, r)| {
            let w = kap[Y_GEN + g % 16] * eq[g / 16];
            let wa = w * f8_to_k(ALPHA);
            let (c1, c2) = (expr_on_table(&r.c1, tab, kc), expr_on_table(&r.c2, tab, kc));
            crate::boolean::arr::from_fn(|s| w * c1[s] + wa * c2[s])
        })
        .fold([E::ZERO; 64], add);
    add(chi, r#gen)
}

/// The four factors of a row for slot `i`, each a sum of two pairs of a word and its byte weight.
fn row_words(c: &Circuit, w: &Witness, row: Row, i: usize) -> [[(u64, u8); 2]; 4] {
    let z = |j: usize| w.get(j, i);
    let on = i < w.active;
    match row {
        Row::Chi { unit, round, y } => {
            let u = &c.units[unit];
            let a: [u64; 25] = crate::boolean::arr::from_fn(|l| {
                if round == 0 { eval_on(&u.input[l], z, on) } else { z(c.word(l, u.t0 + round - 1)) }
            });
            let b = keccak::linear(&a);
            PAIRS.map(|p| p.map(|x| (b[5 * y + x], DELTA[x])))
        }
        Row::Gen(g) => {
            let g = &c.gen_rows[g];
            [
                [(eval_on(&g.a1, z, on), 1), (0, 0)],
                [(eval_on(&g.b1, z, on), 1), (0, 0)],
                [(eval_on(&g.a2, z, on), ALPHA), (0, 0)],
                [(eval_on(&g.b2, z, on), 1), (0, 0)],
            ]
        }
    }
}

/// The reference prover of the zerocheck. It reads every round state from the witness.
/// So a false state in the witness gives a proof that differs from the fast prover's.
pub fn prove_slow(
    c: &Circuit,
    w: &Witness,
    skip_pow: u32,
    links: &[Carried],
    tables: Vec<Vec<E>>,
    tr: &mut Prover,
) -> Proved {
    let (n, tl) = (w.n, c.tl);
    let (r_out, r_t) = sample_r(tr, n, tl);
    let (kap, eqt, eqo, rs, ext) = (kappa(), eq_table(&r_t), eq_table(&r_out), rows(c), ext_table());
    let lin: Vec<[E; 64]> = (0..1usize << n)
        .into_par_iter()
        .map(|i| {
            let tab: Vec<E> = (0..64 << c.log_words())
                .map(|x| if (w.get(x >> 6, i) >> (x & 63)) & 1 == 1 { E::ONE } else { E::ZERO })
                .collect();
            lin_on_s(c, &tab, &r_t, if i < w.active { E::ONE } else { E::ZERO })
        })
        .collect();
    let l = crate::boolean::arr::from_fn(|s| lin.iter().zip(&eqo).map(|(v, e)| v[s] * *e).sum());
    let lam = rs
        .par_iter()
        .map(|&(y, t, row)| {
            let mut acc = vec![E::ZERO; 63];
            for i in 0..1 << n {
                let f = row_words(c, w, row, i);
                for l in 0..63 {
                    let p = f.map(|ps| {
                        ps.iter().fold(0u8, |a, (x, d)| {
                            a ^ f8_mul(
                                *d,
                                (0..64).fold(0u8, |b, s| if (x >> s) & 1 == 1 { b ^ ext[l][s] } else { b }),
                            )
                        })
                    });
                    acc[l] += eqo[i] * f8_to_k(f8_mul(p[0], p[1]) ^ f8_mul(p[2], p[3]));
                }
            }
            acc.iter().map(|a| *a * kap[y] * eqt[t]).collect::<Vec<E>>()
        })
        .reduce(|| vec![E::ZERO; 63], |a, b| a.iter().zip(&b).map(|(x, y)| *x + *y).collect());
    let (rho, mut claim, lag) = skip_send(tr, skip_pow, &l, &lam);
    let mut cy = Carry::new(
        tr,
        links,
        tables,
        lin.iter().map(|v| v.iter().zip(&lag).map(|(a, b)| *a * *b).sum()).collect(),
        &r_out,
    );
    // A word maps to the sum of the Lagrange weights at `rho` over its set bits.
    let fold = |x: u64| -> E { (0..64).filter(|s| (x >> s) & 1 == 1).map(|s| lag[s]).sum() };
    let mut tabs: Vec<Vec<[E; 4]>> = rs
        .par_iter()
        .map(|&(_, _, row)| {
            (0..1 << n)
                .map(|i| {
                    row_words(c, w, row, i).map(|ps| ps.iter().map(|(x, d)| fold(*x) * f8_to_k(*d)).sum())
                })
                .collect()
        })
        .collect();
    let mut rho_out = vec![E::ZERO; n];
    for k in (0..n).rev() {
        let h = 1usize << k;
        let eq = eq_table(&r_out[..k]);
        let (mut q0, mut q1, mut b) = (E::ZERO, E::ZERO, E::ZERO);
        for (v, &(y, t, _)) in tabs.iter().zip(&rs) {
            let wt = kap[y] * eqt[t];
            for i in 0..h {
                let (a, e) = (v[i], v[i + h]);
                let s = wt * eq[i];
                q0 += s * (a[0] * a[1] + a[2] * a[3]);
                q1 += s * (e[0] * e[1] + e[2] * e[3]);
                b += s * ((a[0] + e[0]) * (a[1] + e[1]) + (a[2] + e[2]) * (a[3] + e[3]));
            }
        }
        let x = gruen_send(tr, &mut cy, &mut claim, r_out[k], q0, Some(q1), b);
        rho_out[k] = x;
        for v in tabs.iter_mut() {
            for i in 0..h {
                for m in 0..4 {
                    v[i][m] = v[i][m] + x * (v[i][m] + v[i + h][m]);
                }
            }
        }
    }
    let (claim_b, carried) = cy.finish(tr);
    claim += claim_b;
    let mut p: [Vec<E>; 4] = core::array::from_fn(|_| vec![E::ZERO; 32 << tl]);
    for (v, &(y, t, _)) in tabs.iter().zip(&rs) {
        for m in 0..4 {
            p[m][(y << tl) + t] = v[0][m];
        }
    }
    let (rho_t, rho_y, pv) = row_rounds(tr, claim, &r_t, p);
    let plain = crate::boolean::partial::partial_eval_ranges(w, &c.used, &rho_out);
    let mut zhat2 = crate::boolean::simd::Buf::pooled(plain.len());
    zhat2.copy_from_slice(&plain);
    (ZerocheckOut { r_out, r_t, rho, lag, rho_out, rho_t, rho_y, p: pv, claim_b, carried }, zhat2)
}

/// Two units and 21 generic rows that read their states, with a witness that meets them.
fn sample(n: usize, active: usize) -> (Circuit, Witness) {
    let mut c = two_units();
    let free = |k: usize| (25 << 3) + k;
    for (g, r) in words(5, 21 * 20).chunks(20).enumerate() {
        let e = |r: &[u64]| WordExpr {
            konst: r[0],
            terms: vec![
                Term::Rot { word: c.word(g % 25, 1) as u32, mask: r[1], rot: (r[2] % 64) as u8 },
                Term::Spread { word: c.word((g + 3) % 25, 4) as u32, bit: (r[3] % 64) as u8, mask: r[4] },
            ],
        };
        let (c1, c2) = (WordExpr::word(free(2 * g)), WordExpr::word(free(2 * g + 1)));
        let row = GenRow { a1: e(r), b1: e(&r[5..]), c1, a2: e(&r[10..]), b2: e(&r[15..]), c2 };
        c.gen_rows.push(row);
    }
    c.used.push((free(0), free(42)));
    let mut w = filled(&c, n, active);
    for (g, row) in c.gen_rows.iter().enumerate() {
        for i in 0..active {
            let at = |e: &WordExpr| eval_on(e, |j| w.get(j, i), true);
            let (a, b) = (at(&row.a1) & at(&row.b1), at(&row.a2) & at(&row.b2));
            w.data[(free(2 * g) << n) + i] = a;
            w.data[(free(2 * g + 1) << n) + i] = b;
        }
    }
    (c, w)
}
/// The proofs of the fast and the reference prover from equal transcripts.
/// It also checks that their outputs agree exactly when their proofs agree.
fn proofs(c: &Circuit, w: &Witness) -> [Vec<u64>; 2] {
    let (mut fast, mut slow) = (Prover::salted(1, &[0; 7]), Prover::salted(1, &[0; 7]));
    let a = prove_tail(c, w, &Tail::of(w, &c.used), 0, &[], vec![], &mut fast);
    let b = prove_slow(c, w, 0, &[], vec![], &mut slow);
    assert_eq!(fast.proof == slow.proof, a.0 == b.0 && a.1[..] == b.1[..]);
    [fast.proof, slow.proof]
}
#[test]
fn the_fast_prover_gives_the_proof_of_the_reference() {
    for (n, active) in [(6, 64), (6, 43), (8, 171), (8, 1), (10, 1024), (10, 683)] {
        let (c, w) = sample(n, active);
        let [fast, slow] = proofs(&c, &w);
        assert_eq!(fast, slow);
    }
}
/// The fast prover computes round states again, and the reference reads them, so a false state parts the two.
#[test]
fn a_false_round_state_parts_the_two_provers() {
    let (c, mut w) = sample(6, 64);
    w.data[(c.word(7, 0) << 6) + 5] ^= 1;
    let [fast, slow] = proofs(&c, &w);
    assert_ne!(fast, slow);
}
