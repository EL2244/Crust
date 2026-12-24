//! The prover of the linear check (aggregate-proof-system.md, section 7.1) and the ring switch
//! (moraine-tree.md, section 2, step 2), with the items of the circuits crate's module of the same name.
pub use circuits::outer::linear_check::*;

use crate::outer::field::*;

use crate::outer::simd::*;

use super::transcript::Prover;

use super::keccak_layers::KINDS;
use super::keccak_layers::LayerClaim;
use super::keccak_layers::Src;
use super::keccak_layers::kind_cls;
use super::keccak_layers::kind_j;
use super::keccak_layers::kind_of;

use super::layout::Layout;

use rayon::prelude::*;

pub use crate::outer::bit_claim::BitClaim;
pub use crate::outer::bit_claim::RS_CHALS;

use super::transcript::ProverGrind;

use crate::outer::bit_linear::BitSum;

pub use crate::outer::bit_claim::BitAux;
pub use crate::outer::bit_claim::folded_weights;
pub use crate::outer::bit_claim::gram;
pub use crate::outer::bit_claim::phi;

/// The largest first fold of the opening whose table the prover keeps for gram.
const AUX_MAX: usize = 7;

/// A carried word's coefficient: cc_e times the scale of its origin.
fn kappa(f: &LayerClaim<E>, e: &super::keccak_layers::Carried<E>) -> E {
    e.cc * f.scale[e.origin as usize]
}

/// The bit slices of the witness summed over u with the weights eq(rho_u, u): 8 blocks of 64 slices for each column x =
/// c + 64 b. Words from top on are not committed and count as zero.
fn slices_by_column(lu: usize, w: &[u64], rho_u: &[E], top: usize) -> Vec<E8> {
    let eu = eq_table8(rho_u, E::ONE);
    let mut f = vec![E8::zero(); 8 * (w.len() >> lu)];
    let bs = BitSum::new(&eu);
    f.par_chunks_mut(8).zip(w[..top].par_chunks(1 << lu)).with_min_len(2).for_each(|(o, w)| bs.apply(w, o));
    f
}

/// The classes that hold a bank and either read lanes of a state (classes 0 and 1) or have carried columns.
fn classes_in_use(f: &LayerClaim<E>, cls: &[usize]) -> Vec<usize> {
    (0..4)
        .filter(|&k| {
            cls.contains(&k)
                && (k < 2
                    || f.carried
                        .iter()
                        .any(|e| kind_cls(e.kind as usize) == k && matches!(e.src, Src::Col(_))))
        })
        .collect()
}

/// The weights of each class in use, with j summed: M_cls(c, z) = sum_j q_j omega_(4 j + cls)(c, z), 8 blocks for each
/// class and column.
fn class_weights(
    lu: usize,
    f: &LayerClaim<E>,
    lam: &[E],
    used: &[usize],
    lc: &[[Option<usize>; 25]],
) -> Vec<E8> {
    let (wl, lam8, q) =
        (pack(&super::keccak_layers::pulled(&f.gam, lam)), pack(lam), [E::ONE + f.rho[lu], f.rho[lu]]);
    let q1 = E8::splat(q[1]);
    let w1: Vec<E8> = wl.iter().map(|&x| x * q1).collect();
    let mut colk = [E::ZERO; 4 * 64];
    for e in &f.carried {
        if let Src::Col(col) = e.src {
            let kd = e.kind as usize;
            colk[64 * kind_cls(kd) + col as usize] += kappa(f, e) * q[kind_j(kd)]
        }
    }
    let mut m = vec![E8::zero(); used.len() * 512];
    for (m, &k) in m.chunks_mut(512).zip(used) {
        for (o, &ck) in m.chunks_mut(8).zip(&colk[64 * k..64 * k + 64]) {
            if !ck.is_zero() {
                let ck = E8::splat(ck);
                for i in 0..8 {
                    o[i] = lam8[i] * ck
                }
            }
        }
        for j in 0..2 {
            for l in 0..25 {
                if let Some(col) = lc[kind_of(j, k)][l] {
                    for i in 0..8 {
                        m[8 * col + i] += if j == 1 { w1[8 * l + i] } else { wl[8 * l + i] + w1[8 * l + i] }
                    }
                }
            }
        }
    }
    m
}

/// F_cls(c, z) = the sum over the banks b of class cls and over u of `eb[b]` eq(rho_u, u) bit_z(W(u, c, b)), 8 blocks for
/// each class and column. One pass over the words: a column's words in the banks of one class are gathered and summed
/// at once, so that the cost does not depend on U.
fn class_slices(lay: &Layout, w: &[u64], rho_u: &[E], eb: &[E], cls: &[usize], used: &[usize]) -> Vec<E8> {
    let (lu, u) = (lay.lu, 1usize << lay.lu);
    let eu = eq_table8(rho_u, E::ONE);
    let sums: Vec<(Vec<usize>, BitSum)> = used
        .par_iter()
        .map(|&k| {
            let banks: Vec<usize> = (0..cls.len()).filter(|&b| cls[b] == k).collect();
            let e: Vec<E8> = banks
                .iter()
                .flat_map(|&b| {
                    let s = E8::splat(eb[b]);
                    eu.iter().map(move |&e| e * s)
                })
                .collect();
            (banks, BitSum::new(&e))
        })
        .collect();
    let mut out = vec![E8::zero(); used.len() * 512];
    out.par_chunks_mut(8).enumerate().with_min_len(4).for_each_init(Vec::new, |t, (x, o)| {
        let (banks, s) = &sums[x / 64];
        t.clear();
        for b in banks {
            t.extend_from_slice(&w[(x % 64 + 64 * b) << lu..][..u])
        }
        s.apply(t, o);
    });
    out
}

/// The weight over the high column bits and the banks after k0 column rounds: `eb[b]` M_cls(b) on the banks of the
/// classes in use, zero elsewhere.
fn expand_weights(lay: &Layout, mc: &[E8], eb: &[E], cls: &[usize], used: &[usize], k0: usize) -> Vec<E8> {
    let n = 8 * (64 >> k0);
    let mut m = vec![E8::zero(); n << lay.lb()];
    for (b, o) in m.chunks_mut(n).enumerate().take(cls.len()) {
        let Some(k) = used.iter().position(|&k| k == cls[b]) else {
            continue;
        };
        let e = E8::splat(eb[b]);
        for (x, &y) in o.iter_mut().zip(&mc[n * k..]) {
            *x = y * e
        }
    }
    m
}

/// One round on the lowest variable: g(0) and the leading coefficient of sum m f, and the folded tables.
fn round_par(m: &mut Vec<E8>, f: &mut Vec<E8>, tr: &mut Prover) -> E {
    let par = m.len() >= 4096 && rayon::current_num_threads() > 1;
    let msg = if par {
        m.par_chunks(128)
            .zip(f.par_chunks(128))
            .map(|(m, f)| crate::outer::bit_claim::round_poly(m, f))
            .reduce(|| [E::ZERO; 2], |x, y| [x[0] + y[0], x[1] + y[1]])
    } else {
        crate::outer::bit_claim::round_poly(m, f)
    };
    tr.send_e(&msg);
    let r = tr.chal_d(2);
    let r8 = E8::splat(r);
    let fold = |v: &mut Vec<E8>| {
        let h = v.len() / 2;
        for i in 0..h {
            let p = i / 8 * 16 + i % 8;
            v[i] = v[p] + r8 * (v[p] + v[p + 8])
        }
        v.truncate(h)
    };
    if par {
        rayon::join(|| fold(m), || fold(f));
    } else {
        fold(m);
        fold(f)
    }
    r
}

/// The prover of the linear check and the ring switch: rounds, slices and the switch's claim. The tables BitAux serve
/// gram in the opening.
pub fn prove(lay: &Layout, w: &[u64], f: &LayerClaim<E>, tr: &mut Prover) -> (BitClaim<E>, BitAux) {
    let (rho, s, aux) = prove_slices(lay, w, f, tr);
    let ch = tr.chals(RS_CHALS);
    let target = rs_target_direct(&ch, &s);
    (BitClaim { rho, c: ch, target }, aux)
}

/// The linear check alone: rho, the slices, and their tables over the top variables.
pub fn prove_slices(lay: &Layout, w: &[u64], f: &LayerClaim<E>, tr: &mut Prover) -> (Vec<E>, Vec<E>, BitAux) {
    let (lu, mu) = (lay.lu, lay.mu);
    assert!(
        lu >= 4
            && w.len() == 1 << mu
            && f.rho.len() == lu + 1 + lay.lb_front()
            && f.rz.len() == 6
            && f.gam.len() == 25
    );
    let lam = eq_table(&f.rz);
    let cls: Vec<usize> = (0..1 << lay.lb_front()).map(|b| bank_class(lay, b)).collect();
    let (lb, eb) = (lay.lb(), eq_table(&f.rho[lu + 1..]));
    let k0 = lb.saturating_sub(1).min(6);
    let used = classes_in_use(f, &cls);
    // lane_col of every kind, read once.
    let lc: Vec<[Option<usize>; 25]> =
        (0..KINDS).map(|kd| crate::outer::arr::from_fn(|l| lane_col(l, kd))).collect();
    let mut rho: Vec<E> = f.rho[..lu].to_vec();
    let (mut mc, mut ft) = rayon::join(
        || class_weights(lu, f, &lam, &used, &lc),
        || class_slices(lay, w, &f.rho[..lu], &eb, &cls, &used),
    );
    for _ in 0..k0 {
        rho.push(round_par(&mut mc, &mut ft, tr))
    }
    let (mut m, mut fv) = rayon::join(
        || expand_weights(lay, &mc, &eb, &cls, &used, k0),
        || slices_by_column(lu + k0, w, &rho[..lu + k0], lay.top()),
    );
    let (mut part, h) = (vec![Vec::new(); AUX_MAX + 1], lb - lay.lb_front());
    for k in k0..6 + lay.lb_front() {
        if 6 + lb - k <= AUX_MAX {
            part[6 + lb - k] = fv.clone()
        }
        rho.push(round_par(&mut m, &mut fv, tr));
    }
    let (s, part) = finish_slices(fv, part, h, &mut rho);
    tr.send_list(&s);
    (rho, s, BitAux { part })
}

/// After the rounds fv is a table over the bank bits from the front's on, which stay at zero: the slices are its entry
/// 0, and the opening's table over the top variables takes the entries whose lower high bits are zero.
fn finish_slices(fv: Vec<E8>, mut part: Vec<Vec<E8>>, h: usize, rho: &mut Vec<E>) -> (Vec<E>, Vec<Vec<E8>>) {
    for left in 0..=h.min(AUX_MAX) {
        part[left] = (0..1usize << left).flat_map(|j| fv[8 * (j << (h - left))..][..8].to_vec()).collect()
    }
    rho.extend(std::iter::repeat_n(E::ZERO, h));
    (unpack(&fv[..8]), part)
}

/// T_bits computed directly: Horner over u_i = sum_z sigma^-i(X^z) s_z.
pub fn rs_target_direct(ch: &[E], s: &[E]) -> E {
    let s8 = pack(s);
    let u: Vec<E> = unfrob()
        .iter()
        .map(|k| {
            let mut a = E8W::zero();
            for b in 0..8 {
                a += s8[b].mul_k_wide(K8::load(&k[8 * b..]))
            }
            a.reduce().hsum()
        })
        .collect();
    (1..64).rev().fold(u[63], |a, i| ch[(i - 1) / RS_STEP] * a.sq() + u[i - 1])
}
