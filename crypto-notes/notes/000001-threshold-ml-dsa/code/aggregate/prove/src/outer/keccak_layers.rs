//! The prover of the Keccak layers (aggregate-proof-system.md, section 7.1), with the items of the circuits crate's
//! module of the same name: the top layer (top.rs), the five lower layers (lower.rs) and their shared kernels.
use super::layout::Layout;
use super::transcript::Prover;
use super::transcript::ProverGrind;
use crate::outer::field::*;
use crate::outer::kernels::Z;
use crate::outer::simd::*;
use aggregate_simd::isa::*;
pub use circuits::outer::keccak_layers::*;
mod pools;
pub use pools::*;
mod lower;
use lower::*;

/// pi, rho and theta of the states of eight consecutive rows, lane by lane.
pub type Blk = [Z; 25];
/// Whether the rows of a kind hold calls: their chi carries the round constant, and AND rows and free rows carry none.
#[inline(always)]
pub(crate) fn call_kind(kd: usize) -> bool {
    kind_cls(kd) < 2
}
/// Whether the layout is valid with lu >= 4 and a bank of calls or ANDs, and w has its 2^mu words. The fast
/// provers load eight words by kernels::ld, unchecked in a release build, from (c + 64 b) 2^lu + 8 k, with
/// c < 64, b < nb + na and 8 k + 8 <= 2^lu. In a valid layout each lies below 64 (nb + na) 2^lu < 2^mu.
pub(crate) fn fits(lay: &Layout, w: &[u64]) -> bool {
    lay.front_valid() && w.len() == 1 << lay.mu
}
/// The message of the check above.
pub(crate) const FITS: &str =
    "witness length: the layers take 2^mu words of a layout the front accepts (valid, lu >= 4, nb + na >= 1)";
/// The index in base 3 of the grid point whose digits are the bits of i.
#[inline(always)]
pub(crate) fn tri(i: usize) -> usize {
    (0..usize::BITS as usize - i.leading_zeros() as usize).map(|k| (i >> k & 1) * 3usize.pow(k as u32)).sum()
}
/// Binds the lowest coordinate of a table to x.
pub fn fold1(v: &mut Vec<E>, x: E) {
    *v = v.chunks(2).map(|p| p[0] + x * (p[0] + p[1])).collect()
}
/// Binds the lowest coordinate of a table of three points a coordinate (0, 1 and infinity) to x.
pub fn fold3(v: &mut Vec<E>, x: E) {
    *v = v.chunks(3).map(|t| t[0] + x * (t[0] + t[1] + t[2] + x * t[2])).collect()
}
/// Sends a cubic round by its coefficients c0, c2 and c3, and returns the challenge (Cubic of section 7.1).
pub(crate) fn cubic(tr: &mut Prover, claim: &mut E, c0: E, c2: E, c3: E) -> E {
    tr.send_e(&[c0, c2, c3]);
    let x = tr.chal_d(3);
    let c1 = *claim + c2 + c3;
    *claim = c0 + x * (c1 + x * (c2 + x * c3));
    x
}
/// Sends a round with eq(r, X) factored out, from h(0) and the leading coefficient, as h1 and h2 of Eq_n; rinv is 1 /
/// r.
pub(crate) fn eq_send(tr: &mut Prover, claim: &mut E, rinv: E, t0: E, ti: E) -> E {
    let e = (*claim + t0) * rinv;
    tr.send_e(&[e + ti, ti]);
    let x = tr.chal_d(2);
    *claim = t0 + x * (e + ti + x * ti);
    x
}
/// zeta and the point r0 of the top layer, after the nonce Pow(13 + fv).
pub(crate) fn top_point(tr: &mut Prover, v: usize) -> (E, Vec<E>) {
    let (a, r0) = if super::transcript::SMALL {
        tr.pow(13 + v);
        let mut p = tr.chals(10 + v);
        (p.remove(0), p)
    } else {
        (tr.chal(), tr.power_point(9 + v))
    };
    (a, r0)
}
/// W(l, z) = U(l, z) + Col_(x+1)(z) + Col_(x+4)(z + 1) with U(l, z) = gam_pi(l) lam(z + `RHO[l]`) and Col_x the sum of U
/// over y: the weight that Close pulls back through one round.
pub fn pulled(gam: &[E], lam: &[E]) -> Vec<E> {
    use crate::outer::keccak::RHO;
    use crate::outer::keccak::pi;
    let ext: Vec<E> = lam.iter().chain(lam).chain(&lam[..8]).copied().collect();
    // 72 values a lane, so that z + 1 needs no wrap.
    let t: Vec<[E8; 9]> = (0..25)
        .map(|l| {
            let g = E8::splat(gam[pi(l)]);
            crate::outer::arr::from_fn(|k| E8::from_slice(&ext[RHO[l] as usize + 8 * k..]) * g)
        })
        .collect();
    let col: Vec<Vec<E>> = (0..5)
        .map(|x| {
            unpack(&crate::outer::arr::from_fn::<E8, 9, _>(|k| {
                t[x][k] + t[x + 5][k] + t[x + 10][k] + t[x + 15][k] + t[x + 20][k]
            }))
        })
        .collect();
    let both: Vec<Vec<E>> =
        (0..5).map(|x| (0..64).map(|z| col[(x + 1) % 5][z] + col[(x + 4) % 5][z + 1]).collect()).collect();
    let mut w = Vec::with_capacity(1600);
    for l in 0..25 {
        w.extend(unpack(&t[l][..8]).into_iter().zip(&both[l % 5]).map(|(a, &b)| a + b))
    }
    w
}
/// The six layers: the top layer and five lower ones. Returns the claim that weights::verify returns on the proof. They
/// run under one team (team.rs), whose passes are cut for at most 17 threads, and for no more than one helper for each
/// 8 blocks of live rows, so that small layouts do not split finer than their work.
pub(crate) fn prove(lay: &Layout, w: &[u64], st: &super::trace::States, tr: &mut Prover) -> LayerClaim<E> {
    assert!(fits(lay, w), "{FITS}");
    let live = 2 * lay.u() * (lay.nb + lay.na) / 8;
    team::with((live / 8).min(16), || prove_in(lay, w, st, tr))
}
/// The six layers, inside the team.
fn prove_in(lay: &Layout, w: &[u64], st: &super::trace::States, tr: &mut Prover) -> LayerClaim<E> {
    assert!(fits(lay, w), "{FITS}");
    use weights::*;
    // The top layer's round.
    const TOP: usize = super::layout::STRIDE - 1;
    let mut c = super::context::Native::new();
    let (mut s, top) = top::prove(lay, w, st.b(TOP), tr);
    let (mut cols, mut consts) = (vec![Vec::new(); KINDS], vec![Vec::new(); KINDS]);
    for k in &top {
        match k.src {
            Src::Col(x) => cols[k.kind as usize].push((x, k.cc)),
            Src::Const(x) => consts[k.kind as usize].push((x, k.cc)),
        }
    }
    let (mut k0, mut rw) = ([E::ZERO; TOP], [E::ZERO; TOP]);
    for i in (0..TOP).rev() {
        let gam: Vec<E> = (0..25).map(|l| s.ep[l % 5] * s.ey[l / 5]).collect();
        let lam = eq_table(&s.rz);
        let f = Form { w: pulled(&gam, &lam), lam, cols, consts, rho: by_bit(&s.rt), claim: s.claim };
        let o = prove_lower(lay, i, st.b(i), w, &f, tr);
        let eta = tr.chal_d(5);
        let ep = powers(&mut c, &eta);
        let mut ey = eq_table(&o.ry);
        ey.truncate(5);
        (k0[i], rw[i]) = (ey[0] * eq_eval(&s.rz, &o.rz), ey[0] * o.wx[0]);
        (cols, consts) = (f.cols, f.consts);
        for x in cols.iter_mut().flatten() {
            x.1 *= k0[i]
        }
        for x in consts.iter_mut().flatten() {
            x.1 *= k0[i]
        }
        for kd in super::linear_check::LANE_KINDS {
            consts[kd].push((rc_kind(kd, i), rw[i]))
        }
        let claim = close(&mut c, &o.claim, &o.wx, &o.b, &ep);
        s = Step { ep, ey, rz: o.rz, rt: by_round(&o.rt), claim };
    }
    last_form(&mut c, s, top, &k0, &rw)
}

/// The prover of the Keccak layers and the linear check, without the ring switch.
pub mod front {
    use super::super::layout::Layout;
    use super::super::linear_check;
    use super::super::linear_check::BitAux;
    use super::super::trace::States;
    use super::super::transcript::Prover;
    use crate::outer::field::E;
    pub use circuits::outer::keccak_layers::front::*;
    /// The physical point and the 64 slices claimed at it, with the tables that the opening takes from the switch.
    pub fn prove_slices(lay: &Layout, w: &[u64], st: &States, tr: &mut Prover) -> (Vec<E>, Vec<E>, BitAux) {
        assert!(super::fits(lay, w), "{}", super::FITS);
        let f = super::prove(lay, w, st, tr);
        linear_check::prove_slices(lay, w, &f, tr)
    }
}

pub mod grid;
pub mod team;
pub mod top;
