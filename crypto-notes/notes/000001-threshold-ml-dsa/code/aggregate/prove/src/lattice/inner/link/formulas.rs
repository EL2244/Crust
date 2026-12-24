//! The link's claims and formulas on values, as the prover computes them (aggregate-inner-proof.md, section
//! 7).

use super::*;
use crate::boolean::field::eq_eval;
use crate::lattice::claims::NibClaim;
use crate::lattice::claims::TableClaim;

/// The positions of a side's plane roots, l + 64 pi. In step 6's trees the low LOG_ROWS bits, (l, pi mod 16),
/// are the rows, and seg = pi div 16 and the side name the roots.
pub(crate) const LOG_POS: usize = 14;
pub(crate) const LOG_ROWS: usize = LOG_POS - LOG_SEG;
/// The values of seg that hold a plane on side 1, O2's.
pub(crate) const SEGS_K: usize = (24 * DF).div_ceil(256 >> LOG_SEG);
/// The words of a slot's plane block.
pub(crate) const L_WORDS: usize = 1024;
/// log2 of the words of lane 31, which sides 2 and 3 read in each slot with unregistered keys.
pub(crate) const LOG_LANE: usize = 12;
/// The link's input from R1: xi'[0..lk] (six coordinates of l, then five of m, or six with unregistered
/// keys) followed by the half coordinate of xi', and LL0 and NL0.
#[derive(Clone, Debug, PartialEq)]
pub struct InClaim {
    /// The point.
    pub xi: Vec<E>,
    /// LL0.
    pub(crate) ll: E,
    /// NL0.
    pub(crate) nl: E,
}
/// The claims that leave the link (section 7, after step 8).
#[derive(Clone, Debug, PartialEq)]
pub struct Out {
    /// Link 0's claim on the plane block, with value VL.
    pub l: BitClaim,
    /// The claim on O2: its point over the key.
    pub(crate) k_key: Vec<E>,
    /// Its point over l.
    pub(crate) k_u: Vec<E>,
    /// Its point over pi.
    pub(crate) k_pi: Vec<E>,
    /// Its value VK.
    pub(crate) k_value: E,
    /// The point gp on the bases of WE, with the half last.
    pub(crate) g_pt: Vec<E>,
    /// Gv.
    pub(crate) g_value: E,
    /// The point kp on the bases of WK, with the half last.
    pub(crate) gk_pt: Vec<E>,
    /// Kv.
    pub(crate) gk_value: E,
    /// The half coordinate of the claim on O2.
    pub(crate) k_half: E,
    /// With unregistered keys, the claim on lane 31.
    pub a: Option<BitClaim>,
    /// With unregistered keys, the claim on the bases of WA, whose point ends with the half coordinate 0.
    pub ga: Option<(Vec<E>, E)>,
}
/// sqrt^e(x) for e below NE.
pub(crate) fn ladder(x: E) -> [E; NE] {
    let mut v = [x.frob(E::BITS - (NE - 1)); NE];
    for e in (0..NE - 1).rev() {
        v[e] = v[e + 1].sqr()
    }
    v
}
/// Step 4's gw_o = prod_(i<o) sqrt^i(g) for o below 24, and gw_24 = gw_5 h.
pub(crate) fn twist_coeffs(g: E, h: E) -> [E; NPOS] {
    let l = ladder(g);
    let mut c = [E::ONE; NPOS];
    for e in 1..NE {
        c[e] = c[e - 1] * l[e - 1]
    }
    c[24] = c[ex(24)] * h;
    c
}
/// Step 8's p = tp' on table_coords, with tp'_k = tp_k rt_k / dn_k, and the product of dn_k = 1 + tp_k + rt_k
/// over all coordinates.
pub(crate) fn merge_eq(sh: Shape, tp: &[E], rt: &[E]) -> (Vec<E>, E) {
    (
        table_coords(sh).iter().map(|k| tp[*k] * rt[*k] * (E::ONE + tp[*k] + rt[*k]).inv()).collect(),
        eq_eval(tp, rt),
    )
}
/// A claim on the nibble level with its word point in Bottom's order.
pub(crate) fn to_bot(sh: Shape, c: &NibClaim) -> NibClaim {
    NibClaim { word: bot_order(sh).iter().map(|k| c.word[*k]).collect(), ..c.clone() }
}
/// Bottom's claims put back in the order (low, seg, side, half).
pub(crate) fn from_bot(sh: Shape, (mut b, mut t): (BitClaim, TableClaim)) -> (BitClaim, TableClaim) {
    let o = bot_order(sh);
    b.word = arrange(&b.word, &o);
    for p in [&mut t.tau, &mut t.r] {
        *p = [p[..4].to_vec(), arrange(&p[4..], &o)].concat()
    }
    (b, t)
}
/// Step 6's claim on the roots: row (pt[0..6], pp[0..4]), position the rest of pp and the half, value P0.
pub(crate) fn root_claim(pu: &[E], pp: &[E], half: &[E], value: E) -> LevelClaim {
    LevelClaim { row: [pu, &pp[..8 - LOG_SEG]].concat(), pos: [&pp[8 - LOG_SEG..], half].concat(), value }
}
/// With unregistered keys, the weights of the three values that steps 7 and 8 read, at the coordinates low,
/// side and half.
pub fn side_weights(sh: Shape, low: &[E], side: &[E], half: E) -> [E; 3] {
    let old = E::ONE + side[1];
    [
        old * (E::ONE + side[0]) * eq0(&low[sh.n - 4..]),
        old * side[0] * eq0(&low[sh.n - 6..]),
        side[1] * (E::ONE + half),
    ]
}
/// The claims of the link from step 6's bit claim, VL, VK, and step 8's (nu_0, nu_1), p = (nib', low', side',
/// half'), Gv and Kv. With unregistered keys the caller adds the claims on lane 31 and WA.
#[expect(clippy::too_many_arguments, reason = "the values of the inner proof's section 7, under its names")]
pub fn out(sh: Shape, bc: &BitClaim, vl: E, vk: E, nu: &[E], ps: &[E], gv: E, kv: E) -> Out {
    let (row, b, wlow, t, low) = (
        [&bc.row[..], &bc.word[sh.wl()..sh.wl() + LOG_SEG]].concat(),
        &bc.bit,
        &bc.word[..sh.wl()],
        &ps[..4],
        &ps[4..],
    );
    let half = &low[sh.wl() + sh.form().side_bits()..];
    Out {
        l: BitClaim {
            row: [&b[2..6], &wlow[..sh.n - 4]].concat(),
            word: [&row[4..6], &b[..2], &row[8..14]].concat(),
            bit: [&row[6..8], &row[..4]].concat(),
            value: vl,
        },
        k_key: [&b[..], &wlow[..sh.n - 6]].concat(),
        k_u: row[..6].to_vec(),
        k_pi: row[6..14].to_vec(),
        k_value: vk,
        g_pt: [nu, t, &low[..sh.n - 4], half].concat(),
        g_value: gv,
        gk_pt: [nu, t, &low[..sh.n - 6], half].concat(),
        gk_value: kv,
        k_half: bc.word[sh.half()],
        a: None,
        ga: None,
    }
}
/// eq(q, 0).
pub(crate) fn eq0(q: &[E]) -> E {
    q.iter().map(|x| E::ONE + *x).product()
}
