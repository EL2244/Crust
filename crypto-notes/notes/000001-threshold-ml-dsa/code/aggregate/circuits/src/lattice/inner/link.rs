//! The link's fixed data (aggregate-inner-proof.md, section 7): the factors of each link row, their classes
//! and positions, the wiring omega, and the orders in which the link's rounds bind their coordinates. With
//! unregistered keys (unregistered-keys.md) the link also reads the slots' own keys from lane 31.

use super::ring_check::{SEG_C, SEG_HC, SEG_HI, SEG_TR, SEG_Y, SEGMENTS};
use crate::boolean::field::E;
use crate::boolean::field::eq_table;
use crate::lattice::fq::DF;

/// The bits of seg = pi div 16, which with the side names a root of step 6's trees.
pub const LOG_SEG: usize = 4;
/// The bits of a class cs = (m mod 16) + 16 k0 + 32 (m div 16), and of a product row l + 64 cs.
pub(crate) const LOG_C: usize = 6;
pub(crate) const LOG_PR: usize = 6 + LOG_C;
/// The positions in use: a factor of exponent e sits at position e, or at 24 where e is taken.
pub const NPOS: usize = 25;
/// log2 of a product row's 32 positions.
pub const LOG_F: usize = 5;
/// The exponents of the Frobenius maps lie below NE.
pub const NE: usize = 24;

/// The factor frob^e(PL[side][l + 64 pi]) of a link row.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Factor {
    /// 0 for the plane block, 1 for O2, and 2 or 3 for the two halves of lane 31 with unregistered keys.
    pub side: u8,
    /// The plane.
    pub pi: u16,
    /// The exponent of the Frobenius map.
    pub e: u8,
}

/// Link row m's L factors (k0 = 0) or N factors (k0 = 1) in the table of section 5. Side 0's planes are the
/// plane block's (section 2): bit i of Z(a) at 20 a + i; for y_k, bit i < 16 of v' at 100 + 24 k + i, bit d +
/// 1 of k' at 116 + 24 k + d, (bit 0 of k', x, h, bit 16 of v') at 120 + 24 k + d and bit 17 of v' at 244 +
/// k; pos at 250, neg at 251 and tr at 252 + d. Side 1's plane 24 v + b is bit b of coordinate v of the
/// folded keys in O2.
fn factors_registered(k0: usize, m: usize) -> Vec<Factor> {
    const LAST_Y: usize = SEG_TR - 1;
    let f = |pi: usize, e: usize| Factor { side: 0, pi: pi as u16, e: e as u8 };
    match (k0, m) {
        // Z's top bit weighs 631 = 2^10 - 2^8 - 2^7 - 2^3 - 2^0 in lo.
        (0, 0..SEG_C) => (0..10).map(|e| f(20 * m + e, e)).chain([f(20 * m + 19, 10)]).collect(),
        (1, 0..SEG_C) => [8, 7, 3, 0].iter().map(|e| f(20 * m + 19, *e)).collect(),
        // c = pos + (q - 1) neg, and q - 1 = 2^23 - 2^13.
        (0, SEG_C) => vec![f(250, 0), f(251, 23)],
        (1, SEG_C) => vec![f(251, 13)],
        (0, SEG_HC) => (0..6).map(|k| f(122 + 24 * k, k)).chain([f(250, 6), f(251, 7)]).collect(),
        (0, SEG_Y..=LAST_Y) => {
            let k = m - SEG_Y;
            let mut v: Vec<Factor> = (0..16).map(|i| f(100 + 24 * k + i, 5 + i)).collect();
            v.extend((0..4).map(|p| f(116 + 24 * k + p, p + 1)));
            v.extend([f(120 + 24 * k, 0), f(121 + 24 * k, 5), f(123 + 24 * k, 21), f(244 + k, 22)]);
            v
        }
        // 32 times 130,816 is 2^22 - 2^13.
        (1, SEG_Y..=LAST_Y) => vec![f(244 + m - SEG_Y, 13)],
        (0, SEG_TR) => (0..4).map(|p| f(252 + p, p)).collect(),
        // Z's top bit weighs 511 = 2^9 - 1 in hi.
        (0, SEG_HI..SEGMENTS) => (0..10).map(|e| f(20 * (m - SEG_HI) + 10 + e, e)).collect(),
        (1, SEG_HI..SEGMENTS) => vec![f(20 * (m - SEG_HI) + 19, 0)],
        (0, SEGMENTS..SEG_LA) => {
            (0..23).map(|b| Factor { side: 1, pi: (24 * (m - SEGMENTS) + b) as u16, e: b as u8 }).collect()
        }
        _ => vec![],
    }
}
/// The two links: that of registered keys, and that of unregistered keys, whose slots hold their own keys.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Form {
    /// Registered keys, read from O2.
    Registered,
    /// Unregistered keys, read from lane 31 of each slot.
    Any,
}
/// The first segment of the rows LA and LT with unregistered keys, and their count: four for each of the five
/// columns of A, and four for t1.
pub(crate) const SEG_LA: usize = SEGMENTS + DF;
pub(crate) const NSEG_A: usize = 24;
impl Form {
    /// The form that a table was recorded for: only unregistered keys have a block WA.
    pub fn of(t: &crate::outer::exponent::XTab) -> Self {
        if t.wa != (0, 0) { Form::Any } else { Form::Registered }
    }
    /// One more bit of a class and of a side with unregistered keys.
    fn more(self) -> usize {
        (self == Form::Any) as usize
    }
    /// log2 of the link block's rows.
    pub fn lk(self) -> usize {
        super::recorder::LINK_LC + 1 + self.more()
    }
    /// The bits of a class.
    pub fn log_c(self) -> usize {
        LOG_C + self.more()
    }
    /// The bits of a product row.
    pub fn log_pr(self) -> usize {
        LOG_PR + self.more()
    }
    /// The bits of the side.
    pub fn side_bits(self) -> usize {
        1 + self.more()
    }
    /// Step 5's PO over (pi, side). Its length is the number of omega's column coordinates.
    pub fn wire_order(self) -> Vec<usize> {
        WIRE_ORDER.into_iter().chain(9..9 + self.more()).collect()
    }
    /// Step 5's rounds, without the one over the half.
    pub(crate) fn twist_rounds(self) -> usize {
        TWIST_ROUNDS + 2 * self.more()
    }
}
/// The plane pa = t + 128 y of lane 31 that holds bit e of coefficients 64 h to 64 h + 63 of column p of A,
/// or of t1 at p = 5 (unregistered-keys.md). Word t + 128 (k + 8 y) of the lane holds that plane for row k of
/// the key.
pub(crate) const fn lane_plane(p: usize, h: usize, e: usize) -> usize {
    match p {
        0..4 => h + 4 * e + 128 * p,
        4 => 96 + e + 128 * h,
        _ if e < 4 => 92 + e + 128 * h,
        _ => 115 + e + 128 * h,
    }
}
/// The planes of column p of A, or of t1 at p = 5.
pub(crate) const fn lane_planes(p: usize) -> usize {
    if p < 5 { 23 } else { 10 }
}
/// The factors of link row m in each form. With unregistered keys there is no row for tr, and the rows LA and
/// LT follow those of O2.
pub(crate) fn factors_of(form: Form, k0: usize, m: usize) -> Vec<Factor> {
    if form != Form::Any {
        return factors_registered(k0, m);
    }
    match (k0, m) {
        (_, SEG_TR) => vec![],
        (_, 0..SEG_LA) => factors_registered(k0, m),
        (0, m) if m < SEG_LA + NSEG_A => {
            let (p, h) = ((m - SEG_LA) / 4, (m - SEG_LA) % 4);
            let at = |e: usize| lane_plane(p, h, e);
            (0..lane_planes(p))
                .map(|e| Factor { side: 2 + (at(e) >> 8) as u8, pi: (at(e) & 255) as u16, e: e as u8 })
                .collect()
        }
        _ => vec![],
    }
}
/// The (k0, m) of each class cs, in order.
pub fn classes_of(form: Form) -> Vec<(usize, usize)> {
    (0..1usize << form.log_c()).map(|c| (c >> 4 & 1, (c & 15) + 16 * (c >> 5))).collect()
}
/// The factors of link row m with their positions: a factor sits at its exponent, or at the first free
/// position from 24 on.
pub(crate) fn positioned_of(form: Form, k0: usize, m: usize) -> Vec<(usize, Factor)> {
    let mut used = [false; 32];
    factors_of(form, k0, m)
        .into_iter()
        .map(|f| {
            let s = if !used[f.e as usize] { f.e as usize } else { (24..32).find(|s| !used[*s]).unwrap() };
            used[s] = true;
            assert!(s < NPOS);
            (s, f)
        })
        .collect()
}
/// The exponent of position o.
pub const fn ex(o: usize) -> usize {
    if o == 24 { 5 } else { o }
}
/// The wiring omega of a form, as (class, position, plane + 256 side) triples in order, made once.
pub fn wiring_of(form: Form) -> &'static [(usize, usize, usize)] {
    static WA: std::sync::OnceLock<Vec<(usize, usize, usize)>> = std::sync::OnceLock::new();
    static WS: std::sync::OnceLock<Vec<(usize, usize, usize)>> = std::sync::OnceLock::new();
    let make = || -> Vec<_> {
        let mut w: Vec<_> = classes_of(form)
            .iter()
            .enumerate()
            .flat_map(|(c, &(k0, m))| {
                positioned_of(form, k0, m).into_iter().map(move |(s, f)| {
                    assert_eq!(ex(s), f.e as usize);
                    (c, s, f.pi as usize + 256 * f.side as usize)
                })
            })
            .collect();
        w.sort();
        w
    };
    match form {
        Form::Registered => &WS,
        Form::Any => &WA,
    }
    .get_or_init(make)
}
/// omega's extension at (row, col): row is (position, class), col is (plane, side).
pub(crate) fn omega_at_of(form: Form, row: &[E], col: &[E]) -> E {
    let (es, ec, ep) = (eq_table(&row[..LOG_F]), eq_table(&row[LOG_F..]), eq_table(col));
    wiring_of(form).iter().map(|&(c, s, p)| es[s] * ec[c] * ep[p]).sum()
}

/// A class of 2^n slots and keys as the link sees it. Step 6's word index is low + 2^wl (seg + 16 side), with
/// the half one coordinate above the side.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// log2 of the slots.
    pub n: usize,
    /// Unregistered keys: the side has two bits, and the words have one more low coordinate.
    pub any: bool,
}
impl Shape {
    /// The shape with registered keys.
    pub fn registered(n: usize) -> Self {
        Self { n, any: false }
    }
    /// The shape with unregistered keys.
    pub fn any(n: usize) -> Self {
        Self { any: true, ..Self::registered(n) }
    }
    /// The link's form.
    pub fn form(&self) -> Form {
        if self.any { Form::Any } else { Form::Registered }
    }
    /// The place of the half among step 6's word coordinates.
    pub fn half(&self) -> usize {
        self.side() + self.form().side_bits()
    }
    /// The place of the side among step 6's word coordinates.
    pub fn side(&self) -> usize {
        self.wl() + LOG_SEG
    }
    /// The low word coordinates: n - 4, or n - 3 with unregistered keys.
    pub fn wl(&self) -> usize {
        self.n - 4 + self.any as usize
    }
    /// All of step 6's word coordinates.
    pub fn log_words(&self) -> usize {
        self.half() + 1
    }
}

/// Step 5's PW: round i below 12 binds coordinate PW_i of (l, cs), and the next round binds the half. With
/// unregistered keys the class has one more bit, and round 13 binds the half.
pub(crate) const TWIST_ORDER: [usize; LOG_PR + 2] = [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13];
/// Step 5's PO: the rounds after the positions bind coordinate PO_i of (pi, side).
pub(crate) const WIRE_ORDER: [usize; 9] = [3, 2, 1, 0, 4, 5, 6, 7, 8];
/// Step 5's rounds over (l, cs), the position and (pi, side), without the one over the half.
pub(crate) const TWIST_ROUNDS: usize = LOG_PR + LOG_F + 9;
/// Step 5's challenges as the points (pt, o2, pp): over (l, cs) with the half, over the position, highest bit
/// first, and over (pi, side).
pub(crate) fn points_of<T: Clone>(form: Form, d: &[T]) -> (Vec<T>, Vec<T>, Vec<T>) {
    let wires = form.wire_order();
    let k = d.len() - LOG_F - wires.len();
    (
        arrange(&d[..k], &TWIST_ORDER[..k]),
        d[k..k + LOG_F].iter().rev().cloned().collect(),
        arrange(&d[k + LOG_F..], &wires),
    )
}
/// The point whose coordinate order[i] is drawn[i].
pub fn arrange<T: Clone>(drawn: &[T], order: &[usize]) -> Vec<T> {
    let mut p = drawn.to_vec();
    for (i, k) in order.iter().enumerate() {
        p[*k] = drawn[i].clone()
    }
    p
}

/// The degree of step 8's rounds.
pub const GD: usize = 4;
/// The coordinates of (nib, low, seg, side, half) on which the trees' leaves depend: all but seg's (step 8).
pub fn table_coords(sh: Shape) -> Vec<usize> {
    (0..4 + sh.wl()).chain(4 + sh.side()..4 + sh.log_words()).collect()
}
/// Step 6's order of Bottom's word coordinates: coordinate i is coordinate bot_order[i] of (low, seg, side,
/// half). It is (seg_0, seg_1, low, seg_2, seg_3, side, half) at nu = 8 with registered keys, and (low, seg,
/// side, half) otherwise.
pub fn bot_order(sh: Shape) -> Vec<usize> {
    let (wl, lw) = (sh.wl(), sh.log_words());
    if sh.n <= 8 && !sh.any {
        [wl, wl + 1].into_iter().chain(0..wl).chain(wl + 2..lw).collect()
    } else {
        (0..lw).collect()
    }
}
/// The points (slot, word, bit) of the claim on lane 31, from the points of step 6's bit claim. With
/// unregistered keys a word of step 6's tree holds bit k + 8 (j mod 8) for row k of slot j's key.
pub fn lane_points<T: Clone>(sh: Shape, row: &[T], word: &[T], bit: &[T]) -> [Vec<T>; 3] {
    let pa = [&row[6..], &word[sh.wl()..=sh.side()]].concat();
    [[&bit[3..], &word[..sh.wl()]].concat(), [&pa[..7], &bit[..3], &pa[7..]].concat(), row[..6].to_vec()]
}
