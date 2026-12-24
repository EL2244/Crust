//! Shapes, the layout of the committed table, and the transcript's first key.
use crate::code::Domain;
use crate::field::*;
use crate::instance::Instance;
use crate::oracle::*;
use crate::relation::Equation;
use crate::ring::Q;
use mldsa::native::{Set, S65, S87};
use tiny_keccak::{Hasher, Shake};

#[derive(Clone, Copy, Debug)]
pub struct Shape { pub number: u64, pub set: Set, pub t: usize, pub d: usize, pub rho: usize, pub grind: u32 }
/// The shapes of Section H, with their numbers.
pub const SHAPES: [Shape; 6] = [
    Shape { number: 0, set: S65, t: 14, d: 13, rho: 48, grind: 14 }, Shape { number: 1, set: S87, t: 14, d: 13, rho: 47, grind: 13 },
    Shape { number: 2, set: S65, t: 16, d: 12, rho: 43, grind: 9 }, Shape { number: 3, set: S87, t: 16, d: 12, rho: 42, grind: 8 },
    Shape { number: 4, set: S65, t: 12, d: 15, rho: 59, grind: 11 }, Shape { number: 5, set: S87, t: 12, d: 15, rho: 58, grind: 11 },
];
/// Bits of grinding, by the step in which the challenge is drawn.
pub mod grind {
    pub const POINTS: u32 = 9; pub const DEGREE_2: u32 = 5; pub const DEGREE_3: u32 = 6; pub const LAYER_SCALE: u32 = 8;
    pub const ROW_SCALE: u32 = 6; pub const FIVE_EQUATIONS: u32 = 6; pub const RING: u32 = 3; pub const DEGREE_5: u32 = 7; pub const SWITCH: u32 = 11;
    pub const TABLE: [u32; 9] = [POINTS, DEGREE_2, DEGREE_3, LAYER_SCALE, ROW_SCALE, FIVE_EQUATIONS, RING, DEGREE_5, SWITCH];
}
pub const PADS: usize = 631;
const LABEL: &[u8; 32] = b"stand-alone ML-DSA proof, form 1";

pub struct Setup {
    pub instance: Instance, pub shape: Shape, pub sid: Dg,
    /// R, kappa, and the first columns of I_p and of the pad zone
    pub rows: usize, pub kappa: usize, pub ip: usize, pub zone: usize,
    /// The first pad of each triple in F.
    pub triples: Vec<usize>,
    pub g: F,
    /// g^(2^(42 j) v) and g^(2^(42 j + 12) v), and T on the two late words
    powers: [[Vec<F>; 2]; 3], late: Vec<F>,
}
pub fn shake256(parts: &[&[u8]]) -> Dg { let mut h = Shake::v256(); for p in parts { h.update(p); } let mut o = [0; 32]; h.finalize(&mut o); words(&o).try_into().unwrap() }

impl Setup {
    pub fn new(shape: Shape, ctx: [u8; 6], rho: [u8; 32]) -> Setup {
        let instance = Instance::new(shape.set, ctx, rho);
        let rel = &instance.relation;
        let rows = (rel.words + 192).div_ceil(128);
        let (ip, zone) = (128 + shape.t + 1, 128 + shape.t + 13);
        let kappa = zone + (2 * PADS + 2).div_ceil(rows);
        assert!((12..=61).contains(&rows) && rel.linear_words <= 1 << 11 && rel.segments.len() <= 1 << 8 && rel.row_count() <= 1 << 15);
        assert!(shape.d >= 8 && shape.d < 16 && (shape.t + 1) << shape.d <= 1 << 19 && shape.number < 32 && kappa + shape.rho - 1 <= 256 && 2 * PADS > (kappa - 1 - zone) * rows);
        let layers = (0..4).map(|n| 1 + 53 * n + 49);
        let trees = (1..=16).scan(1 + 4 * 53 + 33, |at, n| { *at += 2 * n + 3; Some(*at - 3) });
        let triples = layers.chain([1 + 4 * 53 + 30]).chain(trees).collect();
        let numbers = [shape.number, shape.t as u64, shape.d as u64, shape.rho as u64, shape.grind as u64, rows as u64, kappa as u64];
        let sid = shake256(&[LABEL, &bytes(&numbers), &bytes(&grind::TABLE.map(|g| g as u64)), &bytes(&rel.encode())]);
        let g = generator();
        let table = |base: F, n| std::iter::successors(Some(F::ONE), |p| Some(*p * base)).take(n).collect::<Vec<_>>();
        let powers = [0, 1, 2].map(|j| [table(g.pow(1 << (42 * j)), 1 << 12), table(g.pow(1 << (42 * j + 12)), 1 << 11)]);
        let late = (0..64).map(|i| if i < 51 { F::ONE + g.pow((Q as u128) << (42 * (i / 17) + i % 17)) } else { F::ZERO }).collect();
        Setup { instance, shape, sid, rows, kappa, ip, zone, triples, g, powers, late }
    }
    pub fn domain(&self) -> Domain { Domain { shape: self.shape.number, t: self.shape.t, d: self.shape.d } }
    /// Row and column of entry i of the pad zone. Pad k is entry 2k plus y times entry 2k + 1.
    pub fn zone_entry(&self, i: usize) -> (usize, usize) { (i % self.rows, self.zone + i / self.rows) }
    /// The number of coefficients of each committed row: those of W, G and U_0.
    pub fn widths(&self) -> Vec<usize> { let mut w = vec![self.kappa; self.rows + 2]; w.push(self.kappa + self.shape.rho - 1); w }
    /// Step 5: the tables T_0 and T_1, at 64 w + i.
    pub fn exponent_tables(&self, q: &Equation) -> [Vec<F>; 2] {
        [0, 1].map(|th| {
            let mut t = vec![F::ZERO; q.a.len()];
            for (out, a) in t.chunks_exact_mut(4).zip(q.a.chunks_exact(4)) {
                macro_rules! limb { ($j:expr) => {{ let v = [a[0].0[3 * th + $j] as usize, a[1].0[3 * th + $j] as usize, a[2].0[3 * th + $j] as usize, a[3].0[3 * th + $j] as usize];
                    F4::gather(&self.powers[$j][0], v.map(|v| v & 4095)) * F4::gather(&self.powers[$j][1], v.map(|v| v >> 12)) }} }
                (F4::splat(F::ONE) + limb!(0) * limb!(1) * limb!(2)).store(out, 0);
            }
            let w = 64 * (self.instance.relation.late + th);
            t[w..w + 64].copy_from_slice(&self.late);
            t
        })
    }
}
