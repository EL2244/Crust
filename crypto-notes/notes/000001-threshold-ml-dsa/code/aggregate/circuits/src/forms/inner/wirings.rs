//! The wirings gamma, beta, alpha and omega (aggregate-inner-proof.md, sections 6, 7 and 10) as tables of a
//! stack, and the inner verifier on a stack (StackedInner), whose claims leave as claims on Tab. A wiring's
//! claim holds if its value is the wiring's extension at the claim's point.
//!
//! Each wiring is one table. Row bit 4 of the stack stays zero, so that a block of rows holds as many entries
//! as a block of columns and a regular family is one run. A wiring's six lowest row bits sit on the
//! template's row and selector coordinates, and its six lowest column bits on the template's column.
//!
//! gamma has row = cell and column = (row of MC, position); the cells of WE, of WA and of WK outside MC are
//! in closed form and have no entry. beta has row = (slot, cell) and column = (low three group bits,
//! multiplier, other group bits) of V1. alpha has row = (slot, cell) and column = half-word. omega has row =
//! (slot, class) and column = (plane, side).

use super::arithmetic::Wire;
use super::slot_table;
use crate::lattice::inner::link;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Circuit;
use crate::outer::context::Csr;
use crate::outer::context::Ctx;
use crate::outer::exponent::LDFP;
use crate::outer::exponent::LG;
use crate::outer::exponent::NONE;
use crate::outer::exponent::XTab;
use crate::outer::field::E;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::system::Claim;
/// The wirings' names, in the order in which their claims leave.
pub(crate) const NAMES: [&str; 4] = ["gamma", "beta", "alpha", "omega"];
/// For wiring k: whether the claim's row and column trade places, and for each row and column bit of the
/// table the claim's coordinate.
fn order(t: &XTab, k: usize) -> (bool, Vec<usize>, Vec<usize>) {
    let slot_cell = || (t.lc..t.lc + LDFP).chain(0..t.lc).collect::<Vec<_>>();
    match k {
        0 => (true, (0..t.lc).collect(), (0..t.mc.1 + LG).collect()),
        1 => (false, slot_cell(), (t.lm..t.lm + 3).chain(0..t.lm).chain(t.lm + 3..t.lv1()).collect()),
        2 => (false, slot_cell(), (0..t.l3 + 1).collect()),
        _ => {
            let form = link::Form::of(t);
            (false, (0..link::LOG_F + form.log_c()).collect(), (0..form.wire_order().len()).collect())
        }
    }
}
/// The bits of x at the places ord, packed low first.
fn gather(x: usize, ord: &[usize]) -> usize {
    ord.iter().enumerate().map(|(i, j)| (x >> j & 1) << i).sum()
}
/// (column bits, row bits without the selector) that the stack must have for the wirings.
pub fn dims(t: &XTab) -> (usize, usize) {
    (0..4)
        .map(|k| {
            let o = order(t, k);
            (o.2.len(), o.1.len() - 1)
        })
        .fold((6, 5), |a, b| (a.0.max(b.0), a.1.max(b.1)))
}
/// The four wirings as bare matrices in the stack's coordinates.
pub fn matrices(t: &XTab) -> [Circuit; 4] {
    core::array::from_fn(|k| {
        let (swap, ro, co) = order(t, k);
        let ones: Vec<(usize, usize)> = if k == 3 {
            link::wiring_of(link::Form::of(t)).iter().map(|&(c, s, p)| (s + (c << link::LOG_F), p)).collect()
        } else {
            let (v, l, ln) = [
                (&t.gamma[t.mc.0 << LG..(t.mc.0 + (1 << t.mc.1)) << LG], t.mc.1, LG),
                (&t.beta[..], t.lc, LDFP),
                (&t.alpha[..], t.lc, LDFP),
            ][k];
            v.iter()
                .enumerate()
                .filter(|x| *x.1 != NONE)
                .map(|(i, x)| {
                    let a = (i >> ln) + ((i & ((1 << ln) - 1)) << l);
                    if swap { (*x as usize, a) } else { (a, *x as usize) }
                })
                .collect()
        };
        let m = (ro.len() - 1).max(5);
        let mut rows: Vec<Vec<(u32, E)>> = vec![vec![]; 4 << m];
        for (r, c) in ones {
            let r = gather(r, &ro);
            rows[(r >> 4 & 3) << m | (r & 15) | (r >> 6) << 5].push((gather(c, &co) as u32, E::ONE))
        }
        let mats = core::array::from_fn(|sel| {
            let mut csr = Csr::new();
            for r in &mut rows[sel << m..(sel + 1) << m] {
                r.sort_unstable_by_key(|x| x.0);
                csr.push(r)
            }
            csr
        });
        Circuit::bare(Layout { mu: co.len().max(9), lu: 3, nb: 0, na: 0, mi: m - 5, sl: 6, cut: 0 }, mats)
    })
}
/// The point of the stack at which the claim on wiring k is a claim on Tab, with the wiring at table ty.
pub(crate) fn stack_point<V: Clone>(
    t: &XTab,
    k: usize,
    w: &Wire<V>,
    st: &Stack,
    ty: usize,
    zero: &V,
    one: &V,
) -> Vec<V> {
    let (swap, ro, co) = order(t, k);
    let (r, c) = if swap { (&w.col, &w.row) } else { (&w.row, &w.col) };
    assert!(
        r.len() == ro.len()
            && c.len() == co.len()
            && co.len() <= st.mu
            && ro.len() - 1 <= st.m
            && ty >> st.lty == 0,
        "wiring {k} does not fit the stack"
    );
    let r: Vec<V> = ro.iter().map(|i| r[*i].clone()).collect();
    let mut p: Vec<V> = co.iter().map(|i| c[*i].clone()).collect();
    p.resize(st.mu, zero.clone());
    p.extend_from_slice(&r[..4]);
    p.push(zero.clone());
    p.extend_from_slice(&r[6..]);
    p.resize(st.mu + st.m, zero.clone());
    p.extend_from_slice(&r[4..6]);
    p.extend((0..st.lty).map(|i| if ty >> i & 1 == 1 { one.clone() } else { zero.clone() }));
    p
}
/// What verify_one_message returns: the claims on Tab, the digest words and the count s.
#[cfg(not(feature = "module"))]
type OneMessage<V> = (Vec<Claim<V>>, Vec<V>, V);
/// The inner verifier on a stack. Its six tables sit at codes ty0 to ty0 + 5, ty0 even: T, Kc, gamma, beta,
/// alpha and omega.
pub struct StackedInner {
    /// The inner proof's class.
    pub sys: InnerSystem,
    /// The stack.
    pub st: Stack,
    /// The code of the first table.
    pub ty0: usize,
}
impl StackedInner {
    /// The six tables of a class.
    pub fn data(sys: &InnerSystem) -> Vec<Circuit> {
        slot_table::table_of(&sys.setup.prep).into_iter().chain(matrices(&sys.shape)).collect()
    }
    /// (column bits, row bits) that the stack must reach for the six tables.
    pub fn dims(sys: &InnerSystem) -> (usize, usize) {
        let (a, b) = (slot_table::dims_of(&sys.setup.prep), dims(&sys.shape));
        (a.0.max(b.0), a.1.max(b.1))
    }
    /// The claims that leave the inner verifier, as claims on Tab.
    pub fn claims<C: Ctx>(&self, c: &C, o: &super::Leaving<C::V>) -> Vec<Claim<C::V>> {
        let (sys, st, ty0) = (&self.sys, &self.st, self.ty0);
        let (z, u) = (c.zero(), c.one());
        [(
            slot_table::stack_point(&o.table, sys.setup.prep.circuit.log_words(), st, ty0, &z, &u),
            o.table.value.clone(),
        )]
        .into_iter()
        .chain(o.wires.iter().enumerate().map(|(k, (n, w))| {
            assert_eq!(*n, NAMES[k]);
            (stack_point(&sys.shape, k, w, st, ty0 + 2 + k, &z, &u), w.value.clone())
        }))
        .collect()
    }
    /// Verifies an inner proof on one message in a circuit, with the count s, SPARE plus the bitmap's weight, as
    /// a hint. It also returns the digest words and s as wires.
    #[cfg(not(feature = "module"))]
    pub(crate) fn verify_one_message<C: Ctx>(
        &self,
        c: &mut C,
        lanes: &[C::V],
        com: &[C::V],
        bits: &[C::V],
        proof: &[u64],
    ) -> OneMessage<C::V> {
        let count = crate::lattice::inner::digest::SPARE as u64
            + bits.iter().map(|w| c.valk(w).count_ones() as u64).sum::<u64>();
        let (o, digest_words, s) = crate::forms::inner::verify(&self.sys, c, lanes, com, bits, count, proof);
        (self.claims(c, &o), digest_words, s)
    }
    /// Verifies an inner proof whose slots each have a message of their own: the five claims on Tab, and the
    /// claim on the message table, whose value mv gives as a hint.
    pub fn verify_each<C: Ctx>(
        &self,
        c: &mut C,
        digest: &[C::V],
        com: &[C::V],
        bits: &[C::V],
        proof: &[u64],
        mv: impl FnOnce(&[E], &[E]) -> E,
    ) -> (Vec<Claim<C::V>>, crate::forms::boolean_half::MessageClaim<C::V>) {
        let count = crate::lattice::inner::digest::SPARE as u64
            + bits.iter().map(|w| c.valk(w).count_ones() as u64).sum::<u64>();
        let (o, message) =
            crate::forms::inner::verify_each(&self.sys, c, digest, com, bits, count, proof, mv);
        (self.claims(c, &o), message)
    }
    /// The words hashed before com in a shard's descriptor.
    pub fn prefix(&self) -> Vec<u64> {
        [self.sys.p.log_keys as u64].into_iter().chain(self.sys.prefix()).collect()
    }
    /// The words of com.
    pub fn com_words(&self) -> usize {
        1 + (crate::outer::keccak::HW << self.sys.p.cap_log)
    }
    /// log2 of the keys of a shard.
    pub fn log_keys(&self) -> usize {
        self.sys.p.log_keys
    }
}
