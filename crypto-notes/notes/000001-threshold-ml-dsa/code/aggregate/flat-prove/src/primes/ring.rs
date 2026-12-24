//! The prover's rounds over F on the slot bits, moraine-flat.md, section 5, step 3.
//! They run on number-theoretic transforms, where the ring products are products of entries.
//! Their end gives the sums of step 4, and for the registered form the signers' rows on which
//! moraine-flat-registered.md, section 3, step 5 runs its rounds over F.
use super::f8;
use super::f8::F8;
use super::f8::F8s;
use super::f8::Mat;
use super::lanes::lanes32;
use super::lanes::narrow;
use super::planes::Map;
use crate::SlotOracle;
use engine::boolean::arr::from_fn;
use engine::boolean::simd::Buf;
use engine::boolean::simd::transpose8x8_q;
use engine::lattice::fq as vq;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::fq::Q;
#[cfg(not(feature = "gf192"))]
use flat_verify::keys::Key;
use flat_verify::keys::ROWS;
#[cfg(not(feature = "gf192"))]
use flat_verify::keys::value_of_row;
use flat_verify::mldsa::K;
use flat_verify::mldsa::L;
use flat_verify::mldsa::N;
use flat_verify::mldsa::Poly;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
use flat_verify::mldsa::ball::sample_in_ball;
use flat_verify::pins::Form;
use flat_verify::pins::Pin;
use flat_verify::planes;
use flat_verify::planes::Part;
use flat_verify::planes::U_OFFSET;
use flat_verify::planes::Z_OFFSET;
use flat_verify::primes::W1_STEP;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
use flat_verify::primes::decode_w1;
#[cfg(not(feature = "gf192"))]
use flat_verify::statement::Statement;
use rayon::prelude::*;
use vq::V;

/// The factors of a ring row: z_0 to z_4 and c.
const FACTORS: usize = L + 1;
/// The groups of eight coefficients in a polynomial.
const EIGHTS: usize = N / 8;

/// Groups a table of F in eights, one lane for each element.
fn eights(v: &[F]) -> Vec<F8> {
    v.chunks(8).map(|c| F8(from_fn(|t| lanes32(from_fn(|l| c[l].0[t]))))).collect()
}
/// Coefficients 8 b to 8 b + 7 of p.
#[inline(always)]
fn eight(p: &Poly, b: usize) -> V {
    lanes32(p.as_chunks().0[b])
}
/// a - b mod q, for a and b below q.
#[inline(always)]
fn sub(a: V, b: V) -> V {
    vq::csub(vq::vsub(vq::vadd(a, vq::sp(Q as u64)), b))
}

/// A slot's polynomials mod q: the factors, the rows' right sides, and the factors' transforms.
/// Only the right sides use the last place: it holds the nibbles of tr in the registered form, and no other form
/// reads it.
type Slot = [[Poly; FACTORS + 1]; 3];
// The right sides share the length of the factors' places, so K must equal FACTORS.
const _: () = assert!(K == FACTORS);
/// A signer's rows in the order of the registered form: the entries of A-hat, minus the transforms of 2^13 t1,
/// and in that form the transform of the nibbles of tr.
pub type Rows = [Poly; ROWS];
/// What the slot rounds read of the signers and of the slot oracle (C1).
pub struct Inputs {
    /// The form of the proof.
    form: Form,
    /// Whether the rows of tr take part.
    nibbles: bool,
    /// The rows of each signer.
    keys: Buf<Rows>,
    /// The polynomials of each slot in use.
    slots: Buf<Slot>,
}
impl Inputs {
    /// Gathers the inputs of the whole and half forms from the statement and the slot oracle (C1).
    #[cfg(not(feature = "gf192"))]
    pub fn flat(st: &Statement, c1: &SlotOracle) -> Self {
        let (form, s) = (st.pin.form, st.count());
        let parts = planes::over_f(form);
        #[cfg(feature = "gf128")]
        let clear = None;
        #[cfg(not(feature = "gf128"))]
        let values = |j: usize| {
            let c = st.challenges.get(j).map_or(Some([0; N]), sample_in_ball);
            (c.expect("SampleInBall stays within its bound"), st.w1.get(j).map_or([[0; N]; K], decode_w1))
        };
        // The half form holds c and w1 in the clear; the whole form reads c and 32 w - 1 from the planes.
        #[cfg(not(feature = "gf128"))]
        let clear = (form == Form::Half).then_some(&values as Clear);
        Self { form, nibbles: false, keys: rows(&st.signers()), slots: slots(st.pin, s, &parts, c1, clear) }
    }
    /// Gathers the inputs of the registered form, where keys holds the rows of each signer.
    #[cfg(not(feature = "gf128"))]
    pub fn registered(pin: &Pin, keys: Buf<Rows>, c1: &SlotOracle) -> Self {
        Self {
            form: pin.form,
            nibbles: true,
            slots: slots(pin, keys.len(), &planes::registered_over_f(), c1, None),
            keys,
        }
    }
}
/// In the half form, c and w1 of a slot.
type Clear<'a> = &'a (dyn Fn(usize) -> (Poly, [Poly; K]) + Sync);
/// Reads the slots in use from their planes. The offsets and the values in the clear count for signers only.
/// The right side of a row is w in the half form and 32 w in the whole form.
fn slots(pin: &Pin, s: usize, parts: &[Part], c1: &SlotOracle, clear: Option<Clear>) -> Buf<Slot> {
    let map = Map::new(parts);
    let scratch = || vec![[vq::vz(); 8]; EIGHTS * (FACTORS + K + 1)];
    let mut out = Buf::<Slot>::pooled(pin.slots(s));
    out.par_chunks_mut(8).enumerate().for_each_init(scratch, |values, (g, group)| {
        map.read(c1.block(), pin.n, g, values.as_flattened_mut(), |m, u| N * m + u);
        values.iter_mut().for_each(|x| *x = transpose8x8_q(*x));
        for (l, [factors, sides, transforms]) in group.iter_mut().enumerate() {
            let (j, set) = (8 * g + l, (8 * g + l < s) as u32);
            // Each segment and each added term is at most q, so one conditional subtraction reduces their sum.
            let segment = |m: usize, add: u32, out: &mut Poly| {
                for (out, x) in out.as_chunks_mut::<8>().0.iter_mut().zip(&values[EIGHTS * m..]) {
                    *out = narrow(vq::csub(vq::vadd(x[l], vq::sp(add.into()))))
                }
            };
            // Adding q minus the offset removes the offset 524,091 of z.
            for (m, z) in factors[..L].iter_mut().enumerate() {
                segment(m, set * (Q - Z_OFFSET), z)
            }
            match clear {
                None => {
                    segment(L, 0, &mut factors[L]);
                    // Adding 1 to y_k = 32 w_k - 1 gives 32 w_k; the nibbles of tr take nothing.
                    for (k, y) in sides.iter_mut().enumerate() {
                        segment(FACTORS + k, set * (k < K) as u32, y)
                    }
                }
                Some(clear) => {
                    let w1;
                    (factors[L], w1) = clear(j);
                    // w is r plus 523,776 w1, once the offset 523,777 of r is removed.
                    for (k, w) in sides[..K].iter_mut().enumerate() {
                        segment(L + k, set * (Q - U_OFFSET), w);
                        w.iter_mut().zip(w1[k]).for_each(|(w, high)| *w = fq::addq(*w, W1_STEP * high))
                    }
                }
            }
            for (p, out) in factors[..FACTORS].iter().zip(transforms) {
                vq::ntt(p, 0, out)
            }
        }
    });
    out
}
/// The rows of held keys, all but the last one, which holds tr and serves the registered form alone.
#[cfg(not(feature = "gf192"))]
fn rows(keys: &[&Key]) -> Buf<Rows> {
    let mut out = Buf::<Rows>::pooled(keys.len());
    out.par_iter_mut().zip(keys).for_each(|(rows, key)| {
        for (c, p) in rows[..ROWS - 1].iter_mut().enumerate() {
            let (m, k) = value_of_row(c);
            *p = if m < L { key.row(k, m) } else { key.row(k, L).map(|x| fq::subq(0, x)) }
        }
    });
    out
}

/// Entries in a slot's table: eight points of one factor each.
const ENTRIES: usize = FACTORS * EIGHTS;
/// The prover's side of the rounds over F on the slot bits.
pub struct SlotRounds {
    /// The form of the proof.
    form: Form,
    /// Whether the rows of tr take part.
    nibbles: bool,
    /// The rows of each signer.
    keys: Buf<Rows>,
    /// The polynomials of each slot in use.
    slots: Buf<Slot>,
    /// The coordinates of tf that are not yet bound; the last one belongs to the open round.
    batch: Vec<F>,
    /// The table of eq(rho, .), in groups of eight.
    transform: Vec<F8>,
    /// For each remaining slot, the value of its batched rows.
    values: Vec<F>,
    /// For each pair of the open round, the product of the differences.
    steps: Vec<F>,
    /// After the first fold: for each remaining slot, its entries (key side, factor times eq(rho, .)).
    tables: Option<Buf<[[F8s; 2]; ENTRIES]>>,
}
impl SlotRounds {
    /// Opens the first slot round, with tf as batch and rho as the point of the transform.
    pub fn new(inputs: Inputs, batch: Vec<F>, transform: &[F]) -> Self {
        let Inputs { form, nibbles, keys, slots } = inputs;
        // The rows of an honest slot vanish, so every value starts at zero. The row of tr has one factor that
        // depends on the slot, so it adds nothing to the products of differences.
        let values = vec![F::ZERO; slots.len()];
        let transform = eights(&fq::eq_table(transform));
        let mut r =
            Self { form, nibbles, keys, slots, batch, transform, values, steps: Vec::new(), tables: None };
        r.steps = (0..r.pairs()).into_par_iter().map(|j| r.first_step(j)).collect();
        r
    }
    /// The distance between the two slots of a pair in the open round.
    fn half(&self) -> usize {
        1 << (self.batch.len() - 1)
    }
    /// The count of pairs in the open round whose lower slot remains.
    fn pairs(&self) -> usize {
        self.half().min(self.values.len())
    }
    /// Column m of slot j's key at eight points, by rows. It is zero without a key.
    #[inline(always)]
    fn key(&self, j: usize, m: usize, b: usize) -> [V; K] {
        let (first, step) = if m < L { (m, L) } else { (K * L, 1) };
        self.keys.get(j).map_or([vq::vz(); K], |key| from_fn(|k| eight(&key[first + step * k], b)))
    }
    /// The transform of factor m of slot j at eight points. It is zero past the slots in use.
    #[inline(always)]
    fn factor(&self, j: usize, m: usize, b: usize) -> V {
        self.slots.get(j).map_or(vq::vz(), |s| eight(&s[2][m], b))
    }
    /// The product of the differences of pair j in the first round, summed under eq(rho, .).
    fn first_step(&self, j: usize) -> F {
        let (mut sum, top) = (F8::zero(), j + self.half());
        for (b, weight) in self.transform.iter().enumerate() {
            let mut rows = F8::zero();
            for m in 0..FACTORS {
                let (low, high) = (self.key(j, m, b), self.key(top, m, b));
                let step = sub(self.factor(top, m, b), self.factor(j, m, b));
                for k in 0..K {
                    rows.0[k] = vq::mac(rows.0[k], sub(high[k], low[k]), step)
                }
            }
            sum.add_prod(*weight, rows.red52().canon())
        }
        sum.hsum()
    }
    /// Folds pair j at the challenge x into its first table. The key side joins the rows as one element of F,
    /// row k at X^k, and weights holds eq(rho, .) times x.
    fn first_fold(&self, j: usize, x: &Mat, weights: &[F8], out: &mut [[F8s; 2]; ENTRIES]) {
        let top = j + self.half();
        for (i, out) in out.iter_mut().enumerate() {
            let (m, b) = (i / EIGHTS, i % EIGHTS);
            let (low, high) = (self.key(j, m, b), self.key(top, m, b));
            let mut key = F8(from_fn(|t| low.get(t).copied().unwrap_or(vq::vz())));
            for k in 0..K {
                let step = sub(high[k], low[k]);
                for t in 0..fq::DEGREE {
                    key.0[t] = vq::mac(key.0[t], step, vq::sp(x.0[fq::DEGREE - 1 + t - k]))
                }
            }
            let low = self.factor(j, m, b);
            let step = sub(self.factor(top, m, b), low);
            let value =
                |t: usize| vq::mac(vq::mac(vq::vz(), self.transform[b].0[t], low), weights[b].0[t], step);
            key.red52().canon().store(&mut out[0]);
            F8(from_fn(value)).red52().canon().store(&mut out[1])
        }
    }
    /// The differences of slot j's tables and its partner's at entry i, below 2 q, with slot j's own values.
    #[inline(always)]
    fn differences(low: &[F8s; 2], top: Option<&[F8s; 2]>) -> [[F8; 2]; 2] {
        from_fn(|side| {
            let low = F8::load(&low[side]);
            [low, top.map_or(F8::zero(), |t| F8::load(&t[side])).sub_k(low, 1)]
        })
    }
    /// The product of the differences of pair j, in a round after the first.
    fn step(&self, j: usize) -> F {
        let tables = &self.tables.as_ref().expect("the first fold has run")[..self.values.len()];
        let (mut sum, top) = (F8::zero(), tables.get(j + self.half()));
        for (i, low) in tables[j].iter().enumerate() {
            let [key, factor] = Self::differences(low, top.map(|t| &t[i]));
            sum.add_prod(key[1].canon(), factor[1].canon())
        }
        sum.hsum()
    }
    /// The first-degree coefficient of pair j.
    fn slope(&self, j: usize) -> F {
        self.values.get(j + self.half()).map_or(F::ZERO, |v| *v) - self.values[j] - self.steps[j]
    }
    /// The message (m1, m2) of the open round.
    pub fn message(&self) -> [F; 2] {
        let weights = fq::eq_table(&self.batch[..self.batch.len() - 1]);
        let pairs = || weights.iter().take(self.pairs()).enumerate();
        [pairs().map(|(j, w)| *w * self.slope(j)).sum(), pairs().map(|(j, w)| *w * self.steps[j]).sum()]
    }
    /// Binds the top slot bit to x, and opens the next round if a slot bit is left.
    pub fn bind(&mut self, x: F) {
        let (matrix, pairs) = (Mat::new(x), self.pairs());
        if let Some(tables) = &mut self.tables {
            let (low, top) = tables[..self.values.len()].split_at_mut(pairs);
            low.par_iter_mut().enumerate().for_each(|(j, table)| {
                for (i, low) in table.iter_mut().enumerate() {
                    let sides = Self::differences(low, top.get(j).map(|t| &t[i]));
                    for (out, [mut value, step]) in low.iter_mut().zip(sides) {
                        value.add_mat(step, &matrix);
                        value.red52().canon().store(out)
                    }
                }
            })
        } else {
            let weights: Vec<F8> = self.transform.iter().map(|w| w.mul_mat(&matrix).canon()).collect();
            let mut tables = Buf::pooled(pairs);
            tables.par_iter_mut().enumerate().for_each(|(j, out)| self.first_fold(j, &matrix, &weights, out));
            self.tables = Some(tables)
        }
        let value = |j| self.values[j] + x * (self.slope(j) + x * self.steps[j]);
        self.values = (0..self.pairs()).map(value).collect();
        self.batch.pop();
        if !self.batch.is_empty() {
            self.steps = (0..self.pairs()).into_par_iter().map(|j| self.step(j)).collect()
        }
    }
    /// After the last slot round, at the slot point: the pairs (weight, polynomial) over the coefficients for the
    /// factors, the right sides and, with the rows of tr, for those. The second result holds, in the registered
    /// form, the signers' rows: one table over the transform's points for each factor and one for tr.
    pub fn tables(self, point: &[F]) -> (Vec<[Vec<F>; 2]>, Vec<Vec<F>>) {
        const INVERSE_32: u32 = fq::powq(32, Q as u64 - 2);
        let (at, last) = (fq::eq_table(point), &self.tables.expect("the slot rounds have run")[0]);
        // In the whole form the right sides hold 32 w, so their weight takes a factor 1/32.
        let scale = if self.form == Form::Whole { INVERSE_32 } else { 1 };
        let add = |mut sums: Vec<F8>, (j, (slot, e)): (usize, (&Slot, &F))| {
            let rows = slot[0][..FACTORS].iter().enumerate();
            let w = slot[1][..K].iter().enumerate();
            let w = w.map(|(k, p)| (FACTORS, p, e.scale(scale).times_power_of_x(k)));
            let nibbles = (FACTORS, &slot[1][K], e.times_power_of_x(K));
            let row = self.keys.get(j).map(|key| (FACTORS + 1, &key[ROWS - 1], *e));
            let tr = [Some(nibbles), row].map(|x| x.filter(|_| self.nibbles));
            let rows = rows.map(|(m, p)| (m, p, *e));
            for (m, p, weight) in rows.chain(w).chain(tr.into_iter().flatten()) {
                let weight = f8::wide(weight);
                for (b, sum) in sums[EIGHTS * m..][..EIGHTS].iter_mut().enumerate() {
                    sum.add_base(eight(p, b), &weight)
                }
            }
            sums
        };
        // Each of at most 2^14 slots adds seven products below 2^46 to a sum, which stays below 2^63.
        let zero = || vec![F8::zero(); (FACTORS + 2) * EIGHTS];
        let join = |a: Vec<F8>, b: Vec<F8>| a.into_iter().zip(b).map(|(a, b)| a.add(b)).collect();
        let slots = self.slots.par_iter().zip(&at).enumerate();
        let sums = slots.fold(zero, add).reduce(zero, join);
        let scalars = |v: &mut dyn Iterator<Item = F8>| -> Vec<F> { v.flat_map(|x| x.to_array()).collect() };
        let sum = |m: usize, b: usize| sums[EIGHTS * m + b].red64().canon();
        // The weight of table m at eight points, before eq(rho, .). The right sides enter each row with -1.
        let key = |m: usize, b: usize| match last.get(EIGHTS * m + b) {
            Some(t) => F8::load(&t[0]),
            None if m == FACTORS => F8::splat(F::base(Q - 1)),
            None => sum(m, b),
        };
        let table = |m: usize| {
            let weight = |(b, w): (usize, &F8)| w.mul(key(m, b)).canon();
            let on_points = scalars(&mut self.transform.iter().enumerate().map(weight));
            // The row of tr meets the polynomial 1, at the power X^6.
            let one = |u: usize| if u == 0 { F::power_of_x(K) } else { F::ZERO };
            let values = if m <= FACTORS {
                scalars(&mut (0..EIGHTS).map(|b| sum(m, b)))
            } else {
                (0..N).map(one).collect()
            };
            [transposed(&on_points), values]
        };
        let count = FACTORS + 1 + self.nibbles as usize;
        let keys = (0..count).filter(|m| self.nibbles && *m != FACTORS);
        (
            (0..count).into_par_iter().map(table).collect(),
            keys.map(|m| scalars(&mut (0..EIGHTS).map(|b| key(m, b)))).collect(),
        )
    }
}
/// Entry u is the sum over i of v`[i]` zeta_i^u: the inverse transform times 256, with x replaced by 1/x.
fn transposed(v: &[F]) -> Vec<F> {
    let columns: [Poly; fq::DEGREE] = from_fn(|t| {
        let mut out = [0; N];
        vq::intt(&from_fn(|i| v[i].0[t]), N as u32, 0, &mut out);
        out
    });
    let entry = |u: usize| F(columns.each_ref().map(|c| if u == 0 { c[0] } else { fq::subq(0, c[N - u]) }));
    (0..N).map(entry).collect()
}

#[cfg(test)]
mod tests;
