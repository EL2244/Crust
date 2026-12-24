//! The constraints under their weights, and the check of polynomials of degree 4 over K.
use super::Statement;
use super::values::{DIM, NORM, ROWS, Range, TESTED, at, range, ranges, residue, whole};
use crate::field::K;
use crate::pairs::draw_p;
use glaze::ring;
use glaze::tables::{HIGH, LOW};
use mldsa::keccak::Stream;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// The numbers of the constraints after those on limbs.
pub mod rule {
    /// The ten bits.
    pub const BITS: usize = 0;
    /// beta.
    pub const BETA: usize = 10;
    /// The sign.
    pub const SIGN: usize = 11;
    /// The three products.
    pub const JOINS: usize = 12;
    /// top.
    pub const TOP: usize = 15;
    /// The lower end.
    pub const LOW: usize = 16;
    /// The upper end.
    pub const HIGH: usize = 17;
    /// The norm of the direction.
    pub const NORM: usize = 18;
    /// The norm of kappa.
    pub const KAPPA: usize = 19;
    /// The pad.
    pub const PAD: usize = 20;
    /// The first cut.
    pub const FIRST: usize = 21;
    /// The second cut.
    pub const SECOND: usize = 22;
    /// The score.
    pub const SCORE: usize = 23;
    /// The link (4).
    pub const LINK: usize = 24;
    /// The test (59).
    pub const TEST: usize = 28;
    /// The count.
    pub const END: usize = TEST + super::ROWS;
}

/// Coefficient i of a product, where X^5 is 2.
fn folded(s: &[u128; 10], i: usize) -> Fp {
    Fp::reduce_sum(s[i].wrapping_add(s[i + 5] << 1))
}

/// The sum of a_i b_i, for up to 2^20 terms.
fn dot(a: &[K], b: &[K]) -> K {
    let mut s = [0u128; 10];
    for x in 0..a.len() {
        for i in 0..5 {
            for j in 0..5 {
                s[i + j] = s[i + j].wrapping_add(a[x].0[i].times(b[x].0[j]));
            }
        }
    }
    K([folded(&s, 0), folded(&s, 1), folded(&s, 2), folded(&s, 3), folded(&s, 4)])
}

/// The product, written as a call where sums nest.
fn mul(a: K, b: K) -> K {
    a * b
}

fn times(a: K, x: i64) -> K {
    a.scale(Fp::from_i64(x))
}

/// M v for residues in three limbs of 15 bits. Each sum stays under 2^31, since a row is shorter than 2^10.
fn apply(m: &[i16], limbs: &[i16], t: usize) -> Fp {
    let (row, mut sums) = (&m[t * DIM..(t + 1) * DIM], [0i32; 3]);
    for l in 0..3 {
        let part = &limbs[l * DIM..(l + 1) * DIM];
        for i in 0..DIM {
            sums[l] = sums[l].wrapping_add((row[i] as i32).wrapping_mul(part[i] as i32));
        }
    }
    residue((sums[0] as i64).wrapping_add((sums[1] as i64) << 15).wrapping_add((sums[2] as i64) << 30))
}

/// The images of the values under the linear maps: kappa c (256), and both parts of the rotation on a (257 each).
pub struct Maps(Secret<Vec<K>>);

impl Maps {
    /// The images, on the first coordinates of the values.
    pub fn new(st: &Statement, split: &[Vec<i16>; 2], k: &[K], coordinates: usize) -> Maps {
        let mut out = Secret::new(vec![K::ZERO; 256 + 2 * DIM]);
        let (mut limbs, mut kappa) = (Zeroizing::new(vec![0i16; 3 * DIM]), Zeroizing::new([0i64; 128]));
        for c in 0..coordinates {
            for t in 0..128 {
                kappa[t] = k[at::KAPPA + t].0[c].value() as i64;
            }
            let kc = Zeroizing::new(ring::mul_sparse(&st.c, &whole(&kappa[..])));
            for t in 0..256 {
                out[t].0[c] = residue(kc[t]);
            }
            for x in 0..3 * DIM {
                limbs[x] = (k[at::A + x % DIM].0[c].value() >> (15 * (x / DIM)) & 0x7fff) as i16;
            }
            for x in 0..2 * DIM {
                out[256 + x].0[c] = apply(&split[x / DIM], &limbs, x % DIM);
            }
        }
        Maps(out)
    }
}

/// The coefficients on the products of five bits of the function with these values.
fn on_products(mut c: [K; 32]) -> [K; 32] {
    for i in 0..5 {
        for t in 0..32 {
            if t >> i & 1 == 1 {
                c[t] = c[t] - c[t ^ 1 << i];
            }
        }
    }
    c
}

/// What the weights and the statement fix.
pub struct Weights {
    ranges: Vec<Range>,
    limbs: Vec<K>,
    rules: Vec<K>,
    /// G^T times the weights of the test.
    turned: Vec<K>,
    /// The tables on j and on j', under their weights.
    tables: [[K; 32]; 2],
    /// The terms of degree 0 in the constraints of the link and of the test.
    constant: K,
}

/// The weights of all constraints in their order: five draws modulo P for each.
pub fn draw(s: &mut Stream, values: usize) -> Vec<K> {
    let mut out = vec![K::ZERO; values - at::LIMBS + rule::END];
    for x in 0..5 * out.len() {
        out[x / 5].0[x % 5] = draw_p(s);
    }
    out
}

/// Adds a multiple of a row.
fn add_row(sums: &mut [i64; TESTED], half: i32, row: &[i16]) {
    for i in 0..TESTED {
        sums[i] = sums[i].wrapping_add((half as i64).wrapping_mul(row[i] as i64));
    }
}

/// Both ends of a shell under their weights.
fn ends(rules: &[K], s: usize) -> K {
    times(rules[rule::HIGH], HIGH[s] as i64) - times(rules[rule::LOW], LOW[s] as i64)
}

/// x if bit i of h is set, and else d.
fn pick(h: usize, i: usize, x: K, d: K) -> K {
    if h >> i & 1 == 1 { x } else { d }
}

/// The first coordinates of base plus x times those of by.
fn moved(out: &mut [K], base: &[K], by: &[K], x: Fp) {
    for i in 0..out.len() {
        out[i].0[0] = base[i].0[0] + x * by[i].0[0];
    }
}

impl Weights {
    /// The weights chi on the statement, G and z.
    pub fn new(st: &Statement, mut chi: Vec<K>, g: &[i16], z: &[i64]) -> Weights {
        let rules = chi[chi.len() - rule::END..].to_vec();
        chi.truncate(chi.len() - rule::END);
        let (mut turned, mut constant) = (vec![K::ZERO; TESTED], K::ZERO);
        for c in 0..5 {
            let (mut low, mut high) = ([0i64; TESTED], [0i64; TESTED]);
            for j in 0..ROWS {
                let (x, row) = (rules[rule::TEST + j].0[c].value(), &g[j * TESTED..(j + 1) * TESTED]);
                add_row(&mut low, (x & 0x3f_ffff) as i32, row);
                add_row(&mut high, (x >> 22) as i32, row);
            }
            for i in 0..TESTED {
                turned[i].0[c] = residue(low[i].wrapping_add(high[i] << 22));
            }
        }
        for j in 0..4 {
            constant = constant - rules[rule::LINK + j].scale(Fp::reduce(st.link[j].to_u64()));
        }
        for j in 0..ROWS {
            constant = constant - times(rules[rule::TEST + j], z[j]);
        }
        let mut tables = [[K::ZERO; 32]; 2];
        for j in 0..32 {
            let s = (j + st.shifts[0] as usize) % 32;
            tables[0][j] = if s == 31 { -rules[rule::TOP] } else { ends(&rules, s) };
            tables[1][j] = ends(&rules, 31 + (j + st.shifts[1] as usize) % 32);
        }
        let tables = [on_products(tables[0]), on_products(tables[1])];
        Weights { ranges: ranges(&st.numbers), limbs: chi, rules, turned, tables, constant }
    }

    /// The value of a range, of degree 1.
    fn value(&self, r: usize, k: &[K], d: K) -> K {
        let (r, mut out) = (&self.ranges[r], times(d, self.ranges[r].least));
        for i in 0..r.weights.len() {
            out = out + times(k[r.first + i], r.weights[i]);
        }
        out
    }

    /// The two tables, of degree 4. The first reads the bits of j, and the second top and the bits of j'.
    fn lookups(&self, k: &[K], d: K) -> K {
        let (b, p) = (&k[at::BITS..at::E], &k[at::JOINS..at::RADIUS]);
        let pairs = Zeroizing::new([[d, b[0], b[1], p[0]], [d, b[5], b[6], p[1]], [d, b[7], b[8], p[2]]]);
        let mut parts = Zeroizing::new([[K::ZERO; 8]; 4]);
        for h in 0..8 {
            parts[0][h] = mul(mul(pick(h, 0, b[2], d), pick(h, 1, b[3], d)), pick(h, 2, b[4], d));
            parts[1][h] = dot(&self.tables[0][4 * h..4 * h + 4], &pairs[0]);
            parts[2][h] = mul(pairs[2][h % 4], pick(h, 2, b[9], d));
            parts[3][h] = dot(&self.tables[1][4 * h..4 * h + 4], &pairs[1]);
        }
        dot(&parts[0], &parts[1]) + mul(k[at::TOP], dot(&parts[2], &parts[3]))
    }

    /// The weighted sum of all constraints on the keys k, each filled up to degree 4 by powers of the digit d.
    fn weigh(&self, st: &Statement, k: &[K], maps: &[K], d: K) -> K {
        let (n, chi, d2, g) = (&st.numbers, &self.rules, mul(d, d), &k[at::ROOTS..at::TOP]);
        let mut terms = Zeroizing::new(vec![K::ZERO; self.limbs.len()]);
        let (three, two) = (times(d, 3), d2 + d2);
        for i in 0..terms.len() {
            let t = mul(k[at::LIMBS + i], k[at::LIMBS + i] - three);
            terms[i] = mul(t, t + two);
        }
        let mut four = dot(&self.limbs, &terms) + self.lookups(k, d);
        // The terms of degree 2, by constraint.
        let mut second = Zeroizing::new([K::ZERO; rule::SCORE]);
        for i in rule::BITS..rule::SIGN {
            let bit = if i < rule::BETA { k[at::BITS + i] } else { k[at::BETA] };
            second[i] = mul(bit, bit - d);
        }
        second[rule::SIGN] = mul(k[at::SIGN], k[at::SIGN]) - d2;
        for p in 0..3 {
            let b = at::BITS + [0, 5, 7][p];
            second[rule::JOINS + p] = mul(k[at::JOINS + p], d) - mul(k[b], k[b + 1]);
        }
        let (r, a, kappa) = (k[at::RADIUS], &k[..at::KAPPA], &k[at::KAPPA..at::BITS]);
        second[rule::TOP] = mul(k[at::TOP], d);
        second[rule::LOW] = mul(r - self.value(range::LOW, k, d), d);
        second[rule::HIGH] = -mul(r + self.value(range::HIGH, k, d), d) - mul(g[5], g[5]);
        second[rule::NORM] =
            dot(a, a) + dot(&g[..2], &g[..2]) + mul(self.value(range::GAP, k, d) - times(d, NORM * NORM), d);
        let (squares, top) = (dot(kappa, kappa), times(d, n.b * n.b / n.tau));
        let t = mul(top - self.value(range::KAPPA, k, d), d) - squares - squares + mul(kappa[0], kappa[0]);
        let t = t - dot(&g[2..5], &g[2..5]);
        four = four + mul(chi[rule::KAPPA], mul(t, t - times(d2, self.ranges[range::KAPPA].free)));
        let (u, one, other) = (&maps[..256], &maps[256..256 + DIM], &maps[256 + DIM..]);
        let x = self.value(range::X1, k, d);
        let pad = x + self.value(range::OTHER, k, d) + k[at::BETA];
        second[rule::PAD] = dot(u, u) + mul(pad, pad) + mul(x + x + k[at::BETA] - times(d, n.b * n.b), d);
        let (na, ea) = (self.value(range::NA, k, d), self.value(range::EA, k, d));
        let (nb, n0) = (self.value(range::NB, k, d), self.value(range::N0, k, d));
        second[rule::FIRST] = dot(u, one) + mul(pad, one[256]) - mul(times(na, 1 << 16) + ea, d);
        second[rule::SECOND] =
            dot(u, other) + mul(pad, other[256]) - mul(times(nb, 1 << 20) + n0 - times(ea, 16), d);
        let sent = d.scale(Fp::reduce(st.score.to_u64()) - Fp::from_i64(n.constant));
        let t = mul(r, times(na + nb, n.m0) + times(r, n.m1));
        let t = t + mul(sent - k[at::E] - self.value(range::SLACK, k, d), d);
        four = four + mul(chi[rule::SCORE], mul(t, t - times(d2, self.ranges[range::SLACK].free)));
        let mut first = dot(&chi[rule::TEST..], &k[at::Y..at::SIGN]) + mul(self.constant, d);
        for j in 0..4 {
            let lambda = Fp::reduce(st.lambda[j].to_u64());
            first = first + mul(chi[rule::LINK + j], k[at::MU + j] + k[at::E].scale(lambda));
        }
        let turned = dot(&k[..at::BITS], &self.turned) + dot(g, &self.turned[at::BITS..]);
        let all = dot(&second[..], chi) + mul(k[at::SIGN], turned) + mul(first, d);
        four + mul(all, d2)
    }

    /// U_0 to U_3, from the values with their images, the joined tags, and the tags and values of three masks. The sum
    /// is read at the digits 0, 1, -1 and 2, since a true witness leaves no term of degree 4.
    pub fn prove(
        &self,
        st: &Statement,
        split: &[Vec<i16>; 2],
        w: &[K],
        images: &Maps,
        tags: &[K],
        masks: &[[K; 3]; 2],
    ) -> Zeroizing<[K; 4]> {
        let (base, mut y) = (Maps::new(st, split, tags, 5), Zeroizing::new([K::ZERO; 4]));
        let (mut k, mut maps) = (Secret::new(tags.to_vec()), Secret::new(base.0.to_vec()));
        for p in 0..4 {
            let x = Fp::from_i64([0, 1, -1, 2][p]);
            moved(&mut k, tags, w, x);
            moved(&mut maps, &base.0, &images.0, x);
            y[p] = self.weigh(st, &k, &maps, K::of(x));
        }
        let half = Fp::from_i64(2).inv();
        let (even, odd) = ((y[1] + y[2]).scale(half) - y[0], (y[1] - y[2]).scale(half));
        let third = (y[3] - y[0] - times(even, 4) - odd - odd).scale(Fp::from_i64(6).inv());
        let (m, mu) = (&masks[0], &masks[1]);
        Zeroizing::new([y[0] + m[0], odd - third + m[1] + mu[0], even + m[2] + mu[1], third + mu[2]])
    }

    /// The U_0 that the verifier solves from its keys, its digit, the keys of the masks and U_1 to U_3.
    pub fn solve(
        &self,
        st: &Statement,
        split: &[Vec<i16>; 2],
        keys: &[K],
        d: K,
        masks: &[K; 3],
        sent: &[K],
    ) -> K {
        let maps = Maps::new(st, split, keys, 5);
        let rest = mul(mul(masks[2] - sent[1] - mul(sent[2], d), d) + masks[1] - sent[0], d);
        self.weigh(st, keys, &maps.0, d) + masks[0] + rest
    }
}

/// The three elements of K that 15 masks give, from their values as coordinates.
pub fn mask_values(values: &[Fp]) -> Zeroizing<[K; 3]> {
    let mut out = Zeroizing::new([K::ZERO; 3]);
    for x in 0..15 {
        out[x / 5].0[x % 5] = values[x];
    }
    out
}

/// The same on joined tags or keys: the sum of X^i times number i.
pub fn mask_keys(keys: &[K]) -> Zeroizing<[K; 3]> {
    let mut out = Zeroizing::new([K::ZERO; 3]);
    for x in 0..15 {
        let mut unit = K::ZERO;
        unit.0[x % 5] = Fp::ONE;
        out[x / 5] = out[x / 5] + mul(keys[x], unit);
    }
    out
}
