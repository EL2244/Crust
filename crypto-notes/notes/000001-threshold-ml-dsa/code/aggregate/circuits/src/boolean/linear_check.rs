//! The linear check of the Boolean half (specs/aggregate-inner-proof.md, section 8). It reduces the linear
//! claims that the zerocheck leaves, and the links, to one claim on the bits of slot oracle O1. `Side` holds
//! the row weights of the closing rounds on the two sides of that section. The vector kernels below serve the
//! evaluation of the slot circuit's matrix and the provers.
use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::keccak::PI_SRC;
use crate::boolean::keccak::RHO;
use crate::boolean::simd::*;
use crate::det::HashMap;
use aggregate_simd::isa::*;

/// The linear claims that the zerocheck leaves, at the slot point `rho_out` (the spec's `zo`).
#[derive(Clone, Debug)]
pub struct LinearInput {
    /// The step point `rt` of side 0.
    pub r_t: Vec<E>,
    /// The plane weights `zk` of side 0, one for each plane `y`.
    pub kappa: Vec<E>,
    /// A challenge that the zerocheck leaves.
    pub rho: E,
    /// The slot point `zo`.
    pub rho_out: Vec<E>,
    /// The step point `zt` of side 1.
    pub rho_t: Vec<E>,
    /// The plane point `zy` of side 1.
    pub rho_y: Vec<E>,
    /// The sample of slot oracle O1, carried to `rho_out`, if there is one.
    pub ood: Option<Ood>,
}
/// The sample of slot oracle O1 at the slot point, on words read as elements of K.
#[derive(Clone, Debug)]
pub struct Ood {
    /// The word point of the sample (the spec's `p1w`).
    pub p_j: Vec<E>,
}
/// A link: the claim that a weighted sum of bits of slot oracle O1 equals `value`.
/// The sum runs over slots `i`, words `j` and bits `s` of `eq(tau, i) m(j, s) bit_s(z[base + j][i])`.
/// Here `z[w][i]` is word `w` of slot `i`, and `m` is the link's fixed weight on words and bits.
/// The transcript absorbs the base, the count of word coordinates, the value and the slot point.
#[derive(Clone, Debug)]
pub struct Link {
    /// The slot point of the link.
    pub tau: Vec<E>,
    /// The first word of the link, a multiple of `2^log_len`.
    pub base: usize,
    /// The count of word coordinates.
    pub log_len: usize,
    /// The claimed value.
    pub value: E,
}
/// The claim `v` on the bits of slot oracle O1 at the point (`zo`, `pj`, `ps`).
#[derive(Clone, Debug, PartialEq)]
pub struct EvalClaim {
    /// The slot point `zo`.
    pub out: Vec<E>,
    /// The bit point `ps`.
    pub p_s: Vec<E>,
    /// The word point `pj`.
    pub p_j: Vec<E>,
    /// The claimed value.
    pub value: E,
}

/// The row weights of one side of the closing rounds: side 0 is the part weighted by `a_4`, side 1 the rest.
pub struct Side {
    /// The weight of each step `t`: `eq(rt, t)` on side 0 and `eq(zt, t)` on side 1.
    pub eq_t: Vec<E>,
    /// The weight of each plane `y`: `zk` on side 0 and `eq(zy, y)` on side 1.
    eq_y: Vec<E>,
    /// The weight of lane `i`: `a_4 wb0` on side 0 and `wb1` on side 1.
    pub wb: [E; 25],
    /// The weight of output lane `i`: `a_4 wo` on side 0 and zero on side 1.
    pub wo: [E; 25],
    /// The weights of `c1`, `c2` on side 0 (`a_4`, `ax a_4`) or of `a1`, `b1`, `a2`, `b2` on side 1.
    pub r#gen: [E; 4],
}
/// Builds the weights of both sides from the linear check's challenges `al`, which are `a_0` to `a_5`.
pub fn sides(c: &Circuit, inp: &LinearInput, al: &[E; 6]) -> [Side; 2] {
    let f = E::from_f8;
    let (g, d) = (GAMMA.map(f), DELTA.map(f));
    assert!(inp.r_t.len() == c.tl && inp.rho_t.len() == c.tl && c.gen_rows.len() <= 16 << c.tl);
    let (t0, y0, t1, y1) =
        (eq_table(&inp.r_t), inp.kappa.clone(), eq_table(&inp.rho_t), eq_table(&inp.rho_y));
    let lin: [E; 5] = crate::boolean::arr::from_fn(|x| {
        al[4] * (g[x] + g[(x + 3) % 5] + if x == 1 { d[1].sqr() } else { E::ZERO })
    });
    let quad =
        [(al[1] + al[3]) * d[0], (al[2] + al[3]) * d[1], (al[0] + al[2]) * d[2], al[1] * d[3], al[0] * d[4]];
    let a = f(ALPHA);
    [
        Side {
            wb: crate::boolean::arr::from_fn(|i| y0[i / 5] * lin[i % 5]),
            wo: crate::boolean::arr::from_fn(|i| y0[i / 5] * al[4] * g[i % 5]),
            r#gen: [al[4], al[4] * a, E::ZERO, E::ZERO],
            eq_t: t0,
            eq_y: y0,
        },
        Side {
            wb: crate::boolean::arr::from_fn(|i| y1[i / 5] * quad[i % 5]),
            wo: [E::ZERO; 25],
            r#gen: [al[0], al[1], al[2] * a, al[3]],
            eq_t: t1,
            eq_y: y1,
        },
    ]
}
impl Side {
    /// Returns the expressions of generic row `g` that side `k` weighs, each with its weight.
    pub fn exprs<'a>(&self, k: usize, g: &'a GenRow) -> [Option<(&'a WordExpr, E)>; 4] {
        if k == 0 {
            [Some((&g.c1, self.r#gen[0])), Some((&g.c2, self.r#gen[1])), None, None]
        } else {
            [(&g.a1, self.r#gen[0]), (&g.b1, self.r#gen[1]), (&g.a2, self.r#gen[2]), (&g.b2, self.r#gen[3])]
                .map(Some)
        }
    }
    /// Returns the weight of generic row `g`: `eq_y` at `16 + g mod 16` times `eq_t` at `g / 16`.
    pub fn row(&self, g: usize) -> E {
        self.eq_y[16 + g % 16] * self.eq_t[g / 16]
    }
}
impl Side {
    /// Carries the lane weights `wb` back through pi, rho and theta, with bit weights from `lag`.
    /// It returns 64 bit weights for each of the 25 lanes.
    pub fn pull_back8(&self, lag: &Twice) -> Vec<Word> {
        let mut u = vec![[E8::zero(); 8]; 25];
        for i in 0..25 {
            let (l, w) = (PI_SRC[i], E8::splat(self.wb[i]));
            u[l] = crate::boolean::arr::from_fn(|g| lag.masked(8 * g + RHO[l] as usize, 255).mul(w));
        }
        let col: Vec<Twice> = (0..5)
            .map(|x| {
                Twice::from_word(&crate::boolean::arr::from_fn(|g| {
                    (0..5).fold(E8::zero(), |a, y| a.add(u[x + 5 * y][g]))
                }))
            })
            .collect();
        for l in 0..25 {
            let x = l % 5;
            for g in 0..8 {
                u[l][g] = u[l][g]
                    .add(col[(x + 1) % 5].masked(8 * g, 255))
                    .add(col[(x + 4) % 5].masked(8 * g + 1, 255));
            }
        }
        u
    }
}
/// Sums the weights of the set bits of a word by tables of bytes.
pub struct BitSum(Vec<E>);
impl BitSum {
    /// Builds the tables from 64 weights.
    pub fn new(w: &[E]) -> Self {
        let mut t = vec![E::ZERO; 2048];
        for b in 0..8 {
            for x in 1..256usize {
                t[256 * b + x] = t[256 * b + (x & (x - 1))] + w[8 * b + x.trailing_zeros() as usize];
            }
        }
        Self(t)
    }
    /// Returns the sum of the weights of the set bits of `x`.
    pub fn get(&self, x: u64) -> E {
        (0..8).map(|b| self.0[256 * b + ((x >> (8 * b)) & 255) as usize]).sum()
    }
}
/// Sums the 64 values of a `Word` over the set bits of a mask by masked vector XORs.
pub struct Subset<'a>(pub &'a Word);
impl Subset<'_> {
    /// Returns the sum of the values at the set bits of `mask`.
    #[inline(always)]
    pub fn get(&self, mask: u64) -> E {
        let mut a = [zero(); ED];
        for g in 0..8 {
            for l in 0..ED {
                a[l] = _mm512_mask_xor_epi64(a[l], (mask >> (8 * g)) as u8, a[l], self.0[g].0[l]);
            }
        }
        E(a.map(|v| {
            let x = _mm256_xor_si256(_mm512_castsi512_si256(v), _mm512_extracti64x4_epi64::<1>(v));
            let x = _mm_xor_si128(_mm256_castsi256_si128(x), _mm256_extracti128_si256::<1>(x));
            (_mm_cvtsi128_si64(x) ^ _mm_extract_epi64::<1>(x)) as u64
        }))
    }
}
mod plan;
pub use plan::*;

/// 64 values of E as eight `E8` blocks: value `8 g + i` is lane `i` of block `g`.
pub type Word = [E8; 8];
/// Loads eight values of E into one `E8`.
#[inline(always)]
pub fn load_aos(e: &[E]) -> E8 {
    E8::load_aos(e)
}
/// Loads 64 values of E into a `Word`.
pub fn word_soa(w: &[E]) -> Word {
    crate::boolean::arr::from_fn(|g| load_aos(&w[8 * g..8 * g + 8]))
}
/// 64 weights stored twice for each limb, so that a rotation is an unaligned load.
pub struct Twice([[u64; 128]; ED]);
impl Twice {
    /// Builds the two copies from a `Word`.
    pub fn from_word(w: &Word) -> Self {
        let mut t = Self([[0; 128]; ED]);
        for l in 0..ED {
            for g in 0..8 {
                // SAFETY: t.0[l] has 128 words and g < 8, so both stores of eight words stay inside it.
                unsafe {
                    store(t.0[l].as_mut_ptr().add(8 * g), w[g].0[l]);
                    store(t.0[l].as_mut_ptr().add(64 + 8 * g), w[g].0[l]);
                }
            }
        }
        t
    }
    /// Builds the two copies from 64 values.
    pub fn new(w: &[E; 64]) -> Self {
        Self(crate::boolean::arr::from_fn(|l| crate::boolean::arr::from_fn(|s| w[s & 63].0[l])))
    }
    /// Returns the eight weights from `at` of each limb, reading zero outside the mask `k`. For
    /// `at = 8 g + r` these are weights `8 g + r` to `8 g + r + 7`, modulo 64. Panics if `at` exceeds 120.
    #[inline(always)]
    pub fn masked(&self, at: usize, k: u8) -> E8 {
        assert!(at <= 120);
        // SAFETY: each self.0[l] has 128 words and at <= 120 is asserted, so the eight words from at lie
        // inside it.
        E8(crate::boolean::arr::from_fn(|l| unsafe {
            _mm512_maskz_loadu_epi64(k, self.0[l].as_ptr().add(at) as *const i64)
        }))
    }
}
/// An unreduced sum of products over all lanes, where even and odd products share an accumulator.
#[derive(Clone, Copy)]
pub struct Dot([V; KARA]);
impl Default for Dot {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}
impl Dot {
    /// Returns an empty sum.
    #[inline(always)]
    pub fn new() -> Self {
        Self([zero(); KARA])
    }
    /// Adds the products of `x` and `y`, lane by lane.
    #[inline(always)]
    pub fn add(&mut self, x: &[V; KARA], y: &[V; KARA]) {
        for i in 0..KARA {
            self.0[i] = xor3(
                self.0[i],
                _mm512_clmulepi64_epi128::<0x00>(x[i], y[i]),
                _mm512_clmulepi64_epi128::<0x11>(x[i], y[i]),
            );
        }
    }
    /// Reduces the sum and adds its lanes into one element.
    pub fn sum(self) -> E {
        Acc8(crate::boolean::arr::from_fn(|i| if i & 1 == 0 { self.0[i >> 1] } else { zero() }))
            .reduce()
            .hsum()
    }
}
pub mod closing;
/// Evaluates the extension of an explicit weight table, index `64 j + s`, at (`p_s`, `p_j`), for small links.
pub fn eval_table(m: &[E], p_s: &[E], p_j: &[E]) -> E {
    let (a, b) = (eq_table(p_s), eq_table(p_j));
    m.chunks(64)
        .zip(b)
        .map(|(r, w)| {
            let mut t = EAcc::default();
            for s in 0..64 {
                t.add_prod(r[s], a[s]);
            }
            t.reduce() * w
        })
        .sum()
}
