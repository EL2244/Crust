//! The quotient quot and the tables of the slot rounds (aggregate-inner-proof.md, section 5).

use super::*;
use mldsa::ring;

/// The digest's share of quot: sum_e o_e quot_e. A sum has a product below 2^55 for each element.
pub(super) fn digest_share<const M: u32>(quot: &[u32], o: &[G<M>]) -> Vec<F> {
    const { assert!(K + 1 + ELEMENTS <= 1 << 9) };
    let at = |u: usize| {
        let mut s = [0u64; DF];
        for (e, w) in o.iter().enumerate() {
            let x = quot[256 * e + u];
            for t in 0..DF {
                s[t] += x as u64 * w.0[t] as u64
            }
        }
        fv(G::<M>::from_ints(&s))
    };
    (0..256).map(at).collect()
}

/// The weights e[j] x for each value x, on eight lanes.
pub(super) fn scaled<const M: u32, const N: usize>(e: &[F8s], x: [G<M>; N]) -> Vec<[[Weight; N]; 8]> {
    let x = map(x, mat);
    let group = |e: &F8s| {
        let w: [[Weight; 8]; N] = from_fn(|i| weights(times::<M>(F8::load(e), &x[i])));
        from_fn(|l| from_fn(|i| w[i][l]))
    };
    e.par_iter().with_min_len(8).map(group).collect()
}
/// The ring's share of quot in half 0, where w[j][k] is eq(tf, j) wr_k. The products modulo Y^256 - 1 are
/// summed in the transform's domain, so that DF inverse transforms serve all slots.
pub(super) fn ring_share(inst: &Instance, w: &[[Weight; K + 1]]) -> Vec<F> {
    let twist: Poly = base_powers::<Q, 256>(invq(ZETA));
    let shoup = map(twist, |x| (((x as u64) << 32) / Q as u64) as u32);
    let transform = |f: Poly| {
        let high = |u: usize| ((f[u] as u64 * shoup[u] as u64) >> 32) as u32;
        // Shoup's product leaves a value below 2 q, which one step reduces.
        let mut g: Poly =
            from_fn(|u| ring::reduce_once(f[u].wrapping_mul(twist[u]).wrapping_sub(high(u).wrapping_mul(Q))));
        ring::ntt(&mut g);
        g
    };
    let zero = || vec![[F8::zero(); 2]; 32];
    let add = |mut sums: Vec<[F8; 2]>, (j, offset): (usize, &usize)| {
        let (key, sl, w) = (inst.key_table.key_at(*offset), &inst.slots[SPARE + j], &w[SPARE + j]);
        let z: [Poly; L + 1] = from_fn(|l| match sl.z.get(l) {
            Some(z) => transform(map(*z, lifted)),
            None => transform(map(sl.c, |x| lifted(x.wrapping_neg()))),
        });
        let next = (
            inst.key_table.key_at(*inst.signers.get(j + 1).unwrap_or(offset)),
            inst.slots.get(SPARE + j + 1).unwrap_or(sl),
        );
        for (b, [products, rest]) in sums.iter_mut().enumerate() {
            ahead(&*next.0.a_cyc, b);
            ahead(&next.0.t_cyc, b);
            ahead(&next.0.p[NP - 1], b);
            ahead(next.1, b);
            let z: [V; L + 1] = from_fn(|l| piece(&z[l], b));
            let mut s = *products;
            for k in 0..K {
                let mut p = mac(vz(), piece(&key.t_cyc[k], b), z[L]);
                for l in 0..L {
                    p = mac(p, piece(&key.a_cyc[k][l], b), z[l])
                }
                s.add_base(red52(p), &w[k])
            }
            *products = s;
            let at = |x: &Poly| lanes(&x.as_chunks().0[b]);
            let mut s = *rest;
            for k in 0..K {
                s.add_base(at(&sl.w[k]), &w[k])
            }
            s.add_base(vsub(vadd(at(&sl.tr), sp(2 * Q as u64)), at(&key.p[NP - 1])), &w[K]);
            *rest = s
        }
        sums
    };
    let join = |a: Vec<[F8; 2]>, b: Vec<[F8; 2]>| {
        a.iter().zip(b).map(|(a, b)| from_fn(|i| a[i].add(b[i]))).collect()
    };
    // A slot adds K products below 2^47 to the first sum, and K + 1 below 2^48 to the second, so 2^12 slots
    // stay below 2^63.
    let sums = inst.signers.par_iter().enumerate().fold(zero, add).reduce(zero, join);
    let sums: [Vec<F>; 2] =
        core::array::from_fn(|i| sums.iter().flat_map(|s| canon::<Q>(s[i]).to_array()).collect());
    let mut back: [Poly; DF] = from_fn(|t| from_fn(|u| sums[0][u].0[t]));
    ring::vector_intt(&mut back, DF);
    let (untwist, half) = (base_powers::<Q, 256>(ZETA), invq(2));
    // The quotient by Y^256 + 1 of a product lo + Y^256 hi is hi: half of the product modulo Y^256 - 1 less
    // the product modulo Y^256 + 1, which the slots hold as w and tr.
    let at = |u: usize| (G(from_fn(|t| back[t][u])) * untwist[u] - sums[1][u]) * half;
    (0..256).map(at).collect()
}

/// The columns of the tables of the slot rounds, at r. Both halves have A_0 to A_10 and dg_0 to dg_10. A
/// spare slot has no key, and its A_i holds the weight of dg_i in the digest's term, so that sum_i A_i dg_i
/// is that whole term. Half 0 also has the factors of g_j = sum_l a_l z_l + rest: a_0 to a_5, then z_0 to z_4
/// and c, then rest = wr_6 (TR - tr) - w; then e = eq(tf, j), and TR for its value at the end.
pub(super) const DIGEST_COLUMNS: usize = 2 * DIGITS;
/// The first column of a_0 to a_5.
pub(super) const TA: usize = DIGEST_COLUMNS;
/// The first column of z_0 to z_4 and c.
pub(super) const TZ: usize = TA + L + 1;
/// The column of rest.
const REST: usize = TZ + L + 1;
/// The column of e.
const TE: usize = REST + 1;
/// The column of TR.
pub(super) const TRK: usize = TE + 1;
/// The columns of half 0.
pub(super) const RING: usize = TRK + 1;

/// (k, x): the residue of the first sum (k = 0) or of the second (k = 1) of a spare slot has the term x dg_i.
/// No residue reads dg_10.
fn residue<const M: u32>(i: usize) -> (usize, G<M>) {
    let (k, low) = [(0, 1), (0, 64), (0, RX as u32), (1, 64), (1, RX as u32)][i % L];
    if i < L {
        (k, G::from(low))
    } else if i == L {
        (1, G::ONE)
    } else {
        (k, G::from(low) * if i < 2 * L { 1024 } else { 0 })
    }
}
/// The weight of spare slot j's first sum (k = 0) or second sum (k = 1): o_e of the element that it holds, or
/// zero.
pub(super) fn spare_weight<const M: u32>(o: &[G<M>], k: usize, j: usize) -> G<M> {
    held(j, k).map_or(G::ZERO, |e| o[e])
}

/// What the slots' table of one half is made from: the powers of r on lanes, the weights, the steps between
/// the A_i, and the spare slots' columns.
struct AtR<const M: u32> {
    powers: [F8; 32],
    w: Vec<Mat>,
    steps: Steps,
    spare: [[F8s; DIGITS]; SPARE / 8],
}
impl<const M: u32> AtR<M> {
    /// The parts, from a half's powers.
    fn new(p: &Powers<M>) -> Self {
        let o = p.o();
        let spare = |b: usize, (k, x): (usize, G<M>)| gathered(|l| -(x * spare_weight(o, k, 8 * b + l)));
        Self {
            powers: table(&p.r),
            w: p.w.iter().map(|x| mat(*x)).collect(),
            steps: Steps::new(p),
            spare: from_fn(|b| from_fn(|i| spare(b, residue(i)))),
        }
    }
    /// A_0 to A_10 of group b of eight slots, where row(l, t) is pair row t of the group's slot l.
    fn digest<'a>(&self, b: usize, row: impl Fn(usize, usize) -> &'a Poly, out: &mut [F8s]) {
        match self.spare.get(b) {
            Some(spare) => out.copy_from_slice(spare),
            None => self.steps.values::<M>(&from_fn(|t| self.at(|l| row(l, t))), &self.w[K + 1..], out),
        }
    }
    /// Eight rows with values below 2^29, at r.
    fn at<'a>(&self, row: impl Fn(usize) -> &'a Poly) -> F8 {
        dots::<M>(from_fn(row), &self.powers)
    }
}
/// The tables of the slot rounds. In half 0, e is eq(tf, j) on all 2^nu slots, as its extension must be
/// eq(tf, x). In half 1, e is zero, since the ring equation there takes the factor on = 1 - hf. The other
/// columns are zero past the slots.
pub(super) fn slot_tables(
    inst: &Instance,
    p0: &Powers<Q>,
    p1: &Powers<P2>,
    et: &[F8s],
) -> (Table<Q, RING>, Table<P2, DIGEST_COLUMNS>) {
    let (at0, at1) = (AtR::new(p0), AtR::new(p1));
    let (mut t0, mut t1) = (Table::new(et.len()), Table::new(et.len()));
    let both = t0.groups_mut().par_iter_mut().zip(t1.groups_mut());
    both.enumerate().for_each(|(b, (v0, v1))| {
        let slots = inst.slots.get(8 * b..).unwrap_or(&[]);
        v0.fill(F8s::default());
        v0[TE] = et[b];
        if slots.is_empty() {
            return v1.fill(F8s::default());
        }
        let offset = |l: usize| (8 * b + l).checked_sub(SPARE).and_then(|j| inst.signers.get(j).copied());
        let pair = |half: usize, l: usize, t: usize| {
            offset(l).map_or(&ZERO, |k| inst.key_table.row(k, half, NP + t))
        };
        at0.digest(b, |l, t| pair(0, l, t), &mut v0[..DIGITS]);
        at1.digest(b, |l, t| pair(1, l, t), &mut v1[..DIGITS]);
        let mut wide = [ZERO; 8];
        for i in 0..DIGITS {
            for (x, d) in wide.iter_mut().zip(&inst.digits[8 * b..]) {
                *x = from_fn(|u| d[i][u] as u32)
            }
            at0.at(|l| &wide[l]).store(&mut v0[DIGITS + i]);
            at1.at(|l| &wide[l]).store(&mut v1[DIGITS + i])
        }
        for i in 0..L + 1 {
            for (x, sl) in wide.iter_mut().zip(slots) {
                *x = map(*sl.z.get(i).unwrap_or(&sl.c), lifted)
            }
            at0.at(|l| &wide[l]).store(&mut v0[TZ + i])
        }
        let key = |c: usize| at0.at(|l| offset(l).map_or(&ZERO, |k| &inst.key_table.key_at(k).p[c]));
        let mut w = F8::zero();
        for k in 0..K {
            w.add_mat(at0.at(|l| slots.get(l).map_or(&ZERO, |sl| &sl.w[k])), &at0.w[k])
        }
        let mut trk = F8::zero();
        if 8 * b >= SPARE {
            // Each sum has K DF products below 2^46.
            let mut a = [F8::zero(); L + 1];
            for k in 0..K {
                for l in 0..L {
                    a[l].add_mat(key(L * k + l), &at0.w[k])
                }
            }
            for k in 0..K {
                a[L].add_mat(key(K * L + k), &at0.w[k])
            }
            for l in 0..L + 1 {
                canon::<Q>(a[l]).store(&mut v0[TA + l])
            }
            trk = key(NP - 1);
            trk.store(&mut v0[TRK])
        }
        let tr = at0.at(|l| slots.get(l).map_or(&ZERO, |sl| &sl.tr));
        let mut rest = less::<Q>(F8::zero(), canon::<Q>(w));
        rest.add_mat(less::<Q>(trk, tr), &at0.w[K]);
        canon::<Q>(rest).store(&mut v0[REST])
    });
    (t0, t1)
}
/// A pair of groups' terms of (d0, d2, d3), the slot round's cubic in half 0. A call adds less than 2^58 to a
/// sum: the bound of the products, and two products in F of factors below 3 q.
pub(super) fn ring_terms(s: &mut [F8; 3], low: &[F8s; RING], high: &[F8s; RING]) {
    let (mut g0, mut g2, mut at1) = (F8::load(&low[REST]), F8::zero(), F8::load(&high[REST]));
    products::<Q>(&mut g0, &mut g2, &low[TA..REST], &high[TA..REST]);
    for l in 0..L + 1 {
        at1.add_prod(F8::load(&high[TA + l]), F8::load(&high[TZ + l]))
    }
    let (g0, g2) = (canon::<Q>(g0), canon::<Q>(g2));
    // g = g0 + g1 X + g2 X^2 on the line from low to high, and g(1) is its value on high.
    let g1 = less::<Q>(less::<Q>(canon::<Q>(at1), g0), g2);
    let e = F8::load(&low[TE]);
    let de = less::<Q>(F8::load(&high[TE]), e);
    let [s0, s2, s3] = s;
    s0.add_prod(e, g0);
    s2.add_prod(e, g2);
    s2.add_prod(de, g1);
    s3.add_prod(de, g2);
    products::<Q>(s0, s2, &low[..DIGEST_COLUMNS], &high[..DIGEST_COLUMNS])
}
/// A pair of groups' terms of (d0, d2) of a round over products of column pairs.
pub(super) fn product_terms<const M: u32, const C: usize>(s: &mut [F8; 2], low: &[F8s; C], high: &[F8s; C]) {
    let [s0, s2] = s;
    products::<M>(s0, s2, low, high)
}
/// A_0 to A_10 at the end of the rounds: the table's values without the spare slots' weights.
pub(super) fn digest_values<const M: u32, const C: usize>(t: &Table<M, C>, o: &[G<M>], e: &[F]) -> Vec<F> {
    let sw: [G<M>; 2] = from_fn(|k| (0..SPARE).map(|j| spare_weight(o, k, j) * g(e[j])).sum());
    let value = |i: usize| {
        let (k, x) = residue::<M>(i);
        fv(t.first(i) + x * sw[k])
    };
    (0..DIGITS).map(value).collect()
}
