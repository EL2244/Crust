//! The transposed bit matrix of a table, and the sums of a layer's first rounds, which are taken on bits.

use super::*;

/// The four bit planes of a row group of a quad.
pub(super) type T4 = [V; 4];
/// The transposed matrix: for each outer index o, four planes, each with a byte for each (two word bits,
/// nibble) and, in that byte, a bit for each row of the group. It is stored in runs of 2^lo outer indices,
/// and absent runs read as zero. Copies share a run.
pub(super) struct Tr {
    /// The copies of each level, as copies_of gives them.
    pub(super) copies: Copies,
    /// across of each eight row groups of data, or nothing where a run has fewer groups.
    pub(super) staged: Scratch<[V; 48]>,
    /// The row groups, run after run, and one group of zeros last.
    pub(super) data: Scratch<T4>,
    /// log2 of the row groups of a run.
    pub(super) lo: usize,
    /// The run of each quad, or ABSENT.
    pub(super) run: Vec<u32>,
}
/// Eight values of T4 with their six planes, Form's, each as eight vectors by row: bit u of a byte is value
/// u's.
#[inline(always)]
pub(super) fn across<'a>(x: impl Fn(usize) -> &'a T4, y: &mut [V; 48]) {
    /// One step of the 8 by 8 transposition of bits, across distance D.
    #[inline(always)]
    fn step<const D: u32>(x: &mut [V; 8], m: u64) {
        let m = splat(m);
        for i in 0..8 {
            if i & D as usize == 0 {
                let (a, b) = (x[i], x[i + D as usize]);
                x[i] = _mm512_ternarylogic_epi64::<0xca>(m, a, _mm512_slli_epi64::<D>(b));
                x[i + D as usize] = _mm512_ternarylogic_epi64::<0xca>(m, _mm512_srli_epi64::<D>(a), b);
            }
        }
    }
    for b in 0..4 {
        let mut x: [V; 8] = crate::boolean::arr::from_fn(|u| x(u)[b]);
        step::<1>(&mut x, 0x5555555555555555);
        step::<2>(&mut x, 0x3333333333333333);
        step::<4>(&mut x, 0x0f0f0f0f0f0f0f0f);
        y[8 * b..][..8].copy_from_slice(&x);
    }
    for r in 0..8 {
        (y[32 + r], y[40 + r]) = (and(y[r], y[8 + r]), and(y[16 + r], y[24 + r]))
    }
}
/// For each level, the first copy of each entry.
pub(super) type Copies = Vec<Vec<u32>>;
/// Entry i of level j is the first index of that level whose 2^j quads have the word map's entries of the
/// quads under i, or ABSENT. The sums on bits read the words alone, so they are made for the first of such
/// copies, under the sum of the copies' weights.
pub(super) fn copies_of(map: &[u32]) -> Copies {
    let first = |keys: core::slice::Chunks<u32>| -> Vec<u32> {
        let mut seen = crate::det::HashMap::with_capacity_and_hasher(keys.len(), Default::default());
        let mut of = |i, k: &[u32]| *seen.entry(k.iter().fold(0, |a, x| a << 32 | *x as u128)).or_insert(i);
        let absent = |k: &[u32]| k.iter().all(|x| *x == ABSENT);
        (0..).zip(keys).map(|(i, k)| if absent(k) { ABSENT } else { of(i, k) }).collect()
    };
    core::iter::successors(Some(first(map.chunks(4))), |t| (t.len() > 1).then(|| first(t.chunks(2))))
        .collect()
}
impl Tr {
    /// Whether staged holds the bytes of each index o >> k in one piece.
    pub(super) fn holds(&self, k: usize) -> bool {
        (3..=self.lo).contains(&k) && !self.staged.is_empty()
    }
    /// The first copy of the present index i = o >> k.
    pub(super) fn first(&self, k: usize, i: usize) -> usize {
        let s = self.lo.saturating_sub(k);
        (self.copies[k + s - self.lo][i >> s] as usize) << s | i & ((1 << s) - 1)
    }
    /// The indices of ids(k) that are first among their copies, and the weights e with each copy's added to
    /// its first's.
    pub(super) fn firsts(&self, k: usize, mut e: Vec<E>) -> (Vec<u32>, Vec<E>) {
        let mut ids = self.ids(k);
        ids.retain(|i| {
            let (i, f) = (*i as usize, self.first(k, *i as usize));
            if f != i {
                e[f] = e[f] + e[i]
            }
            f == i
        });
        (ids, e)
    }
    /// The row group at outer index o.
    ///
    /// # Safety
    /// o < run.len() << lo.
    #[inline(always)]
    pub(super) unsafe fn get(&self, o: usize) -> &T4 {
        // SAFETY: o is in range, as the caller promises, so its run is in run, and a present run's groups lie
        // in data.
        unsafe {
            let r = *self.run.get_unchecked(o >> self.lo);
            let g = o & ((1 << self.lo) - 1);
            if r == ABSENT {
                self.data.get_unchecked(self.data.len() - 1)
            } else {
                self.data.get_unchecked(((r as usize) << self.lo) + g)
            }
        }
    }
    /// The sorted indices o >> k that hold anything.
    pub(super) fn ids(&self, k: usize) -> Vec<u32> {
        let p = (0..self.run.len() as u32).filter(|r| self.run[*r as usize] != ABSENT);
        if k <= self.lo {
            let s = self.lo - k;
            p.flat_map(|r| r << s..(r + 1) << s).collect()
        } else {
            let mut v: Vec<u32> = p.map(|r| r >> (k - self.lo)).collect();
            v.dedup();
            v
        }
    }
}
/// The terms that contract2 takes at a time.
pub(super) const SUB: usize = 32;
/// Half of E's byte planes.
pub(super) const HP: usize = PL / 2;
/// For each of Strassen's seven products, the matrices of each two terms.
pub(super) type Seven = [[[u64; HP]; SUB / 2]; 7];
/// The seven products' matrices, with b11, b12 the halves of the first term's matrices and b21, b22 those of
/// the second's.
#[inline(always)]
pub(super) fn seven(a: Mat, b: Mat) -> [[u64; HP]; 7] {
    // SAFETY: a Mat is PL = 2 HP words of plain bits, and transmute checks that the sizes agree.
    let [[b11, b12], [b21, b22]] = unsafe { core::mem::transmute::<[Mat; 2], [[[u64; HP]; 2]; 2]>([a, b]) };
    let s = |x: [u64; HP], y: [u64; HP]| crate::boolean::arr::from_fn(|i| x[i] ^ y[i]);
    [s(b11, b22), b11, s(b12, b22), s(b21, b11), b22, s(b11, b12), s(b21, b22)]
}
/// n tables for contract2: term i of table x under the weight w(x, i), or zero.
pub(super) fn sevens(n: usize, w: impl Fn(usize, usize) -> Option<E8> + Sync) -> Scratch<Seven> {
    let mut tab = Scratch::<Seven>::new(n);
    tab.par_iter_mut().enumerate().for_each(|(x, tab)| {
        let mat = |i: usize| w(x, i).map_or([zero(); ED], mats);
        for j in 0..SUB / 2 {
            for (p, m) in seven(mat(2 * j), mat(2 * j + 1)).into_iter().enumerate() {
                tab[p][j] = m
            }
        }
    });
    tab
}
/// contract for two vectors of positions under the same matrices, in seven products of half planes for each
/// two terms in place of eight. f(set, term) is a vector, and the terms below n, rounded up to four, count.
/// unfold reads the sums.
#[inline(always)]
pub(super) fn contract2(n: usize, m: &Seven, acc: &mut [[V; HP]; 7], f: impl Fn(usize, usize) -> V) {
    macro_rules! product {
        ($p:literal, $($s:literal $t:literal),*) => {
            let (mut a, g) = (acc[$p], |j: usize| [$(f($s, 2 * j + $t)),*].into_iter().reduce(xor).unwrap());
            for (j, m) in m[$p][..n.div_ceil(4) * 2].chunks_exact(2).enumerate() {
                let (x, y) = (g(2 * j), g(2 * j + 1));
                for q in 0..HP {
                    a[q] = xor3(a[q], affine(x, m[0][q]), affine(y, m[1][q]))
                }
            }
            acc[$p] = a
        };
    }
    product!(0, 0 0, 1 1);
    product!(1, 1 0, 1 1);
    product!(2, 0 0);
    product!(3, 1 1);
    product!(4, 0 0, 0 1);
    product!(5, 1 0, 0 0);
    product!(6, 0 1, 1 1);
}
/// The two sets' byte planes from the seven products.
pub(super) fn unfold(m: &[[V; HP]; 7]) -> [[V; PL]; 2] {
    let s = |of: &[usize], q: usize| of.iter().fold(zero(), |a, p| xor(a, m[*p][q % HP]));
    [[&[0, 3, 4, 6][..], &[2, 4]], [&[1, 3], &[0, 1, 2, 5]]]
        .map(|c| core::array::from_fn(|q| s(c[q / HP], q)))
}
/// The values on the grid {0, 1, inf}^2 of the multilinear function with the values x on the cube, its third
/// variable at the grid's point top.
#[inline(always)]
pub(super) fn nine(x: &[V; 8], top: usize) -> [V; 9] {
    let [p, q, r, s] =
        crate::boolean::arr::from_fn(|u| if top < 2 { x[u + 4 * top] } else { xor(x[u], x[u + 4]) });
    let (a, b) = (xor(p, q), xor(r, s));
    [p, q, a, r, s, b, xor(p, r), xor(q, s), xor(a, b)]
}
/// The grid values of the layer less kappa over the low k bits of o, taken on bits, one grid for each value
/// of the next k2 bits, which carry no weight. The sums run over firsts(k + k2), given with their weights. N
/// points come from one reading: 9 for the layer of six planes and 27 for the layer of four.
pub(super) fn bit_grid<const N: usize>(
    t: &Tr,
    ly: &Layer,
    p: &[E],
    k: usize,
    k2: usize,
    (ids, eo): &(Vec<u32>, Vec<E>),
) -> Vec<Vec<E>> {
    let (m, six) = (p.len() - 9, N == 9);
    assert_eq!(six, ly.planes == 6);
    let end = (t.run.len() << t.lo) >> (k + k2);
    assert!(ids.iter().all(|i| (*i as usize) < end), "bit_grid: ids inside the table");
    let klo = k.min(N.ilog(3) as usize);
    let khi = k - klo;
    // An item is the product of two slots and its weight. With six planes the slots are the planes; else
    // slots 4 and 5 hold the products x0 x1 and x2 x3 of the planes' values at the point. Linear terms count
    // at Boolean points alone.
    let mut items: Vec<(usize, usize, E)> = vec![];
    for (h, (w, l, r)) in ly.h.iter().enumerate() {
        for (a, b) in l.t.iter().flat_map(|a| r.t.iter().map(move |b| (a, b))) {
            items.push(if six { (a.0, b.0, *w * a.1 * b.1) } else { (4 + h, 4 + h, *w * a.1 * b.1) })
        }
    }
    let nq = items.len();
    for (w, l, r) in &ly.h {
        items.extend(l.t.iter().map(|a| (a.0, a.0, *w * a.1 * r.c)));
        items.extend(r.t.iter().map(|a| (a.0, a.0, *w * a.1 * l.c)));
    }
    let (erow, epos) = (E8::from_slice(&eq_table(&p[m + 6..])), e8s(&eq_table(&p[m..m + 6])));
    let ws: Vec<E8> = items.iter().map(|x| erow.mul(E8::splat(x.2))).collect();
    let (ni, subs) = (items.len(), ids.len().div_ceil(SUB));
    let weight =
        |x: usize, i: usize| ids.get(x / ni * SUB + i).map(|id| ws[x % ni].mul(E8::splat(eo[*id as usize])));
    // The matrices by run of SUB indices and item. Places past the last index have weight zero.
    let tab = sevens(subs * ni, weight);
    let (nlo, nhi, pairs) = (3usize.pow(klo as u32), 3usize.pow(khi as u32), (1usize << k2).div_ceil(2));
    let per = subs.div_ceil((4 * pool::threads()).div_ceil(nhi * pairs)).max(subs.div_ceil(4096)).max(1);
    let parts = pool::map(subs.div_ceil(per) * pairs * nhi, true, |x| {
        let (uh, pair, s0) = (x % nhi, x / nhi % pairs, x / (nhi * pairs) * per);
        let chi = cube(uh, khi);
        let boolean = |ul: usize| chi.len() == 1 && ul % 3 < 2 && ul / 3 % 3 < 2 && ul / 9 < 2;
        // One vector more than SUB keeps the points' vectors for one index in different sets of the cache.
        let (mut y, mut acc) = (Scratch::<[[[V; SUB + 1]; 2]; 6]>::new(N), Scratch::<[[V; HP]; 7]>::new(N));
        let (y, acc) = (&mut y[..N], &mut acc[..N]);
        acc.fill([[zero(); HP]; 7]);
        for s in s0..subs.min(s0 + per) {
            let id = &ids[s * SUB..ids.len().min(s * SUB + SUB)];
            for (i, set) in (0..2 * id.len()).map(|j| (j / 2 % SUB, j % 2)) {
                let o = |i: usize| {
                    (((id[i.min(id.len() - 1)] as usize) << k2) + (2 * pair + set) % (1 << k2)) << k
                };
                let (mut x, o, next) = ([[zero(); 8]; 6], o(i), o(i + 1));
                for v in 0..chi.len() << klo {
                    let u = v & ((1 << klo) - 1) & 7;
                    // SAFETY: an id is below end, as asserted, and the bits added below it number k + k2, so
                    // both indices are below run.len() << lo. A prefetch reads nothing.
                    let z = unsafe {
                        for z in t.get(next + (chi[v >> klo] << klo) + u) {
                            _mm_prefetch::<_MM_HINT_T0>(z as *const V as *const i8)
                        }
                        t.get(o + (chi[v >> klo] << klo) + u)
                    };
                    for b in 0..4 {
                        x[b][u] = xor(x[b][u], z[b])
                    }
                    if six {
                        (x[4][u], x[5][u]) = (xor(x[4][u], and(z[0], z[1])), xor(x[5][u], and(z[2], z[3])))
                    }
                }
                for top in 0..N / 9 {
                    for h in 0..2 {
                        let (a, b) = (nine(&x[2 * h], top), nine(&x[2 * h + 1], top));
                        let c = if six {
                            nine(&x[4 + h], top)
                        } else {
                            crate::boolean::arr::from_fn(|u| and(a[u], b[u]))
                        };
                        for u in 0..9 {
                            let y = &mut y[9 * top + u];
                            y[4 + h][set][i] = c[u];
                            if six {
                                (y[2 * h][set][i], y[2 * h + 1][set][i]) = (a[u], b[u])
                            }
                        }
                    }
                }
                if !six && chi.len() == 1 {
                    for (u, b) in (0..8).flat_map(|u| (0..4).map(move |b| (u, b))) {
                        y[ternary(u)][b][set][i] = x[b][u]
                    }
                }
            }
            for ul in 0..nlo {
                for (j, it) in items.iter().enumerate().take(if boolean(ul) { ni } else { nq }) {
                    let (a, b) = (&y[ul][it.0], &y[ul][it.1]);
                    contract2(id.len(), &tab[s * ni + j], &mut acc[ul], |set, i| {
                        and(a[set][i % SUB], b[set][i % SUB])
                    })
                }
            }
        }
        crate::boolean::arr::from_fn::<[E; 2], N, _>(|ul| {
            unfold(&acc[ul]).map(|planes| {
                let mut s = Acc8::new();
                for (v, w) in planes_to_e8(&planes).iter().zip(&epos) {
                    s.add_prod(*v, *w)
                }
                s.reduce().hsum()
            })
        })
    });
    let mut g = vec![vec![E::ZERO; nlo * nhi]; 2 * pairs];
    for (x, part) in parts.iter().enumerate() {
        for (ul, set) in (0..nlo).flat_map(|ul| [(ul, 0), (ul, 1)]) {
            g[2 * (x / nhi % pairs) + set][x % nhi * nlo + ul] += part[ul][set]
        }
    }
    g.truncate(1 << k2);
    g
}
