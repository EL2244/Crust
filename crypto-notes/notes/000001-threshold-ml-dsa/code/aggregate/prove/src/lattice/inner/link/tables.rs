//! The link's input and the tables that the prover makes from it.

use super::*;

/// What the link reads in one half.
pub struct Input<'a> {
    /// The class.
    pub shape: Shape,
    /// The slots in use, SPARE plus the signers.
    pub s: usize,
    /// The plane block as it lies in O1's witness, word-major: word w of slot j is l[(w << n) | j]. Slots
    /// from s on are zero.
    pub l: &'a [u64],
    /// O2's values: f[key * 64 + l], nine coordinates of 23 bits.
    pub f: &'a [[u32; DF]],
    /// The TAU fields of the rows of WE, at 4 j + h.
    pub(crate) e_tau: &'a [[u32; DF]],
    /// The TAU fields of the rows of WK, by key.
    pub(crate) k_tau: &'a [[u32; DF]],
    /// R0's eta.
    pub eta: [E; DF],
}

/// What the link reads besides with unregistered keys.
pub struct Lane<'a> {
    /// Lane 31 as it lies in O1's witness: word w of slot j is words[(w << n) | j].
    pub words: &'a [u64],
    /// The TAU fields of the rows of WA in half 0, at 8 j + k.
    pub(crate) a_tau: &'a [[u32; DF]],
}

/// prod_t eta_t^tau_t for each of the fields, by tables of the powers of each byte.
pub fn bases(eta: &[E; DF], taus: [&[[u32; DF]]; 2]) -> [Vec<E>; 2] {
    let tabs: Vec<Vec<E>> = (0..DF)
        .into_par_iter()
        .map(|t| {
            let (mut x, mut o) = (eta[t], vec![E::ONE; 3 * 256]);
            for y in 0..3 {
                let o = &mut o[256 * y..][..256];
                for i in 0..8 {
                    let (lo, hi) = o.split_at_mut(1 << i);
                    if i < 3 {
                        for k in 0..1 << i {
                            hi[k] = lo[k] * x
                        }
                    } else {
                        let s = E8::splat(x);
                        for k in (0..1 << i).step_by(8) {
                            hi[k..k + 8].copy_from_slice(&E8::load_aos(&lo[k..k + 8]).mul(s).to_array())
                        }
                    }
                    x = x.sqr()
                }
            }
            o
        })
        .collect();
    taus.map(|v| {
        v.par_chunks(8)
            .with_min_len(8)
            .flat_map_iter(|c| {
                let f = |t: usize, y: usize| {
                    E8::from_slice(&crate::boolean::arr::from_fn::<E, 8, _>(|i| {
                        tabs[t][256 * y + ((c[i][t] & 0x7f_ffff) >> (8 * y) & 255) as usize]
                    }))
                };
                let mut p = f(0, 0);
                for k in 1..3 * DF {
                    p = p.mul(f(k / 3, k % 3))
                }
                p.to_array()
            })
            .collect()
    })
}

/// The 64 x 64 bit transpose: word 8 j + b of the result holds bit 8 j + b of each a[s], at bit s.
#[inline(always)]
pub(crate) fn transpose64(a: &[u64; 64]) -> [u64; 64] {
    // SAFETY: the loads read a[8 i..8 i + 8] and the stores write o[8 j..8 j + 8] for i and j below 8, inside
    // both arrays.
    unsafe {
        let p = words_to_planes(crate::boolean::arr::from_fn(|i| load(a.as_ptr().add(8 * i))));
        let mut o = [0u64; 64];
        for j in 0..8 {
            store(o.as_mut_ptr().add(8 * j), transpose_bytes(transpose_bits(p[j])))
        }
        o
    }
}

/// The prover's tables: the bases, the trees' leaves and the transposed data, 2^14 positions for each group
/// of slots or keys. The bases, the leaves and data2 hold half 0's part, then half 1's.
pub struct Prepared {
    /// The class.
    pub shape: Shape,
    /// The bases Gb of WE.
    pub(crate) g_base: Vec<E>,
    /// The bases Kb of WK.
    pub(crate) k_base: Vec<E>,
    /// The bases Ab of WA in half 0, with unregistered keys.
    pub(crate) a_base: Vec<E>,
    /// The leaves of step 6's trees, 64 for each word.
    pub g: Buf<E>,
    /// The plane block's groups of 16 slots, then lane 31's groups of eight slots with unregistered keys.
    pub data: Buf<u64>,
    /// O2's groups of 64 keys, in each half.
    pub(crate) data2: Buf<u64>,
    /// Each word of step 6's trees, by its index: its group in data, or in data2 with the flag SECOND, or
    /// ABSENT.
    pub map: Vec<u32>,
}

impl Prepared {
    /// The bits of step 6's trees.
    pub fn bits(&self) -> Bits<'_> {
        Bits {
            data: &self.data,
            stride: 1 << LOG_ROWS,
            log_rows: LOG_ROWS,
            log_words: self.shape.log_words(),
            map: &self.map,
            second: (&self.data2, 1 << LOG_ROWS),
        }
    }
}

/// The groups of 16 slots that hold a slot below s.
pub fn groups(s: usize) -> usize {
    s.div_ceil(16)
}

/// The trees' leaves by side and half: the bases of WE on side 0 and of WK on side 1, and with unregistered
/// keys those of WA on sides 2 and 3 of half 0. These sides have zero leaves in half 1.
pub(crate) fn leaves_of(sh: Shape, gb: &[E], kb: &[E], ab: &[E]) -> Buf<E> {
    let (n, side) = (64usize << sh.wl(), 6 + sh.side());
    let lane = |h: usize| if h == 0 { ab } else { &[][..] };
    let halves = gb.chunks(4 << sh.n).zip(kb.chunks(1 << sh.n)).enumerate();
    let sides: Vec<&[E]> = halves
        .flat_map(|(h, (g, k))| [g, k, lane(h), lane(h)].into_iter().take(1 << sh.form().side_bits()))
        .collect();
    let mut g = Buf::pooled(sides.len() << side);
    g.par_chunks_mut(n).enumerate().for_each(|(i, o)| {
        let from = sides[(i * n) >> side];
        let (given, rest) = o.split_at_mut(from.len().min(n));
        given.copy_from_slice(&from[..given.len()]);
        rest.fill(E::ZERO)
    });
    g
}

/// The tables, from one input for each half. The halves share the shape, s and the plane block, which are
/// read from the first. With unregistered keys lane 31 is read too.
pub(crate) fn prepare(halves: &[Input; 2], lane: Option<&Lane>) -> Prepared {
    let inp = &halves[0];
    let sh = inp.shape;
    assert!(
        sh.any == lane.is_some()
            && lane.is_none_or(|x| x.words.len() >= 1 << (LOG_LANE + sh.n) && x.a_tau.len() == 8 << sh.n)
    );
    let nk = 1usize << sh.n;
    assert!(
        sh.n >= 6
            && inp.s >= 1
            && inp.s <= nk
            && inp.l.len() >= L_WORDS << sh.n
            && halves.iter().all(|x| x.f.len() == 64 * nk && x.e_tau.len() == 4 * nk && x.k_tau.len() == nk)
    );
    let of_half = |x: &Input| bases(&x.eta, [x.e_tau, x.k_tau]);
    let (mut g_base, mut k_base) = (vec![], vec![]);
    for [g, k] in halves.par_iter().map(of_half).collect::<Vec<_>>() {
        g_base.extend(g);
        k_base.extend(k)
    }
    let a_base = lane.map_or(vec![], |x| bases(&inp.eta, [x.a_tau, &[]])[0].clone());
    let g = leaves_of(sh, &g_base, &k_base, &a_base);
    let (pos, ng, nkg) = (1usize << LOG_POS, groups(inp.s), nk / 64);
    // The groups of eight slots of lane 31 that hold a slot below s, each with its two sides.
    let na = if sh.any { inp.s.div_ceil(8) } else { 0 };
    let mut data = Buf::<u64>::pooled((ng + 2 * na) * pos);
    let (on_l, on_lane) = data.split_at_mut(ng * pos);
    // Sides 2 and 3: bit k + 8 i at position (l, pa) of group grp is bit l of the word of plane pa and row k
    // of slot 8 grp + i.
    on_lane.par_chunks_mut(1024).enumerate().for_each(|(x, col)| {
        let (words, grp) = (lane.expect("a lane").words, x >> 5);
        let live = (inp.s - 8 * grp).min(8);
        let mut a = [0u64; 64];
        for (q, o) in col.chunks_mut(64).enumerate() {
            let pa = 16 * (x & 31) + q;
            for k in 0..8 {
                let src = &words[(((pa & 127) + 128 * (k + 8 * (pa >> 7))) << sh.n) + 8 * grp..][..live];
                for (i, w) in src.iter().enumerate() {
                    a[k + 8 * i] = *w
                }
            }
            o.copy_from_slice(&transpose64(&a))
        }
    });
    // Side 0: bit 4 k + h at position (l, pi) of group grp is plane pi of coefficient 64 h + l of slot 16 grp
    // + k.
    on_l.par_chunks_mut(1024).enumerate().for_each(|(x, col)| {
        let (grp, b0) = (x >> 4, 4 * (x & 15));
        let live = (inp.s - 16 * grp).min(16);
        let mut a = [0u64; 64];
        for b in 0..4 {
            for q in 0..4 {
                for uhi in 0..4 {
                    let src = &inp.l[((16 * (b0 + b) + q + 4 * uhi) << sh.n) + 16 * grp..][..16];
                    for k in 0..live {
                        a[4 * k + uhi] = src[k]
                    }
                }
                let t = transpose64(&a);
                for pl in 0..4 {
                    let o = &mut col[((4 * b + pl) << 6) + 16 * q..][..16];
                    for i in 0..16 {
                        o[i] = t[4 * i + pl]
                    }
                }
            }
        }
    });
    // Side 1: bit t at position (l, 24 v + b) of group kg is bit b of coordinate v of f[64 kg + t][l], two
    // coordinates to a transpose.
    let mut data2 = Buf::<u64>::pooled(halves.len() * nkg * pos);
    data2.par_chunks_mut(pos).enumerate().for_each(|(kg, col)| {
        let (inp, kg) = (&halves[kg / nkg], kg % nkg);
        col[(24 * DF) << 6..].fill(0);
        let mut a = [0u64; 64];
        for u in 0..64 {
            for v in (0..DF).step_by(2) {
                let two = v + 1 < DF;
                for t in 0..64 {
                    let f = &inp.f[(64 * kg + t) * 64 + u];
                    a[t] = (f[v] & 0x7f_ffff) as u64
                        | if two { ((f[v + 1] & 0x7f_ffff) as u64) << 24 } else { 0 }
                }
                let t = transpose64(&a);
                for b in 0..if two { 48 } else { 24 } {
                    col[u | ((24 * v + b) << 6)] = t[b]
                }
            }
        }
    });
    let wl = sh.wl();
    let mut map = vec![ABSENT; 1 << sh.log_words()];
    for (h, map) in map.chunks_mut(1 << sh.half()).enumerate() {
        for seg in 0..1usize << LOG_SEG {
            for grp in 0..ng {
                map[grp + (seg << wl)] = ((grp << LOG_SEG) + seg) as u32
            }
            if seg < SEGS_K {
                for kg in 0..nkg {
                    map[kg + ((seg + (1 << LOG_SEG)) << wl)] =
                        (((h * nkg + kg) << LOG_SEG) + seg) as u32 | SECOND
                }
            }
        }
    }
    for grp in 0..na {
        for seg in 0..2usize << LOG_SEG {
            map[grp + ((seg + (2 << LOG_SEG)) << wl)] =
                ((ng << LOG_SEG) + (grp << (LOG_SEG + 1)) + seg) as u32
        }
    }
    Prepared { shape: sh, g_base, k_base, a_base, g, data, data2, map }
}
