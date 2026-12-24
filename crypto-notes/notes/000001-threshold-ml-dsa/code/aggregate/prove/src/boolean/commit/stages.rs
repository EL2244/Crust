//! The stages of the column encoder and the hashes of each chunk of rows. The encoder computes `Enc` of
//! specs/aggregate-proof-system.md, section 4, by NTT layers in the tower basis. The last stage also hashes
//! the rows into Merkle leaves and builds the lowest tree levels of each chunk.
use super::*;

/// Loads `total` vectors from a strided source and writes them to `dst` in the tower basis.
///
/// The source has rows of `nv` vectors, and row `h` starts `vs` times `h << lo` words after `src`.
///
/// # Safety
/// `total` is a multiple of 8 and `nv` is a power of two.
/// For each `i < total` the eight words at `src + vs * (((i / nv) << lo) + 8 * (i mod nv))` are readable.
/// `dst` is 64-byte aligned and writable for `8 * total` words.
#[inline(never)]
pub(super) unsafe fn to_tower(src: *const u64, vs: usize, lo: usize, dst: *mut u64, nv: usize, total: usize) {
    // SAFETY: the function's contract covers every read and write, since `at(i)` is used only for
    // `i < total`.
    unsafe {
        let (m, sh) = (&*PHI_INV_M, nv.trailing_zeros());
        debug_assert!(total.is_multiple_of(8));
        for v in (0..total).step_by(8) {
            let at = |i: usize| src.add(vs * (((i >> sh) << lo) + 8 * (i & (nv - 1))));
            if v + 40 <= total {
                for g in 0..8 {
                    _mm_prefetch::<_MM_HINT_T0>(at(v + 32 + g) as *const i8);
                }
            }
            let o = map64(m, crate::boolean::arr::from_fn(|g| load(at(v + g))));
            for g in 0..8 {
                store(dst.add(8 * (v + g)), o[g]);
            }
        }
    }
}
/// Runs the NTT layers `log_msg - 1` down to `a` on every column, in groups of at most `UPPER_MAX` layers.
///
/// The first group reads the columns and writes each coset of the band; later groups work in place.
///
/// # Safety
/// Each of the `shape.ncols` pointers in `cols` is readable for the column's words at stride `vs`.
/// `6 <= a < shape.log_msg`, and the band's cosets lie in the codeword.
/// The band's `log_stride` is `log_msg + log_cosets`, and its memory is 64-byte aligned and writable for
/// `shape.ncols << log_stride` words. A band of fewer than all cosets needs `log_msg - a <= UPPER_MAX`.
/// A tail, if given, is valid for `tail_rep` at this shape.
pub(super) unsafe fn upper_layers(
    cols: &[SyncPtr<u64>],
    vs: usize,
    band: Band,
    shape: OracleShape,
    a: usize,
    tail: Option<(usize, usize)>,
) {
    let (c, l, r, ll) = (shape.ncols, shape.log_msg, band.log_cosets, shape.log_len());
    let groups = (l - a).div_ceil(UPPER_MAX);
    // Groups after the first span the whole codeword, so they would write past a band of fewer cosets.
    assert!(groups == 1 || r == shape.log_inv_rate, "a partial band takes one group of layers");
    let (dst, wide) = (band.mem, band.log_stride);
    let mut hi = l;
    for gi in 0..groups {
        let n = (hi - a).div_ceil(groups - gi);
        let lo = hi - n;
        let first = gi == 0;
        let mut w = (WIDTH << (UPPER_MAX - n).min(3)).min(1 << lo);
        while w > 16 && (c << (l - n)) / w < 4 * rayon::current_num_threads() {
            w /= 2;
        }
        let w = w.max(64 >> n);
        let nv = w / 8;
        let uppers = if first { 1 } else { 1usize << (ll - hi) };
        let tiles = (1usize << lo) / w;
        let mut per = tiles.min(8);
        while per > 1 && uppers * c * (tiles / per) < 8 * rayon::current_num_threads() {
            per /= 2;
        }
        let runs = tiles / per;
        let cls: Vec<usize> = (lo..hi).map(|b| ntt::class(ll, b)).collect();
        (0..uppers * c * runs).into_par_iter().for_each(|item| {
            // SAFETY: the contract makes the columns readable and the band writable; the scratch of
            // `(2 * w << n) + 512` words holds `s0` and `tmp`, each of `w << n` words.
            with_scratch(((2 * w) << n) + 512, 1 << r, |scr, tabs| unsafe {
                let (run, col, up) = (item % runs, item / runs % c, item / runs / c);
                let s0 = View { ptr: scr, stride: w };
                let tmp = View { ptr: scr.add((w << n) + 264), stride: w };
                let tw: Vec<Vec<_>> = if first {
                    tabs.iter_mut()
                        .enumerate()
                        .map(|(k, t)| ntt::twiddles(t, lo, hi, band.first + k))
                        .collect()
                } else {
                    vec![ntt::twiddles(&mut tabs[0], lo, hi, up)]
                };
                for t in run * per..(run + 1) * per {
                    // A tail tile whose representative lies in another tile is left unwritten.
                    if first
                        && let Some(r) = tail_rep(tail, lo, t * w)
                        && tail_rep(tail, lo, (t + 1) * w - 1) == Some(r)
                        && r / w != t
                    {
                        continue;
                    }
                    if first {
                        let src = cols[col].get().add(vs * t * w);
                        if band.tower {
                            for h in 0..1usize << n {
                                for x in 0..nv {
                                    let from = src.add(vs * ((h << lo) + 8 * x));
                                    store(s0.ptr.add(h * w + 8 * x), load(from));
                                }
                            }
                        } else {
                            to_tower(src, vs, lo, s0.ptr, nv, nv << n);
                        }
                        for k in 0..1usize << r {
                            ntt::tile(
                                s0,
                                tmp,
                                View {
                                    ptr: dst.get().add((col << wide) + (k << l) + t * w),
                                    stride: 1 << lo,
                                },
                                true,
                                n,
                                nv,
                                &tw[k],
                                &cls,
                            );
                        }
                    } else {
                        let v =
                            View { ptr: dst.get().add((col << wide) + (up << hi) + t * w), stride: 1 << lo };
                        for h in 0..1usize << n {
                            let p = v.ptr.add(h << lo);
                            for x in 0..nv {
                                store(s0.ptr.add(h * w + 8 * x), load(p.add(8 * x)));
                            }
                        }
                        ntt::tile(s0, s0, v, false, n, nv, &tw[0], &cls);
                    }
                }
                _mm_sfence();
            })
        });
        hi = lo;
    }
}
/// Runs the last three NTT layers on 64 words of each column and writes the results as 8 rows.
///
/// Row `l` holds `ncols` vectors, one for each column, in the standard basis. `cls` picks the layer classes.
///
/// # Safety
/// For each `c < ncols`, `scr + c * stride` is readable for the 64 words that `ntt::last3` reads.
/// `out` is 64-byte aligned, since it is written through `*V`, and writable for `8 * ncols` vectors.
#[inline(never)]
pub(super) unsafe fn last3_cols(
    cls: (usize, usize, usize),
    scr: *const u64,
    stride: usize,
    ncols: usize,
    p: &[[V; 4]; 7],
    out: *mut V,
) {
    // SAFETY: the function's contract covers the reads from `scr` and the writes to `out`.
    unsafe {
        let m = &*PHI_M;
        macro_rules! go {
            ($a:literal, $b:literal, $c:literal) => {
                for c in 0..ncols {
                    let v = map64(m, ntt::last3::<$a, $b, $c>(scr.add(c * stride), p));
                    for l in 0..8 {
                        *out.add(l * ncols + c) = v[l];
                    }
                }
            };
        }
        match cls {
            (1, 1, 1) => go!(1, 1, 1),
            (1, 1, 2) => go!(1, 1, 2),
            (1, 2, 2) => go!(1, 2, 2),
            (2, 2, 2) => go!(2, 2, 2),
            (2, 2, 4) => go!(2, 2, 4),
            (2, 4, 4) => go!(2, 4, 4),
            _ => go!(4, 4, 4),
        }
    }
}
/// Hashes eight rows of `rows.len()` words into Merkle leaf digests, with the leaf indices in the lanes of
/// `index`.
#[inline(never)]
pub(super) fn leaf8(rows: &[V], lv: Tag, index: V) -> [V; DIG] {
    // SAFETY: `leaves8` calls the closure only with `k < rows.len()`.
    leaves8(lv, index, rows.len(), |k| unsafe { *rows.get_unchecked(k) })
}
/// Hashes pairs of child digests into eight Merkle nodes at `height`, one for each lane of `index`.
#[inline(never)]
fn node8(ch: &[[V; DIG]], lv: Tag, height: usize, index: V) -> [V; DIG] {
    nodes8(lv, height, index, |j, k| ch[j][k])
}
/// The height of the first stored tree level.
pub(super) const BASE_HEIGHT: usize = 3;
/// Builds the tree over the 64 rows of block `blk` up to the first stored level, and stores its 8 digests.
///
/// `leaf(l, index)` gives the digests of rows `l`, `8 + l`, up to `56 + l`, whose indices are the lanes of
/// `index`.
///
/// # Safety
/// `mem` holds `levels`, whose first level has height `BASE_HEIGHT`, and `blk` is below `2^(log_len - 6)`.
/// No other thread touches the block's nodes.
#[inline(always)]
pub(super) unsafe fn hash_block(
    mem: SyncPtr<u64>,
    levels: &[Level],
    tag: Tag,
    blk: usize,
    mut leaf: impl FnMut(usize, V) -> [V; DIG],
) {
    let (dst, blen) = (mem.get().wrapping_add(levels[0].off), levels[0].len);
    // Lane `i` holds the subtree under node `8 * blk + i` at height 3; `at(h, k)` is its node `k` at height
    // `h`.
    let top = _mm512_add_epi64(splat(8 * blk as u64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
    let at = |h: usize, k: usize| {
        let first = match h {
            0 => _mm512_slli_epi64::<3>(top),
            1 => _mm512_slli_epi64::<2>(top),
            2 => _mm512_slli_epi64::<1>(top),
            _ => top,
        };
        xor(first, splat(k as u64))
    };
    let lv: [[V; DIG]; 8] = crate::boolean::arr::from_fn(|l| leaf(l, at(0, l)));
    let n1: [_; 4] = crate::boolean::arr::from_fn(|k| node8(&lv[2 * k..2 * k + 2], tag, 1, at(1, k)));
    let n2 = [node8(&n1[..2], tag, 2, at(2, 0)), node8(&n1[2..], tag, 2, at(2, 1))];
    let d = node8(&n2, tag, 3, top);
    for k in 0..DIG {
        // SAFETY: the level has 2^(log_len - 3) nodes, so word k of nodes 8 blk to 8 blk + 7 lies in it.
        unsafe { store(dst.add(k * blen + 8 * blk), d[k]) };
    }
}
/// Runs the NTT layers `a - 1` down to 0 on each chunk, hashes the rows and builds the tree levels in each
/// chunk.
///
/// Returns the number of tree levels built.
///
/// # Safety
/// `levels` come from the tree layout with base height `BASE_HEIGHT` and lie in `inter`.
/// The band's cosets lie in the codeword, and its memory holds their stage in `ncols << log_stride` words.
/// `6 <= a <= shape.log_msg`, and `log_stride` is `log_msg + log_cosets` if `a < log_msg`, else `log_msg`.
/// `keep`, if given, is 64-byte aligned and writable for `ncols << log_len` words.
/// It is its own buffer, or it points into `inter` through `Buf::ptr` with `log_stride` equal to `log_len`.
/// Its words do not overlap the nodes of `levels`.
/// A tail, if given, is valid for `tail_rep` at this shape.
pub(super) unsafe fn final_stage(
    inter: &mut Buf<u64>,
    levels: &[Level],
    salted: Salted,
    a: usize,
    band: Band,
    tail: Option<(usize, usize)>,
    keep: Option<SyncPtr<u64>>,
) -> usize {
    let (shape, tag) = (salted.0, salted.tag());
    let (c, ll) = (shape.ncols, shape.log_len());
    let (stage, log_stride) = (band.mem, band.log_stride);
    // From `Buf::ptr`, so that a `keep` into `inter`, also from `Buf::ptr`, stays valid.
    let mem = SyncPtr(inter.ptr());
    let done = levels.iter().filter(|l| l.height + 3 <= a).count().max(1);
    let cls: Vec<usize> = (3..a).map(|b| ntt::class(ll, b)).collect();
    let c3 = (ntt::class(ll, 2), ntt::class(ll, 1), ntt::class(ll, 0));
    let cs = (1usize << a) + 8;
    let mask = (1usize << log_stride) - 1;
    let chunks = 1usize << (shape.log_msg + band.log_cosets - a);
    let before = band.first << (shape.log_msg - a);
    let per = (chunks / (8 * rayon::current_num_threads())).clamp(1, 16);
    (0..chunks.div_ceil(per)).into_par_iter().for_each(|job| {
        // SAFETY: the contract makes the stage readable and `levels` and `keep` writable; the scratch of
        // `c * cs + 64 * c` words holds the chunk's columns and its 8 rows of `c` vectors.
        with_scratch(c * cs + 64 * c, 1, |scr, tab| unsafe {
            let end = before + chunks.min((job + 1) * per);
            for g in before + job * per..end {
                let tw = ntt::twiddles(&mut tab[0], 3, a, g);
                let rows = core::slice::from_raw_parts_mut(scr.add(c * cs) as *mut V, 8 * c);
                for col in 0..c {
                    let s = View { ptr: stage.get().add((col << log_stride) + ((g << a) & mask)), stride: 8 };
                    let d = View { ptr: scr.add(col * cs), stride: 8 };
                    if tail.is_some() {
                        for v in 0..1usize << (a - 3) {
                            store(
                                d.ptr.add(8 * v),
                                match tail_rep(tail, a, 8 * v) {
                                    Some(r) => splat(*s.ptr.add(r)),
                                    None => load(s.ptr.add(8 * v)),
                                },
                            );
                        }
                        ntt::tile(d, d, d, false, a - 3, 1, &tw, &cls);
                    } else {
                        ntt::tile(s, d, d, false, a - 3, 1, &tw, &cls);
                    }
                }
                for bl in 0..1usize << (a - 6) {
                    let blk = (g << (a - 6)) + bl;
                    let p = ntt::last3_patterns(blk);
                    last3_cols(c3, scr.add(64 * bl), cs, c, &p, rows.as_mut_ptr());
                    // The chunk's stage is in scratch by now, so its place may take the final rows.
                    if let Some(k) = keep {
                        for col in 0..c {
                            let q = k.get().add((col << ll) + 64 * blk);
                            for l in 0..8 {
                                store(q.add(8 * l), rows[l * c + col])
                            }
                        }
                    }
                    // While hashing, fetch the same rows of the next chunk into L2.
                    let next = stage.get().add((((g + 1) << a) & mask) + 64 * bl);
                    let pf = g + 1 < end;
                    hash_block(mem, levels, tag, blk, |l, index| {
                        if pf {
                            for col in 0..c {
                                _mm_prefetch::<_MM_HINT_T1>(
                                    next.add((col << log_stride) + 8 * l) as *const i8
                                );
                            }
                        }
                        leaf8(&rows[l * c..(l + 1) * c], tag, index)
                    });
                }
                for w in levels[..done].windows(2) {
                    let n = 1usize << (a - w[1].height - 3);
                    for x in g * n..(g + 1) * n {
                        parents8(mem.get(), &w[0], &w[1], x, tag);
                    }
                }
            }
        })
    });
    done
}
