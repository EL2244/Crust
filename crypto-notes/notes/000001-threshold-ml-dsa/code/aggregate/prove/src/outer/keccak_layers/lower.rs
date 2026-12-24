//! The prover of the five lower layers of the Keccak layers (aggregate-proof-system.md, section 7.1): Cubic rounds on z
//! and y, Eq_2 rounds on the front row, and Close.
use super::*;
use crate::outer::bit_linear::BitSum;
use crate::outer::kernels::fence;
use crate::outer::kernels::fold_mats;
use crate::outer::kernels::fold_word;
use crate::outer::kernels::ld;
use crate::outer::kernels::tables;
use crate::outer::kernels::x2;

/// Rounds on the lowest variable, scalar: lanes with weight W (cube) and T (grid {0, 1, inf}^n: the Boolean points hold
/// the whole summand, the infinite ones the quadratic part alone), plus one product P1 P2 and one linear term K.
pub(crate) struct Tabs {
    pub w: Vec<Vec<E>>,
    pub t: Vec<Vec<E>>,
    pub p1: Vec<E>,
    pub p2: Vec<E>,
    pub k: Vec<E>,
}
impl Tabs {
    pub(crate) fn round(&mut self, tr: &mut Prover, claim: &mut E) -> E {
        let h = self.k.len() / 2;
        let (mut c0, mut c2, mut c3) = (E::ZERO, E::ZERO, E::ZERO);
        for (wl, tl) in self.w.iter().zip(&self.t) {
            for i in 0..h {
                let g = 3 * tri(i);
                let (w0, wd) = (wl[2 * i], wl[2 * i] + wl[2 * i + 1]);
                let (t0, t1, ti) = (tl[g], tl[g + 1], tl[g + 2]);
                c0 += w0 * t0;
                c2 += w0 * ti + wd * (t0 + t1 + ti);
                c3 += wd * ti;
            }
        }
        for i in 0..h {
            c0 += self.p1[2 * i] * self.p2[2 * i] + self.k[2 * i];
            c2 += (self.p1[2 * i] + self.p1[2 * i + 1]) * (self.p2[2 * i] + self.p2[2 * i + 1]);
        }
        let x = cubic(tr, claim, c0, c2, c3);
        for v in self.w.iter_mut() {
            fold1(v, x)
        }
        for v in self.t.iter_mut() {
            fold3(v, x)
        }
        for v in [&mut self.p1, &mut self.p2, &mut self.k] {
            fold1(v, x)
        }
        x
    }
}
/// Products of the plane pass for one x: the quadratic part at planes 1..4 and at the nine points of {0, 1, inf}^3 with
/// an infinite digit that are neither zero (14, 16) nor equal to another point (11, 15, 17 to plane 4; 19, 21, 22 to
/// planes 1, 2, 3; 23 to 5; 25 to 7), planes 5 to 7 being zero.
pub(crate) const NP: usize = 13;
/// The grid {0, 1, inf}^3 of one x's quadratic part, from the plane pass's NP sums q and its Boolean points from the z
/// tables.
pub(crate) fn plane_grid(q: &[E], boolean: [E; 5]) -> Vec<E> {
    let mut g = vec![E::ZERO; 27];
    for y in 0..5 {
        g[tri(y)] = boolean[y]
    }
    for (p, k) in [
        (2, 4),
        (5, 5),
        (6, 6),
        (7, 7),
        (8, 8),
        (18, 9),
        (20, 10),
        (24, 11),
        (26, 12),
        (11, 3),
        (15, 3),
        (17, 3),
        (19, 0),
        (21, 1),
        (22, 2),
        (23, 5),
        (25, 7),
    ] {
        g[p] = q[k]
    }
    g
}
/// The transpose of eight rows of eight words: column k of the result is word k of every row.
#[inline(always)]
pub(crate) fn t8x8(r: [Z; 8]) -> [Z; 8] {
    // SAFETY: the transmute turns 64 bytes into a register.
    unsafe {
        let q = |a: [i64; 8]| core::mem::transmute::<[i64; 8], Z>(a);
        let (ia, ib, ic, id) = (
            q([0, 1, 8, 9, 4, 5, 12, 13]),
            q([2, 3, 10, 11, 6, 7, 14, 15]),
            q([0, 1, 2, 3, 8, 9, 10, 11]),
            q([4, 5, 6, 7, 12, 13, 14, 15]),
        );
        let t: [Z; 8] = crate::outer::arr::from_fn(|i| {
            if i % 2 == 0 {
                _mm512_unpacklo_epi64(r[i], r[i + 1])
            } else {
                _mm512_unpackhi_epi64(r[i - 1], r[i])
            }
        });
        // t[0] = (r00 r10 r02 r12 ..), t[1] = (r01 r11 r03 r13 ..), and so on for rows 2-3, 4-5, 6-7.
        let u: [Z; 8] = crate::outer::arr::from_fn(|i| {
            let (h, k) = (i / 4, i % 4);
            let (a, b) = (t[4 * h + k % 2], t[4 * h + 2 + k % 2]);
            _mm512_permutex2var_epi64(a, if k < 2 { ia } else { ib }, b)
        });
        // u[4h + k] holds words k, k + 4 of rows 4h..4h+4 (k = 0, 1 from ia; 2, 3 from ib).
        crate::outer::arr::from_fn(|k| {
            let (a, b) = (u[k % 4], u[4 + k % 4]);
            _mm512_permutex2var_epi64(a, if k < 4 { ic } else { id }, b)
        })
    }
}
/// Scales with s_(x+1) s_(x+2) = w_x around the 5-cycle, when no w_x is zero.
pub(crate) fn scales(w: &[E; 5]) -> Option<[E; 5]> {
    if w.iter().any(|x| x.is_zero()) {
        return None;
    }
    let s0 = crate::outer::bit_claim::sqrt_fast(w[1] * w[3] * w[4] * (w[0] * w[2]).inv());
    let s1 = w[4] * s0.inv();
    let s2 = w[0] * s1.inv();
    Some([s0, s1, s2, w[1] * s2.inv(), w[3] * s0.inv()])
}
/// The prover of lower layer i, round 6 j + i. bs holds B of the rows of call banks, block by block: block k
/// is rows 8 k to 8 k + 7, so bank b < nb, half j, starts at block U (j + 2 b) / 8. w is the witness, from
/// which carried columns are read: column c of bank b, row u is `w[U (c + 64 b) + u]`.
pub(crate) fn prove_lower(lay: &Layout, i: usize, bs: &[Blk], w: &[u64], f: &Form, tr: &mut Prover) -> Out {
    assert!(fits(lay, w), "{FITS}");
    let (u, v) = (lay.u(), f.rho.len());
    let (nlive, ncall) = (2 * u * (lay.nb + lay.na), 2 * u * lay.nb);
    assert!(
        lay.lu >= 4
            && v == lay.lu + 1 + lay.lb_front()
            && bs.len() * 8 == ncall
            && f.w.len() == 25 * 64
            && f.lam.len() == 64
            && f.cols.len() == KINDS
            && f.consts.len() == KINDS
    );
    assert!(f.cols.iter().all(|c| c.iter().all(|&(col, _)| (col as usize) < 64)));
    let (nblk, lu) = (nlive / 8, lay.lu);
    // Block k lies in segment j + 2 b = k >> (lu - 3); its column c starts at word base(k) + (c << lu).
    let seg = move |k: usize| k >> (lu - 3);
    let base = move |k: usize| (seg(k) >> 1 << (lu + 6)) + ((8 * k) & ((1 << lu) - 1));
    // Every load of w below: a block k < nblk = 2 u (nb + na) / 8 has seg(k) >> 1 < nb + na, and every carried column
    // is below 64, as asserted above, so base(k) + (col << lu) + 8 <= (nb + na) 2^(lu + 6) <= 2^mu = w.len(), as fits,
    // asserted at entry, gives.
    let kinds: Vec<u8> = (0..nblk).map(|k| kind(lay, seg(k) & 1, seg(k) >> 1) as u8).collect();
    let kind_of = |k: usize| kinds[k] as usize;
    // The layer's own round constant of each kind of call rows: weights::rc_kind, RC[12 + 6 j + i].
    let rcw: [u64; KINDS] =
        crate::outer::arr::from_fn(|kd| if !call_kind(kd) { 0 } else { weights::rc_kind(kd, i) });
    // eq(rho, tau) on the live rows, eight to an E8.
    let lanes = E8::from_slice(&eq_table(&f.rho[..3]));
    // eqs[k] = eq(rho[3 + k..], .): each level is the sum of pairs of the one before.
    let mut eqs = vec![if v >= 6 {
        let lo = E8::from_slice(&eq_table(&f.rho[3..6]));
        eq_table(&f.rho[6..]).into_iter().flat_map(|h| (lo * E8::splat(h)).to_array()).collect()
    } else {
        eq_table(&f.rho[3..])
    }];
    for k in 0..v - 3 {
        let n = eqs[k].chunks(2).map(|p| p[0] + p[1]).collect();
        eqs.push(n)
    }
    // Sum of eq(rho, tau) over the rows of each kind (for the constant words).
    let eqb = eq_table(&f.rho[lay.lu + 1..]);
    let mut ekind = [E::ZERO; KINDS];
    for b in 0..lay.nb + lay.na {
        for j in 0..2 {
            ekind[kind(lay, j, b)] += eqb[b] * if j == 0 { E::ONE + f.rho[lay.lu] } else { f.rho[lay.lu] }
        }
    }
    // Weights of every live block, as the bit-sum kernels take them.
    let zacc: Acc = BitSum::zero();
    let mut wt = take_raw(&POOL_WT, nblk, [0u64; grid::NB]);
    team::fill(&mut wt[..nblk], 32, |k| grid::weight(lanes * E8::splat(eqs[0][k])));
    // The grid sums of each lane (grid.rs): the Boolean points hold chi(B) with RC, the others the AND of the grids of
    // lanes x + 1 and x + 2. A task takes a lane and an even run of call blocks, whatever U is.
    let nub = bs.len();
    let nrg = (4 * team::width()).div_ceil(25).min(nub / 2).max(1);
    let rcz: [Z; KINDS] = crate::outer::arr::from_fn(|kd| grid::tr_const(rcw[kd]));
    // Carried columns: the blocks of each kind, gathered whatever U is, in tasks of a kind, a run of at most CB blocks
    // and a run of at most CC columns, which return their share of C(z). They come first in the pass.
    const CB: usize = 128;
    const CC: usize = 13;
    let kblocks: Vec<Vec<usize>> =
        (0..KINDS)
            .map(|kd| {
                if f.cols[kd].is_empty() { vec![] } else { (0..nblk).filter(|&k| kind_of(k) == kd).collect() }
            })
            .collect();
    let ctasks: Vec<_> = (0..KINDS)
        .flat_map(|kd| {
            let cols = &f.cols[kd];
            kblocks[kd].chunks(CB).flat_map(move |b| cols.chunks(CC).map(move |c| (b, c)))
        })
        .collect();
    // SAFETY: each task reads w through ld at the places bounded above, and writes its own entries of the pooled tables
    // alone.
    let mut done = team::map(ctasks.len() + 25 * nrg, |t| unsafe {
        let Some(&(blks, cols)) = ctasks.get(t) else {
            let (l, r) = ((t - ctasks.len()) % 25, (t - ctasks.len()) / 25);
            let (b0, b1) = (2 * (nub / 2 * r / nrg), 2 * (nub / 2 * (r + 1) / nrg));
            let mut acc = take(&POOL_ACC, grid::TW, zacc);
            grid::lane(&bs[b0..b1], &wt[b0..b1], l, |k| rcz[kind_of(b0 + k)], &mut acc);
            return (acc, None);
        };
        let (mut w2, mut tt) = ([[0; grid::NB]; CB], [_mm512_setzero_si512(); CB]);
        for (o, &k) in w2.iter_mut().zip(blks) {
            *o = wt[k]
        }
        let mut part = [E8W::zero(); 8];
        for &(col, cc) in cols {
            for (i, &k) in blks.iter().enumerate() {
                tt[i] = grid::tr(ld(w, base(k) + ((col as usize) << lu)))
            }
            let (mut a, mut o) = (zacc, [E8::zero(); 8]);
            grid::add(tt.as_ptr(), &w2[..blks.len().next_multiple_of(2)], &mut a);
            grid::read(&a, &mut o);
            for zb in 0..8 {
                part[zb] += o[zb].mul_wide(E8::splat(cc))
            }
        }
        (Vec::new(), Some(Box::new(part.map(|x| x.reduce()))))
    });
    give_raw(&POOL_WT, wt);
    let mut cz8 = [E8::zero(); 8];
    let gacc: Vec<Vec<Acc>> = done
        .drain(..)
        .filter_map(|(a, p)| {
            if let Some(p) = p {
                for zb in 0..8 {
                    cz8[zb] += p[zb]
                }
                None
            } else {
                Some(a)
            }
        })
        .collect();
    // The z rounds.
    let mut cz = unpack(&cz8);
    for kd in 0..KINDS {
        for &(c, cc) in &f.consts[kd] {
            let s = ekind[kd] * cc;
            for z in 0..64 {
                if c >> z & 1 == 1 {
                    cz[z] += s
                }
            }
        }
    }
    let mut claim = f.claim;
    let z = grid::z_rounds(&gacc, &f.w, &f.lam, &cz, tr, &mut claim);
    for a in gacc {
        give(&POOL_ACC, a)
    }
    let rz = z.rz.clone();
    // The plane pass: on call rows, B folded at r_z, and the products of lanes x+1 and x+2 on the plane grid. Rows are
    // weighted without products: eq(rho, tau) = lanes(rho[..3]) eq(rho[3..3+cb], k) eq(rho[3+cb..], chunk), the fold
    // matrices of block k inside a chunk carry sqrt(eq(rho[3..3+cb], k)) = eq(sqrt(rho[3..3+cb]), k) (sqrt is a field
    // automorphism), a chunk's sums are scaled once, and the lanes' eq comes last.
    let tb = tables();
    let lz = pack(&eq_table(&rz));
    let back = |v: [Z; ED]| E8(crate::outer::arr::map(v, |x| K8(_mm512_permutexvar_epi8(tb.tr, x))));
    let nub = bs.len();
    // Chunks of 2^cb blocks (cb at most 4, dividing the call blocks; the weights factor by row bits, whatever U is).
    let cb = (nub.trailing_zeros() as usize).min(4).min(f.rho.len() - 3);
    let srho: Vec<E> = f.rho[3..3 + cb].iter().map(|&r| crate::outer::bit_claim::sqrt_fast(r)).collect();
    let es = eq_table(&srho);
    let fm: Vec<_> = team::map(1 << cb, |k| fold_mats(&lz, es[k]));
    let echk = &eqs[cb];
    let nchk = nub >> cb;
    let ng = (2 * team::width()).min(nchk).max(1);
    let pq: Vec<Vec<E8>> = team::map(ng, |g| {
        let mut tot = vec![E8::zero(); 5 * NP];
        for chk in nchk * g / ng..nchk * (g + 1) / ng {
            let mut a = [E8W::zero(); 5 * NP];
            grid::plane_chunk(&bs[chk << cb..(chk + 1) << cb], &fm, &mut a);
            let ce = E8::splat(echk[chk]);
            for jj in 0..5 * NP {
                tot[jj] += a[jj].reduce() * ce
            }
        }
        tot
    });
    let pq: Vec<E> =
        (0..5 * NP).map(|j| (pq.iter().fold(E8::zero(), |s, t| s + t[j]) * lanes).hsum()).collect();
    let mut ty = Tabs {
        w: (0..5).map(|x| (0..8).map(|y| if y < 5 { z.w[x + 5 * y] } else { E::ZERO }).collect()).collect(),
        t: (0..5)
            .map(|x| plane_grid(&pq[NP * x..NP * x + NP], crate::outer::arr::from_fn(|y| z.t[x + 5 * y])))
            .collect(),
        p1: vec![E::ZERO; 8],
        p2: vec![E::ZERO; 8],
        k: (0..8).map(|y| if y == 0 { z.w[25] * z.t[25] } else { E::ZERO }).collect(),
    };
    let ry: Vec<E> = (0..3).map(|_| ty.round(tr, &mut claim)).collect();
    // The rows: b'_x = s_x b_x (s_(x+1) s_(x+2) = w_x when no w_x is zero, so that sum_x w_x b_(x+1) b_(x+2) is two
    // products and a square of the stored sums), and the linear part lin = sum_x (w_x + w_(x+3)) b_x + the carried part
    // + the layer's own constant. The first row round is summed in the same pass.
    let ez = eq_table(&rz);
    let ey = eq_table(&ry);
    let wx: [E; 5] = crate::outer::arr::from_fn(|x| ty.w[x][0]);
    let sc = scales(&wx);
    let s = sc.unwrap_or([E::ONE; 5]);
    let si: [E; 5] = {
        let mut v = s.to_vec();
        crate::outer::kernels::batch_inv(&mut v);
        crate::outer::arr::from_fn(|x| v[x])
    };
    let lc: [E8; 5] = crate::outer::arr::from_fn(|x| E8::splat((wx[x] + wx[(x + 3) % 5]) * si[x]));
    let k0 = ey[0] * z.w[25];
    // The fold matrices, in one pooled buffer: the 25 lanes of B, then the carried columns (kind kd's from fco[kd] on).
    let mut fco = [25usize; KINDS + 1];
    for kd in 0..KINDS {
        fco[kd + 1] = fco[kd] + f.cols[kd].len()
    }
    let by: Vec<E> = (0..25)
        .map(|l| s[l % 5] * ey[l / 5])
        .chain(f.cols.iter().flatten().map(|&(_, cc)| k0 * cc))
        .collect();
    let mut fc = take_raw(&POOL_FM, fco[KINDS], [[{ _mm512_setzero_si512() }; ED]; 8]);
    team::fill(&mut fc[..fco[KINDS]], 4, |k| fold_mats(&lz, by[k]));
    let bits = |c: u64| (0..64).filter(|z| c >> z & 1 == 1).map(|z| ez[z]).sum::<E>();
    let kc: [E8; KINDS] = crate::outer::arr::from_fn(|kd| {
        let mut a = k0 * f.consts[kd].iter().map(|&(c, cc)| cc * bits(c)).sum::<E>();
        if call_kind(kd) {
            a += wx[0] * ey[0] * bits(rcw[kd])
        }
        E8::splat(a)
    });
    let w8: [E8; 5] = crate::outer::arr::from_fn(|x| E8::splat(wx[x]));
    let quad = |r: &Row| -> E8 {
        match sc {
            Some(_) => (r[0].mul_wide(r[1]) + r[2].mul_wide(r[3]) + r[4].sq_wide()).reduce(),
            None => {
                let mut q = E8W::zero();
                for x in 0..5 {
                    q += (r[(x + 1) % 5] * r[(x + 2) % 5]).mul_wide(w8[x])
                }
                q.reduce()
            }
        }
    };
    let eval = |lo: &Row, hi: Option<&Row>, e: E| -> (E8W, E8W) {
        let e = E8::splat(e);
        let f0 = quad(lo) + lo[5];
        let fi = match hi {
            Some(h) => quad(&crate::outer::arr::from_fn(|k| lo[k] + h[k])),
            None => quad(lo),
        };
        (f0.mul_wide(e), fi.mul_wide(e))
    };
    // The rows, by tasks of runs of at most RT blocks. One fold matrix at a time goes over the task's blocks, whose
    // words are staged in memory first, so that fold_word's broadcasts are loads.
    const RT: usize = 16;
    // SAFETY: the task reads at most RT blocks of bs, from b0 on, and the loads of w bounded above, and
    // writes o, its own rows.
    let rows_of = |b0: usize, o: &mut [Row]| unsafe {
        let (n, z) = (o.len(), _mm512_setzero_si512());
        let nu = nub.saturating_sub(b0).min(n);
        let (mut xs, mut acc) = ([z; RT], [[z; ED]; RT]);
        for x in 0..5 {
            acc[..nu].fill([z; ED]);
            for y in 0..5 {
                for k in 0..nu {
                    xs[k] = _mm512_permutexvar_epi8(tb.tr, bs[b0 + k][x + 5 * y])
                }
                fence(xs.as_mut_ptr());
                let m = fc[x + 5 * y];
                for k in 0..nu {
                    let r = fold_word(&xs[k], &m);
                    for q in 0..ED {
                        acc[k][q] = x2(acc[k][q], r[q])
                    }
                }
            }
            for k in 0..nu {
                o[k][x] = back(acc[k])
            }
        }
        acc[..n].fill([z; ED]);
        let mut seen = 0u32;
        for k0 in 0..n {
            let kd = kind_of(b0 + k0);
            if seen >> kd & 1 == 1 {
                continue;
            }
            seen |= 1 << kd;
            let (mut at, mut m_k) = ([(0usize, 0usize); RT], 0);
            for k in k0..n {
                if kind_of(b0 + k) == kd {
                    at[m_k] = (k, base(b0 + k));
                    m_k += 1
                }
            }
            for (c, &(col, _)) in f.cols[kd].iter().enumerate() {
                for i in 0..m_k {
                    xs[i] = _mm512_permutexvar_epi8(tb.tr, ld(w, at[i].1 + ((col as usize) << lu)))
                }
                fence(xs.as_mut_ptr());
                let m = fc[fco[kd] + c];
                for i in 0..m_k {
                    let (r, a) = (fold_word(&xs[i], &m), &mut acc[at[i].0]);
                    for q in 0..ED {
                        a[q] = x2(a[q], r[q])
                    }
                }
            }
        }
        for k in 0..n {
            let (r, mut lin) = (&mut o[k], E8W::zero());
            if k < nu {
                for x in 0..5 {
                    lin += r[x].mul_wide(lc[x])
                }
                if sc.is_some() {
                    let p = *r;
                    r[..5].copy_from_slice(&[p[0] + p[2], p[1] + p[3], p[3] + p[4], p[0] + p[4], p[4]])
                }
            } else {
                r[..5].fill(E8::zero())
            }
            r[5] = lin.reduce() + back(acc[k]) + kc[kind_of(b0 + k)];
        }
    };
    let nr = v - 3;
    let mut inv: Vec<E> = f.rho.clone();
    crate::outer::kernels::batch_inv(&mut inv);
    let zero2 = || (E8W::zero(), E8W::zero());
    let add2 = |a: (E8W, E8W), b: (E8W, E8W)| (a.0 + b.0, a.1 + b.1);
    let mut cur = take_raw(&POOL_ROW, nblk, [E8::zero(); 6]);
    let mut nxt = take_raw(&POOL_ROW, nblk.div_ceil(2), [E8::zero(); 6]);
    let per_g = (2 * nblk.div_ceil(2).div_ceil(4 * team::width())).clamp(4, RT);
    let mut sum = team::map_chunks(&mut cur[..nblk], per_g, |c, o| {
        rows_of(c * per_g, o);
        let mut acc = zero2();
        for (k, pr) in o.chunks(2).enumerate() {
            acc = add2(acc, eval(&pr[0], pr.get(1), eqs[1][c * per_g / 2 + k]))
        }
        acc
    })
    .into_iter()
    .fold(zero2(), add2);
    give_raw(&POOL_FM, fc);
    let mut rt = vec![E::ZERO; v];
    let mut n = nblk;
    for i in 0..nr {
        let x = eq_send(
            tr,
            &mut claim,
            inv[3 + i],
            (sum.0.reduce() * lanes).hsum(),
            (sum.1.reduce() * lanes).hsum(),
        );
        rt[3 + i] = x;
        let x8 = E8::splat(x);
        let h = n.div_ceil(2);
        let step = |(q, (o, inp)): (usize, (&mut [Row], &[Row]))| {
            for (y, p) in o.iter_mut().zip(inp.chunks(2)) {
                *y = match p.get(1) {
                    Some(hi) => crate::outer::arr::from_fn(|k| p[0][k] + (p[0][k] + hi[k]) * x8),
                    None => crate::outer::arr::from_fn(|k| p[0][k] + p[0][k] * x8),
                }
            }
            if i + 1 < nr { eval(&o[0], o.get(1), eqs[i + 2][q]) } else { zero2() }
        };
        sum = if h >= 16 {
            let (gq, curr) = (2 * h.div_ceil(2).div_ceil(2 * team::width()).max(2), &cur[..n]);
            team::map_chunks(&mut nxt[..h], gq, |c, o| {
                let mut acc = zero2();
                for (k, op) in o.chunks_mut(2).enumerate() {
                    let q = c * gq / 2 + k;
                    acc = add2(acc, step((q, (op, &curr[4 * q..(4 * q + 4).min(n)]))))
                }
                acc
            })
            .into_iter()
            .fold(zero2(), add2)
        } else {
            nxt[..h].chunks_mut(2).zip(cur[..n].chunks(4)).enumerate().map(step).fold(zero2(), add2)
        };
        core::mem::swap(&mut cur, &mut nxt);
        n = h;
    }
    let cols = cur[0].map(|x| x.to_array());
    give_raw(&POOL_ROW, cur);
    give_raw(&POOL_ROW, nxt);
    let mut t: Vec<[E; 6]> = (0..8).map(|j| crate::outer::arr::from_fn(|k| cols[k][j])).collect();
    let quad1 = |r: &[E; 6]| match sc {
        Some(_) => r[0] * r[1] + r[2] * r[3] + r[4].sq(),
        None => (0..5).map(|x| wx[x] * r[(x + 1) % 5] * r[(x + 2) % 5]).sum::<E>(),
    };
    for i in 0..3 {
        let eqr = eq_table(&f.rho[i + 1..3]);
        let (mut t0, mut ti) = (E::ZERO, E::ZERO);
        for (p, &ew) in t.chunks(2).zip(&eqr) {
            t0 += ew * (quad1(&p[0]) + p[0][5]);
            ti += ew * quad1(&crate::outer::arr::from_fn(|k| p[0][k] + p[1][k]));
        }
        let x = eq_send(tr, &mut claim, inv[i], t0, ti);
        rt[i] = x;
        t = t.chunks(2).map(|p| crate::outer::arr::from_fn(|k| p[0][k] + x * (p[0][k] + p[1][k]))).collect();
    }
    let r = t[0];
    let b: [E; 5] = match sc {
        Some(_) => {
            let (b4, b0, b3) = (r[4], r[3] + r[4], r[2] + r[4]);
            let bp = [b0, r[1] + b3, r[0] + b0, b3, b4];
            crate::outer::arr::from_fn(|x| bp[x] * si[x])
        }
        None => crate::outer::arr::from_fn(|x| r[x]),
    };
    tr.send_e(&b);
    Out { rz, ry, rt, b, wx, claim }
}
