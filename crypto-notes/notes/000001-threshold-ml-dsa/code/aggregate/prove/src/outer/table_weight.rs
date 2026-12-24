//! The provers' view of the stack, and the opening's weight from it (aggregate-proof-system.md section 7,
//! step 7, and moraine-tree.md section 2, step 5).
//!
//! Pairs: the stack as expanded (table, template, R, C) pairs, whatever form the term list has. TableWeight:
//! m1 Tab(rx, rs, table; y) of one table, added into a buffer in physical order. add also adds m2 times the
//! inner format's statement weights and writes the listed blocks alone; add_two serves the outer proof. By
//! the pairs, Tab(rx, rs, table; c + 64 C) = sum over the table's pairs (j, R, C) of tv_j(c) eq(rx high, R),
//! where tv_j(c) = sum over the template's entries (sel, x, c, e) of eq(rs, sel) eq(rx low, x) e.
#![allow(
    clippy::type_complexity,
    reason = "short-lived tuples of indices and values, each used in one place"
)]
use super::layout::Layout;
use super::opening::BLOCK;
use super::terms::RB;
use super::terms::Terms;
use super::tower::Lam;
use crate::outer::field::*;
use crate::outer::pool::Shared;
use crate::outer::simd::E8;
use e2::field::E as E2;
use gf128::outer as e2;
use rayon::prelude::*;

/// The stack as expanded (table, template, R, C) pairs, whatever form its terms have: a template is sparse
/// over (matrix, the low rb bits of the row, the 6 bits of the logical column), with R = x >> rb and C = y >>
/// 6. Templates with fewer row bits are split into variants, so that one rb serves the whole stack.
#[derive(Clone, Debug)]
pub struct Pairs {
    /// The row bits of every template.
    pub rb: usize,
    /// The (mu, m) of each table.
    pub dims: Vec<(usize, usize)>,
    /// The entries (matrix, low row bits, column bits, coefficient) of each template, sorted by (matrix,
    /// row), without zeros.
    pub tpls: Vec<Vec<(u8, u8, u8, E)>>,
    /// The pairs (table, template, R, C), sorted by table, then template.
    pub pairs: Vec<(u32, u32, u32, u32)>,
}
impl Pairs {
    /// The pairs from templates, each with its own row bits, and pairs (table, template, R, C, coefficient)
    /// of those templates: each stands for the coefficient times the template at (R, C).
    pub fn new(
        dims: Vec<(usize, usize)>,
        tpls: &[(usize, Vec<(u8, u8, u8, E)>)],
        pairs: impl Iterator<Item = (u32, u32, u32, u32, E)>,
    ) -> Pairs {
        // What check_form asks of a template entry: matrix below 4, row below 2^tb and column below 64.
        assert!(
            tpls.iter().all(|(tb, t)| *tb <= 8
                && t.iter().all(|&(sel, x, c, _)| sel < 4 && (x as usize) < 1 << *tb && c < 64)),
            "a template entry outside sel < 4, row < 2^tb, column < 64"
        );
        let rb = tpls.iter().map(|t| t.0).max().unwrap_or(RB);
        // Variant (s, k) of template j: its rows moved by s << rb_j and its entries times k, made on demand.
        let mut vid: crate::det::HashMap<(u32, u32, [u64; ED]), u32> = Default::default();
        let mut out_t: Vec<Vec<(u8, u8, u8, E)>> = Vec::new();
        let mut out_p: Vec<(u32, u32, u32, u32)> = pairs
            .filter(|x| !x.4.is_zero())
            .map(|(ty, j, r, c, k)| {
                let tb = tpls[j as usize].0;
                let s = r & ((1 << (rb - tb)) - 1);
                let id = *vid.entry((j, s, k.0)).or_insert_with(|| {
                    let mut v: Vec<(u8, u8, u8, E)> = tpls[j as usize]
                        .1
                        .iter()
                        .map(|&(sel, x, c, e)| {
                            (sel, (s << tb) as u8 | x, c, if k == E::ONE { e } else { e * k })
                        })
                        .collect();
                    v.sort_by_key(|e| (e.0, e.1, e.2));
                    out_t.push(v);
                    out_t.len() as u32 - 1
                });
                (ty, id, r >> (rb - tb), c)
            })
            .collect();
        out_p.par_sort_unstable();
        Pairs { rb, dims, tpls: out_t, pairs: out_p }
    }
    /// The pairs of a term list.
    pub fn from_terms(t: &Terms) -> Pairs {
        let tpls: Vec<(usize, Vec<(u8, u8, u8, E)>)> = t
            .tpls
            .iter()
            .map(|x| (x.rb as usize, x.ents.iter().map(|e| (e.sel, e.r, e.c, E(e.e))).collect()))
            .collect();
        let pairs: Vec<(u32, u32, u32, u32, E)> = t
            .terms
            .par_iter()
            .flat_map_iter(|x| {
                let (ty, j, k) = (x.ty, x.tpl, x.coef());
                x.run.pairs().map(move |(r, c)| (ty, j, r, c, k))
            })
            .collect();
        Pairs::new(t.dims.iter().map(|d| (d.mu, d.m)).collect(), &tpls, pairs.into_iter())
    }
    /// The range of each table's pairs.
    pub fn ranges(&self) -> Vec<core::ops::Range<usize>> {
        (0..self.dims.len())
            .map(|ty| {
                let a = self.pairs.partition_point(|p| (p.0 as usize) < ty);
                let b = self.pairs.partition_point(|p| (p.0 as usize) <= ty);
                a..b
            })
            .collect()
    }
}

/// The prepared weight of one table. Its fields are private, since add writes at the addresses that new
/// listed and checked.
pub(crate) struct TableWeight {
    /// The table's layout.
    lay: Layout,
    /// The blocks of BLOCK words that the weight touches (matrix entries and the statement region), sorted.
    blocks: Vec<u32>,
    /// For each bank: octets (template, first of eight consecutive column instances, the eight row
    /// instances), whose eight words of a column are one vector.
    octs: Vec<Vec<(u32, u32, [u32; 8])>>,
    /// For each bank: single pairs (template, R, C).
    singles: Vec<Vec<(u32, u32, u32)>>,
    /// The templates that the table uses.
    tpls: Vec<u32>,
    /// The columns of each of those templates that have entries.
    cols: Vec<Vec<u8>>,
}
impl TableWeight {
    /// The weight of table ty in its layout. It panics unless the layout is valid and the table's template
    /// columns lie below 64, so that every address that add writes (64 C + x of the table's pairs, and the
    /// statement region) lies below 2^mu.
    pub(crate) fn new(p: &Pairs, ty: usize, lay: Layout) -> TableWeight {
        assert_eq!(p.dims[ty], (lay.mu, lay.m()), "the layout of the type");
        // The columns are checked below: one of 64 or more would name a word of a later instance, which can
        // lie past the buffer's end or in another bank, whose words another task writes.
        assert!(lay.valid(), "the layout of the type is valid");
        assert!(lay.lu >= 3, "eight consecutive column instances are one E8");
        let rg = p.ranges()[ty].clone();
        let ps = &p.pairs[rg];
        let mut tpls: Vec<u32> = ps.iter().map(|x| x.1).collect();
        tpls.sort_unstable();
        tpls.dedup();
        let cols: Vec<Vec<u8>> = tpls
            .iter()
            .map(|&j| {
                let mut c: Vec<u8> = p.tpls[j as usize].iter().map(|e| e.2).collect();
                c.sort_unstable();
                c.dedup();
                c
            })
            .collect();
        assert!(cols.iter().flatten().all(|&x| x < 64), "a template column outside 0..64");
        let nbank = 1usize << (lay.mu - 6 - lay.lu);
        let mut banks: Vec<Vec<(u32, u32, u32)>> = vec![Vec::new(); nbank];
        for &(_, j, r, c) in ps {
            banks[c as usize >> lay.lu].push((tpls.binary_search(&j).unwrap() as u32, c, r))
        }
        let (octs, singles): (Vec<_>, Vec<_>) = banks
            .into_par_iter()
            .map(|mut v| {
                v.sort_unstable();
                let (mut o, mut s) = (Vec::new(), Vec::new());
                let mut i = 0;
                while i < v.len() {
                    // One template and one aligned group of eight column instances: octets are taken while
                    // every offset has a pair.
                    let (k, g) = (v[i].0, v[i].1 >> 3);
                    let mut e = i;
                    while e < v.len() && (v[e].0, v[e].1 >> 3) == (k, g) {
                        e += 1
                    }
                    let mut by: [Vec<u32>; 8] = Default::default();
                    for x in &v[i..e] {
                        by[(x.1 & 7) as usize].push(x.2)
                    }
                    while by.iter().all(|b| !b.is_empty()) {
                        o.push((k, g << 3, core::array::from_fn(|t| by[t].pop().unwrap())))
                    }
                    for (t, b) in by.iter().enumerate() {
                        for &r in b {
                            s.push((k, r, g << 3 | t as u32))
                        }
                    }
                    i = e;
                }
                (o, s)
            })
            .unzip();
        let mut blocks: Vec<u32> = ps
            .par_iter()
            .flat_map_iter(|&(_, j, _, c)| {
                let cs = &cols[tpls.binary_search(&j).unwrap()];
                cs.iter().map(move |&x| (lay.phys(64 * c as usize + x as usize) / BLOCK) as u32)
            })
            .collect();
        blocks.extend((0..1usize << lay.sl).map(|i| (lay.phys(lay.stmt(i)) / BLOCK) as u32));
        blocks.par_sort_unstable();
        blocks.dedup();
        TableWeight { lay, blocks, octs, singles, tpls, cols }
    }
    /// The blocks of BLOCK words that add writes, sorted.
    pub(crate) fn blocks(&self) -> &[u32] {
        &self.blocks
    }
    /// Zeroes the listed blocks of om and adds m1 Tab(rx, rs, table; .) and m2 times the statement's weights.
    /// It panics unless om has 2^mu / 8 elements, rx the table's m coordinates, rs two and tau stmt_chals.
    pub fn add(&self, p: &Pairs, rx: &[E], rs: &[E], m1: E, tau: &[E], m2: E, om: &mut [E8]) {
        let lay = self.lay;
        assert_eq!(om.len() * 8, 1 << lay.mu);
        assert_eq!(rx.len(), lay.m());
        assert_eq!(rs.len(), 2, "rs has two coordinates");
        assert_eq!(tau.len(), super::rows::stmt_chals(&lay), "tau has stmt_chals coordinates");
        let o = Shared(om.as_mut_ptr());
        self.blocks
            .par_iter()
            // SAFETY: new listed only blocks of words below 2^mu, and BLOCK divides 2^mu, so each block lies
            // inside om (asserted above); the blocks are distinct, so each task zeroes its own.
            .for_each(|&b| unsafe { core::ptr::write_bytes(o.at(b as usize * BLOCK / 8), 0, BLOCK / 8) });
        let es = eq_table(rs);
        let el = eq_table(&rx[..p.rb]);
        let eh = eq_table(&rx[p.rb..]);
        let esl: Vec<E> = (0..4 << p.rb).map(|k| m1 * es[k >> p.rb] * el[k & ((1 << p.rb) - 1)]).collect();
        let tv: Vec<[E; 64]> = self
            .tpls
            .par_iter()
            .map(|&j| {
                let mut v = [E::ZERO; 64];
                for &(s, x, c, e) in &p.tpls[j as usize] {
                    let w = esl[(s as usize) << p.rb | x as usize];
                    v[c as usize] += if e == E::ONE {
                        w
                    } else if e.is_k() {
                        w.mul_k(e.0[0])
                    } else {
                        w * e
                    }
                }
                v
            })
            .collect();
        self.octs.par_iter().zip(&self.singles).for_each(|(oc, si)| {
            for &(k, c0, rs8) in oc {
                let l8 = E8::from_slice(&rs8.map(|r| eh[r as usize]));
                let (v, cs) = (&tv[k as usize], &self.cols[k as usize]);
                for &x in cs {
                    let y = lay.phys(64 * c0 as usize + x as usize);
                    // SAFETY: c0 is a column instance of this bank and x < 64 (new's asserts), so y < 2^mu
                    // and y / 8 is an element of om; the words of one bank are written by this task alone.
                    unsafe {
                        let t = o.at(y / 8);
                        *t += l8 * E8::splat(v[x as usize])
                    }
                }
            }
            for &(k, r, c) in si {
                let (v, cs, l) = (&tv[k as usize], &self.cols[k as usize], eh[r as usize]);
                for &x in cs {
                    // SAFETY: as for the octets: the address lies below 2^mu and in this task's bank.
                    unsafe { add_at(o, lay.phys(64 * c as usize + x as usize), v[x as usize] * l) }
                }
            }
        });
        let low = super::rows::stmt_low(tau).map(|x| x * m2);
        for (j, h) in eq_table(&tau[2..]).into_iter().enumerate() {
            for i in 0..8 {
                // SAFETY: j < 2^(sl - 3) (tau's length, asserted above), so 8 j + i < 2^sl is a word of the
                // statement, whose physical address lies below 2^mu in a valid layout; no task runs any more.
                unsafe { add_at(o, lay.phys(lay.stmt(8 * j + i)), low[i] * h) }
            }
        }
    }
}
impl TableWeight {
    /// Adds m1 lam(Tab(rx, rs, table; .)) to a dense weight over the field of two words. lam is linear over
    /// that field, so it is applied to the templates' entries alone.
    pub(crate) fn add_two(
        &self,
        p: &Pairs,
        rx: &[E2],
        rs: &[E2],
        m1: E2,
        lam: &Lam,
        om: &mut [e2::simd::E8],
    ) {
        use e2::field::eq_table;
        use e2::simd::E8;
        use e2::simd::K8;
        let lay = self.lay;
        assert!(om.len() * 8 == 1 << lay.mu && rx.len() == lay.m() && rs.len() == 2);
        let es = eq_table(rs);
        let (el, eh) = (eq_table(&rx[..p.rb]), eq_table(&rx[p.rb..]));
        let esl: Vec<E2> = es.iter().flat_map(|&s| el.iter().map(move |&l| m1 * s * l)).collect();
        let tv: Vec<[E2; 64]> = (self.tpls.par_iter())
            .map(|&j| {
                let mut v = [E2::ZERO; 64];
                for &(s, x, c, e) in &p.tpls[j as usize] {
                    let w = esl[(s as usize) << p.rb | x as usize];
                    v[c as usize] += if e.is_k() { w.mul_k(e.0[0]) } else { w * lam.of(e) }
                }
                v
            })
            .collect();
        // A bank's words are one run of addresses, so each task holds its own part of om.
        let words = 64 << lay.lu;
        let at = |c: u32, x: u8| lay.phys(64 * c as usize + x as usize) % words;
        let add = |o: &mut [E8], singles: &[(u32, u32, u32)]| {
            for &(k, r, c) in singles {
                for &x in &self.cols[k as usize] {
                    let (y, e) = (at(c, x), tv[k as usize][x as usize] * eh[r as usize]);
                    o[y / 8] += E8(e
                        .0
                        .map(|w| K8(aggregate_simd::isa::_mm512_maskz_set1_epi64(1 << (y % 8), w as i64))))
                }
            }
        };
        // A few neighbouring banks hold a third of the pairs, so each bank is a task and a long list is
        // summed in runs.
        let banks = om.par_chunks_mut(words / 8).zip(&self.octs).zip(&self.singles);
        banks.with_max_len(1).for_each(|((o, octs), singles)| {
            for &(k, c, rs8) in octs {
                let l8 = E8::from_slice(&rs8.map(|r| eh[r as usize]));
                for &x in &self.cols[k as usize] {
                    o[at(c, x) / 8] += l8 * E8::splat(tv[k as usize][x as usize])
                }
            }
            if singles.len() <= RUN {
                return add(o, singles);
            }
            let o = std::sync::Mutex::new(o);
            singles.par_chunks(RUN).for_each(|run| {
                let mut sum = vec![E8::zero(); words / 8];
                add(&mut sum, run);
                o.lock().expect("no sum panics").iter_mut().zip(sum).for_each(|(o, x)| *o += x)
            })
        });
    }
}
/// The most pairs of a bank that one task adds.
const RUN: usize = 1024;
/// Adds e at word y of a buffer of vectors, whose limbs lie apart within each vector.
///
/// # Safety
/// o points to a buffer of more than y / 8 vectors, and no other task reads or writes vector y / 8 meanwhile.
#[inline(always)]
unsafe fn add_at(o: Shared<E8>, y: usize, e: E) {
    // SAFETY: the caller's duty (# Safety above).
    unsafe {
        let p = o.at(y / 8) as *mut u64;
        for l in 0..ED {
            *p.add(8 * l + y % 8) ^= e.0[l]
        }
    }
}
