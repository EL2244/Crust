//! The run that writes a circuit's witness.
use super::layout::ANDS;
use super::layout::COLS;
use super::layout::Layout;
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
pub use circuits::outer::context::*;
use rayon::prelude::*;
use std::sync::Arc;

/// The context that writes a witness.
pub type Wit = Exec<true>;
/// The start and the end of a witness run.
pub trait WitRecord: Sized {
    /// Starts a run of circuit `c`. It checks that the plan's places lie inside the buffers and apart.
    ///
    /// # Safety
    /// No two pieces of one `par_each` name one statement word. No context is moved into or out of the closure
    /// of a `par_each`, or used after it returns. The context is not swapped with that of another run, so a run
    /// nests no other. Code that leaves the recorded circuit panics before it writes out of place.
    unsafe fn new(c: &Arc<Circuit>) -> Self;
    /// The witness, with its calls filled in, and the values of the rows.
    fn finish(self) -> Trace;
}
/// Whether the plan's places lie inside the buffers, apart from each other and from the statement. The fields
/// of a circuit are public, so this is checked again for each witness.
fn plan_fits(c: &Circuit) -> bool {
    let (lay, p) = (c.lay, &c.plan);
    p.lay == Some(lay) && lay.valid() && lay.mu <= 32 && places_fit(&lay, p).unwrap_or(false)
}
fn places_fit(lay: &Layout, p: &Plan) -> Option<bool> {
    fn take(seen: &mut [u64], n: usize, a: usize) -> bool {
        if a >= n || seen[a / 64] >> (a % 64) & 1 == 1 {
            return false;
        }
        seen[a / 64] |= 1 << (a % 64);
        true
    }
    let pow = |b: usize| u32::try_from(b).ok().and_then(|b| 1usize.checked_shl(b));
    let (n, step, stmts) = (pow(lay.mu)?, ANDS.checked_mul(pow(lay.lu)?)?, pow(lay.sl)?);
    let mut words = vec![0u64; n.div_ceil(64)];
    let words_ok = (0..stmts).all(|i| take(&mut words, n, lay.phys(lay.stmt(i))))
        && p.wire.iter().all(|&a| take(&mut words, n, a as usize))
        && p.and.iter().all(|&a| {
            (0..3).all(|k| (a as usize).checked_add(k * step).is_some_and(|x| take(&mut words, n, x)))
        });
    drop(words);
    // Rows have bit 4 clear and groups have it set, so the two never meet.
    let (rows, groups_n, calls_n) = (pow(lay.m())?, pow(lay.mi)?, lay.calls());
    let mut plain = vec![0u64; rows.div_ceil(64)];
    let mut groups = vec![0u64; groups_n.div_ceil(64)];
    let mut calls = vec![0u64; calls_n.div_ceil(64)];
    Some(
        words_ok
            && p.row.iter().all(|&x| x >> 4 & 1 == 0 && take(&mut plain, rows, x as usize))
            && p.group.iter().all(|&g| take(&mut groups, groups_n, g as usize))
            && p.call.iter().all(|&u| take(&mut calls, calls_n, u as usize)),
    )
}
impl WitRecord for Wit {
    unsafe fn new(c: &Arc<Circuit>) -> Self {
        let lay = c.lay;
        assert!(c.plan.lay == Some(lay), "the circuit has no plan for its layout");
        assert!(
            plan_fits(c),
            "the circuit's plan does not fit its layout (places outside the buffers, or shared)"
        );
        let mut w = Buf::<u64>::pooled(1 << lay.mu);
        let mut rows: [Buf<E>; 3] = core::array::from_fn(|_| Buf::pooled(1 << lay.m()));
        // The columns of calls are written at the end. The rest of w and the row blocks in occ start at zero.
        let (u, nb) = (lay.u(), lay.nb);
        rayon::join(
            || {
                w.par_chunks_mut(u.max(512)).enumerate().for_each(|(k, ch)| {
                    if u < 512 || k / COLS >= nb {
                        ch.fill(0)
                    }
                })
            },
            || {
                rows.par_iter_mut().enumerate().for_each(|(k, r)| {
                    r.par_chunks_mut(32).with_min_len(128).zip(&c.plan.occ).for_each(|(x, &o)| {
                        let o = o >> (4 * (k / 2));
                        for g in 0..4 {
                            if o >> g & 1 == 1 {
                                x[8 * g..8 * g + 8].fill(E::ZERO)
                            }
                        }
                    })
                })
            },
        );
        let mut inp: Vec<[u64; 25]> =
            (0..lay.calls()).into_par_iter().with_min_len(256).map(|_| [0; 25]).collect();
        let rec = Rec {
            ci: Shared(Arc::as_ptr(c) as *mut u8),
            w: Shared(w.ptr()),
            inp: Shared(inp.as_mut_ptr()),
            rows: core::array::from_fn(|k| Shared(rows[k].ptr())),
            at: Pos::default(),
            ev: 0,
            end: c.plan.end,
        };
        // SAFETY: rec points to c and to buffers of its layout's sizes, which Own keeps untouched until
        // finish. plan_fits holds, and the other duties are the caller's.
        let mut s = unsafe { Self::piece(rec) };
        // SAFETY: these are the circuit and the buffers into which rec points.
        unsafe { s.set_own(Own { c: c.clone(), w, inp, rows }) };
        s
    }
    fn finish(mut self) -> Trace {
        // SAFETY: finish takes the context by value, so it does not run again.
        let Own { c, mut w, inp, rows } =
            unsafe { self.take_own() }.expect("finish on the context made by new");
        assert!(
            self.rec().at == c.plan.end && self.rec().ev == c.sites.len(),
            "the witness run left the recorded circuit: {:?} against {:?}",
            self.rec().at,
            c.plan.end
        );
        let lay = c.lay;
        super::trace::write_calls(&lay, |n| inp.get(n), &mut w);
        w[lay.phys(lay.one())] = 1;
        Trace { lay, w, rows, err: self.err, occ: c.plan.occ.clone() }
    }
}
/// The witness of one circuit.
pub struct Trace {
    /// The layout.
    pub lay: Layout,
    /// The witness, in physical order.
    pub w: Buf<u64>,
    /// The values of the first three matrices' rows. The blocks outside `occ` hold arbitrary values.
    pub rows: [Buf<E>; 3],
    /// The first check that failed.
    pub err: Option<&'static str>,
    /// The blocks of rows that hold values.
    pub occ: Vec<u8>,
}
impl Trace {
    /// The row values as slices.
    pub fn row_values(&self) -> [&[E]; 3] {
        [&self.rows[0], &self.rows[1], &self.rows[2]]
    }
}
