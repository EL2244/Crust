//! Term lists: the matrices of a stack in closed form (aggregate-proof-system.md section 6). Every matrix of
//! the stack is a sum of terms,
//!
//! ```text
//! Tab(P) = sum over terms of eq(P.tab, tab) coef TV[template] sum_(i<len) eq(row[rb..], R0 + sr i) eq(col[6..], C0 + sc i),
//! ```
//!
//! where a template is a sparse block over the selector, the low rb row bits and the six low column bits, and
//! a run (R0, sr, C0, sc, len) is a list of pairs of instances. A run's value sums over all higher
//! coordinates of the stack, so the padding of a table needs no factor of its own and the value is
//! multilinear by definition.
//!
//! A list comes from the caller (the prover extracts it, or reads a pinned one) and is trusted only once it
//! is checked: check_r_refs expands it and compares the entries with the explicit matrices, and eval is the
//! plain evaluator.
use super::context::Circuit;
use super::layout::Stack;
use crate::det::HashMap;
use crate::outer::field::*;

/// The row bits of a circuit's templates: 16 plain rows and a group, or 32 linear rows, of one row instance.
pub const RB: usize = 5;
/// The row bits that the templates of a fixed table may have.
pub const RB_DATA: usize = 6;
/// The column bits of every template: the 64 columns of an instance.
pub const CB: usize = 6;

/// One entry of a template.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ent {
    /// The matrix: 0 to 3.
    pub sel: u8,
    /// The row, below 2^rb.
    pub r: u8,
    /// The column, below 64.
    pub c: u8,
    /// The coefficient's limbs.
    pub e: [u64; ED],
}
impl Ent {
    /// The coefficient.
    pub fn e(&self) -> E {
        E(self.e)
    }
}
/// A sparse block of 2^rb rows, 64 columns and four matrices, with its entries strictly increasing in (sel,
/// r, c) and no zero coefficient.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Template {
    /// The row bits: 5 or 6.
    pub rb: u8,
    /// The entries.
    pub ents: Vec<Ent>,
}

/// The pairs of instances (r0 + sr i, c0 + sc i) for i < len.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Run {
    /// The first row instance.
    pub r0: u32,
    /// The step of the row instance.
    pub sr: u32,
    /// The first column instance.
    pub c0: u32,
    /// The step of the column instance.
    pub sc: u32,
    /// The number of pairs, at least one.
    pub len: u32,
}
impl Run {
    /// The run of one pair.
    pub fn point(r: u32, c: u32) -> Self {
        Self { r0: r, sr: 0, c0: c, sc: 0, len: 1 }
    }
    /// The pairs, in order.
    pub fn pairs(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        (0..self.len).map(move |i| (self.r0 + self.sr * i, self.c0 + self.sc * i))
    }
}
/// A template on a run, times a coefficient.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Term {
    /// The table.
    pub ty: u32,
    /// The index of the template.
    pub tpl: u32,
    /// The run.
    pub run: Run,
    /// The coefficient's limbs (1 unless the template stands for a multiple of itself).
    pub coef: [u64; ED],
}
impl Term {
    /// The coefficient.
    pub fn coef(&self) -> E {
        E(self.coef)
    }
}
/// The dimensions of a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dim {
    /// The column bits.
    pub mu: usize,
    /// The row bits.
    pub m: usize,
    /// The row bits of its templates.
    pub rb: usize,
}
/// A term list: the closed form of the matrices of a stack.
#[derive(Clone, Debug, PartialEq)]
pub struct Terms {
    /// The stack.
    pub st: Stack,
    /// The dimensions of each table, 2^lty of them.
    pub dims: Vec<Dim>,
    /// The templates.
    pub tpls: Vec<Template>,
    /// The terms, strictly increasing.
    pub terms: Vec<Term>,
}

/// The explicit entries (matrix, row, logical column, coefficient) of a circuit, summed, sorted and without
/// zeros.
pub fn entries(c: &Circuit) -> Vec<(u8, u32, u32, E)> {
    let mut v: Vec<(u8, u32, u32, E)> = Vec::new();
    for (sel, m) in c.mats.iter().enumerate() {
        for x in 0..m.rows() {
            for &(y, e) in m.row(x) {
                v.push((sel as u8, x as u32, y, e))
            }
        }
    }
    sum_sorted(v)
}
/// Entries sorted by place, with the entries at one place summed and zeros dropped.
pub fn sum_sorted(mut v: Vec<(u8, u32, u32, E)>) -> Vec<(u8, u32, u32, E)> {
    use rayon::prelude::*;
    // The order among entries at one place does not matter, since they are summed.
    if !v.is_sorted_by_key(|t| (t.0, t.1, t.2)) {
        v.par_sort_unstable_by_key(|t| (t.0, t.1, t.2))
    }
    v.dedup_by(|t, l| {
        let same = (l.0, l.1, l.2) == (t.0, t.1, t.2);
        if same {
            l.3 += t.3
        }
        same
    });
    v.retain(|t| !t.3.is_zero());
    v
}

/// The most terms that a list may have.
pub const MAX_TERMS: usize = 1 << 22;
/// The most template entries that a list may have.
pub const MAX_ENTRIES: usize = 1 << 22;
/// The most entries that a list may stand for (the sum over terms of len times the template's entries),
/// checked before anything expands it. The key does not bound it: it holds the matrices' words, and a list's
/// terms may cancel.
pub const MAX_EXPANDED: u64 = 1 << 26;

impl Terms {
    /// Checks that the list states these circuits, one for each table: its form, and for each table the
    /// entries that its terms expand to against the circuit's explicit entries. The error names the first
    /// table that differs.
    pub fn check_r_refs(&self, circs: &[&Circuit]) -> Result<(), String> {
        use rayon::prelude::*;
        if circs.len() != self.dims.len() {
            return Err("type count".into());
        }
        self.check_form()?;
        // The terms of each table, found once.
        let mut at = vec![0usize; circs.len() + 1];
        for t in &self.terms {
            at[t.ty as usize + 1] += 1
        }
        for i in 0..circs.len() {
            at[i + 1] += at[i]
        }
        let r: Vec<Result<(), String>> = (0..circs.len())
            .into_par_iter()
            .map(|ty| {
                let c = circs[ty];
                let d = self.dims[ty];
                if (d.mu, d.m) != (c.lay.mu, c.lay.m()) {
                    return Err(format!("type {ty}: dimensions"));
                }
                let (a, b) =
                    rayon::join(|| self.expand_terms(&self.terms[at[ty]..at[ty + 1]]), || entries(c));
                if a.len() != b.len() {
                    return Err(format!(
                        "type {ty}: {} entries expanded, {} in the matrices",
                        a.len(),
                        b.len()
                    ));
                }
                if let Some(i) = (0..a.len()).find(|&i| a[i] != b[i]) {
                    return Err(format!("type {ty}: entry {i}: {:?} against {:?}", a[i], b[i]));
                }
                Ok(())
            })
            .collect();
        r.into_iter().collect()
    }
    /// The explicit entries that some terms of one table stand for, summed and sorted.
    fn expand_terms(&self, ts: &[Term]) -> Vec<(u8, u32, u32, E)> {
        let mut v = Vec::new();
        for t in ts {
            let tp = &self.tpls[t.tpl as usize];
            let k = t.coef();
            for (r, c) in t.run.pairs() {
                for e in &tp.ents {
                    v.push((e.sel, r << tp.rb | e.r as u32, c << CB | e.c as u32, e.e() * k))
                }
            }
        }
        sum_sorted(v)
    }
    /// What every list must satisfy before anything evaluates it: one table for each code, each inside the
    /// stack with rb 5 or 6; templates with rb 5 or 6, and entries strictly increasing in (sel, r, c) with
    /// sel < 4, r < 2^rb, c < 64 and no zero coefficient; terms strictly increasing, of known tables and
    /// templates of the table's rb, each run with len >= 1, steps not both 0 unless len = 1, and its last
    /// pair inside the table; at most 2^30 pairs and MAX_EXPANDED entries in all.
    pub fn check_form(&self) -> Result<(), String> {
        let st = &self.st;
        if st.lty > 16 || st.mu > 29 || st.m > 30 || st.m < 6 || self.dims.len() != 1 << st.lty {
            return Err("stack".into());
        }
        for (ty, d) in self.dims.iter().enumerate() {
            if !(d.rb == RB || d.rb == RB_DATA) || d.mu > st.mu || d.m > st.m || d.mu < CB || d.m < d.rb {
                return Err(format!("type {ty}: dimensions"));
            }
        }
        for (j, tp) in self.tpls.iter().enumerate() {
            if !(tp.rb as usize == RB || tp.rb as usize == RB_DATA) || tp.ents.is_empty() {
                return Err(format!("template {j}: rb or empty"));
            }
            if tp
                .ents
                .iter()
                .any(|e| e.sel >= 4 || e.r as usize >> tp.rb != 0 || e.c >= 64 || e.e().is_zero())
            {
                return Err(format!("template {j}: an entry out of range"));
            }
            if tp.ents.windows(2).any(|w| (w[0].sel, w[0].r, w[0].c) >= (w[1].sel, w[1].r, w[1].c)) {
                return Err(format!("template {j}: entries not strictly increasing"));
            }
        }
        if self.terms.windows(2).any(|w| w[0] >= w[1]) {
            return Err("terms not strictly increasing".into());
        }
        let (mut pairs, mut expanded) = (0u64, 0u64);
        for t in &self.terms {
            let Some(d) = self.dims.get(t.ty as usize) else {
                return Err("term of no type".into());
            };
            let Some(tp) = self.tpls.get(t.tpl as usize) else {
                return Err("term of no template".into());
            };
            if tp.rb as usize != d.rb {
                return Err(format!("type {}: a template of other row bits", t.ty));
            }
            let r = &t.run;
            if r.len == 0
                || (r.len > 1 && r.sr == 0 && r.sc == 0)
                || (r.len == 1 && (r.sr, r.sc) != (0, 0))
                || t.coef().is_zero()
            {
                return Err(format!("type {}: a bad run or coefficient", t.ty));
            }
            let last = (
                r.r0 as u64 + r.sr as u64 * (r.len as u64 - 1),
                r.c0 as u64 + r.sc as u64 * (r.len as u64 - 1),
            );
            if last.0 >> (d.m - d.rb) != 0 || last.1 >> (d.mu - CB) != 0 {
                return Err(format!("type {}: a run leaves the type", t.ty));
            }
            pairs += r.len as u64;
            expanded += r.len as u64 * tp.ents.len() as u64;
        }
        if pairs > 1 << 30 {
            return Err("too many pairs".into());
        }
        if expanded > MAX_EXPANDED {
            return Err("the expansion is too large".into());
        }
        if self.terms.len() > MAX_TERMS || self.tpls.iter().map(|t| t.ents.len()).sum::<usize>() > MAX_ENTRIES
        {
            return Err("too many terms or template entries".into());
        }
        Ok(())
    }
    /// Tab at a point of the stack (columns, rows, selector, table): the plain evaluator.
    pub fn eval(&self, p: &[E]) -> E {
        let st = &self.st;
        assert_eq!(p.len(), st.vars());
        let (pc, pr, ps, pt) = (
            &p[..st.mu],
            &p[st.mu..st.mu + st.m],
            &p[st.mu + st.m..st.mu + st.m + 2],
            &p[st.mu + st.m + 2..],
        );
        let (ec, eb, es, et) = (eq_table(&pc[..CB]), eq_table(&pc[CB..]), eq_table(ps), eq_table(pt));
        let mut rt: HashMap<usize, (Vec<E>, Vec<E>)> = HashMap::default();
        for rb in self.dims.iter().map(|d| d.rb).chain(self.tpls.iter().map(|t| t.rb as usize)) {
            rt.entry(rb).or_insert_with(|| (eq_table(&pr[..rb]), eq_table(&pr[rb..])));
        }
        let mut tau: Vec<Option<E>> = vec![None; self.tpls.len()];
        let mut s = E::ZERO;
        for t in &self.terms {
            let f = et[t.ty as usize];
            if f.is_zero() {
                continue;
            }
            let tp = &self.tpls[t.tpl as usize];
            let (er, ea) = &rt[&(tp.rb as usize)];
            let tv = *tau[t.tpl as usize].get_or_insert_with(|| tpl_val(tp, &ec, er, &es));
            let rv = run_val(&t.run, ea, &eb);
            s += f * tv * t.coef() * rv;
        }
        s
    }
}
/// TV of a template from the tables of eq at the low columns, the low rows and the selector.
pub fn tpl_val(t: &Template, ec: &[E], er: &[E], es: &[E]) -> E {
    let (mut acc, mut g, mut cur) = (E::ZERO, usize::MAX, E::ZERO);
    for e in &t.ents {
        let k = (e.sel as usize) << 8 | e.r as usize;
        if k != g {
            if g != usize::MAX {
                acc += cur * es[g >> 8] * er[g & 255]
            }
            g = k;
            cur = E::ZERO
        }
        let (x, v) = (ec[e.c as usize], E(e.e));
        cur += if v == E::ONE {
            x
        } else if v.is_k() {
            x.mul_k(v.0[0])
        } else {
            x * v
        };
    }
    if g != usize::MAX {
        acc += cur * es[g >> 8] * er[g & 255]
    }
    acc
}
/// A run's value from the tables of eq at the high row and column coordinates.
pub fn run_val(r: &Run, ea: &[E], eb: &[E]) -> E {
    r.pairs().map(|(x, y)| ea[x as usize] * eb[y as usize]).sum()
}
/// Tab at a point from the explicit entries of the circuits, one for each table.
pub fn eval_direct_refs(st: &Stack, circs: &[&Circuit], p: &[E]) -> E {
    use rayon::prelude::*;
    let (pc, pr, ps, pt) =
        (&p[..st.mu], &p[st.mu..st.mu + st.m], &p[st.mu + st.m..st.mu + st.m + 2], &p[st.mu + st.m + 2..]);
    let ((ec, er), (es, et)) =
        rayon::join(|| rayon::join(|| eq_table(pc), || eq_table(pr)), || (eq_table(ps), eq_table(pt)));
    circs
        .par_iter()
        .enumerate()
        .map(|(ty, c)| {
            let one =
                |&(sel, x, y, e): &(u8, u32, u32, E)| es[sel as usize] * er[x as usize] * ec[y as usize] * e;
            let parts = entries(c)
                .par_chunks(1 << 14)
                .map(|part| part.iter().map(one).sum::<E>())
                .collect::<Vec<E>>();
            et[ty] * parts.into_iter().sum::<E>()
        })
        .reduce(|| E::ZERO, |a, b| a + b)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;

    /// A list of two tables whose runs step in all directions, with coefficients in K and in E.
    fn list(rng: &mut CheckRng) -> Terms {
        let st = Stack { mu: 8, m: 8, lty: 1 };
        let dims = vec![Dim { mu: 8, m: 8, rb: RB }, Dim { mu: 7, m: 6, rb: RB }];
        let k = |x: u64| {
            let mut e = [0; ED];
            e[0] = x;
            e
        };
        let ent = |sel, r, c, e| Ent { sel, r, c, e };
        let tpls = vec![
            Template { rb: 5, ents: vec![ent(0, 1, 2, k(1)), ent(0, 1, 9, k(3)), ent(2, 31, 63, rng.e().0)] },
            Template { rb: 5, ents: vec![ent(1, 0, 0, k(7)), ent(3, 4, 5, rng.e().0)] },
        ];
        let run = |r0, sr, c0, sc, len| Run { r0, sr, c0, sc, len };
        let mut terms = vec![
            Term { ty: 0, tpl: 0, run: run(0, 1, 0, 1, 4), coef: k(1) },
            Term { ty: 0, tpl: 1, run: run(7, 0, 1, 2, 2), coef: rng.e().0 },
            Term { ty: 0, tpl: 1, run: run(3, 1, 3, 0, 3), coef: k(1) },
            Term { ty: 1, tpl: 0, run: Run::point(1, 1), coef: k(5) },
        ];
        terms.sort();
        Terms { st, dims, tpls, terms }
    }

    #[test]
    fn eval_is_the_sum_of_the_expanded_entries() {
        let mut rng = CheckRng::new(1);
        let t = list(&mut rng);
        t.check_form().unwrap();
        let st = t.st;
        let p = rng.es(st.vars());
        let (ec, er) = (eq_table(&p[..st.mu]), eq_table(&p[st.mu..st.mu + st.m]));
        let (es, et) = (eq_table(&p[st.mu + st.m..st.mu + st.m + 2]), eq_table(&p[st.mu + st.m + 2..]));
        let mut direct = E::ZERO;
        for ty in 0..2 {
            let mine: Vec<Term> = t.terms.iter().filter(|x| x.ty == ty).copied().collect();
            for (sel, x, y, e) in t.expand_terms(&mine) {
                direct += et[ty as usize] * es[sel as usize] * er[x as usize] * ec[y as usize] * e
            }
        }
        assert_eq!(t.eval(&p), direct);
    }

    #[test]
    fn the_form_refuses_runs_outside_their_table() {
        let mut t = list(&mut CheckRng::new(2));
        let last = t.terms.len() - 1;
        t.terms[last].run = Run { r0: 1, sr: 0, c0: 2, sc: 0, len: 1 };
        assert!(t.check_form().is_err(), "column instance 2 of a table of 2 column instances");
    }
}
