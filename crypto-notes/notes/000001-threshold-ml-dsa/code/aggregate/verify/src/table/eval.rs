//! Tab at a point, in one pass over templates and one over runs (outer proof, section 6).

use crate::Error;
use crate::field::E;
use crate::field::Wide;
use crate::field::eq_at;
use crate::field::eq_table;
use crate::table::terms::Run;
use crate::table::terms::Template;
use crate::table::terms::Term;
use crate::table::terms::Terms;
use alloc::vec::Vec;

/// Whether a run of n >= 1 places ends below len.
#[inline]
fn inside(s: u64, o: u64, n: u64, len: usize) -> bool {
    match s.checked_mul(n.wrapping_sub(1)) {
        Some(x) => match x.checked_add(o) {
            Some(last) => n >= 1 && last < len as u64,
            None => false,
        },
        None => false,
    }
}

#[inline]
fn strided_sum<const D: usize>(t: &[E<D>], x0: usize, sx: usize, n: usize) -> E<D> {
    let mut s = E::ZERO;
    for i in 0..n {
        s += t[x0 + sx * i]
    }
    s
}

#[inline]
fn add_pairs<const D: usize>(
    acc: &mut Wide<D>,
    h: &[E<D>],
    c: &[E<D>],
    [x0, sx, y0, sy]: [usize; 4],
    n: usize,
) {
    for i in 0..n {
        acc.add_mul(h[x0 + sx * i], c[y0 + sy * i])
    }
}

/// Adds the value of a run at one point. The run lies inside both tables.
#[inline]
fn add_run_at<const D: usize>(acc: &mut Wide<D>, h: &[E<D>], c: &[E<D>], r: Run) {
    let (x0, y0, sx, sy, n) = (r.r0 as usize, r.c0 as usize, r.sr as usize, r.sc as usize, r.len as usize);
    if n == 1 {
        acc.add_mul(h[x0], c[y0]);
    } else if sy == 0 {
        acc.add_mul(strided_sum(h, x0, sx, n), c[y0]);
    } else if sx == 0 {
        acc.add_mul(h[x0], strided_sum(c, y0, sy, n));
    } else if sx == 1 && sy == 1 {
        acc.add_e(E::dot(&h[x0..x0 + n], &c[y0..y0 + n]));
    } else {
        add_pairs(acc, h, c, [x0, sx, y0, sy], n)
    }
}

/// The same at N points, after a test of the bounds.
#[inline]
fn add_run<const D: usize, const N: usize>(
    acc: &mut [Wide<D>; N],
    tb: &[Tables<D>; N],
    kr: usize,
    r: Run,
) -> Result<(), Error> {
    if !(inside(r.sr, r.r0, r.len, tb[0].row_hi[kr].len()) && inside(r.sc, r.c0, r.len, tb[0].col_hi.len())) {
        return Err(Error::Encoding);
    }
    for k in 0..N {
        add_run_at(&mut acc[k], &tb[k].row_hi[kr], &tb[k].col_hi, r)
    }
    Ok(())
}

/// 0 for rb = 5, and 1 for rb = 6.
#[inline]
fn row_table(rb: u32) -> Result<usize, Error> {
    match rb {
        5 => Ok(0),
        6 => Ok(1),
        _ => Err(Error::Encoding),
    }
}

#[inline]
fn push_scaled<const D: usize>(o: &mut Vec<E<D>>, x: E<D>, col: &[E<D>]) {
    for c in 0..col.len() {
        o.push(x * col[c])
    }
}

/// The products of the selector's, the low rows' and the low columns' weights.
fn outer_table<const D: usize>(sel: &[E<D>], lo: &[E<D>], col: &[E<D>]) -> Vec<E<D>> {
    let mut o = Vec::with_capacity(sel.len() * lo.len() * col.len());
    for s in 0..sel.len() {
        for r in 0..lo.len() {
            push_scaled(&mut o, sel[s] * lo[r], col)
        }
    }
    o
}

fn type_table<const D: usize>(pt: &[E<D>], n: usize) -> Vec<E<D>> {
    let mut o = Vec::with_capacity(n);
    for t in 0..n {
        o.push(eq_at(pt, t))
    }
    o
}

/// Whether e lies in K.
#[inline]
fn is_word<const D: usize>(e: E<D>) -> bool {
    e.0[1..].iter().all(|&v| v == 0)
}

/// Adds x e, with no product if e is 1 and one word if e lies in K.
#[inline]
fn add_entry_at<const D: usize>(add: &mut E<D>, w: &mut Wide<D>, x: E<D>, e: E<D>, one: bool, word: bool) {
    if one {
        *add += x
    } else if word {
        w.add_mul_k(x, e.0[0])
    } else {
        w.add_mul(x, e)
    }
}

#[inline]
fn add_entry<const D: usize, const N: usize>(
    add: &mut [E<D>; N],
    w: &mut [Wide<D>; N],
    tb: &[Tables<D>; N],
    k0: usize,
    i: usize,
    e: E<D>,
) {
    let (one, word) = (e == E::ONE, is_word(e));
    for k in 0..N {
        add_entry_at(&mut add[k], &mut w[k], tb[k].outer[k0][i], e, one, word)
    }
}

/// TV of a template.
fn template_value<const D: usize, const N: usize>(
    tp: &Template<D>,
    tb: &[Tables<D>; N],
) -> Result<[E<D>; N], Error> {
    let (k0, rb) = (row_table(tp.rb)?, tp.rb);
    let (mut add, mut w) = ([E::ZERO; N], [Wide::zero(); N]);
    for j in 0..tp.entries.len() {
        let (s, r, c, e) = tp.entries[j];
        if (r as u32) >= 1 << rb || c >= 64 {
            return Err(Error::Encoding);
        }
        let i = ((((s as usize) << rb) + r as usize) << 6) + c as usize;
        if i >= tb[0].outer[k0].len() {
            return Err(Error::Encoding);
        }
        add_entry(&mut add, &mut w, tb, k0, i, e)
    }
    add_elements(&mut w, &add);
    Ok(reduced(&w))
}

#[inline]
fn add_elements<const D: usize, const N: usize>(acc: &mut [Wide<D>; N], e: &[E<D>; N]) {
    for k in 0..N {
        acc[k].add_e(e[k])
    }
}

#[inline]
fn reduced<const D: usize, const N: usize>(w: &[Wide<D>; N]) -> [E<D>; N] {
    let mut v = [E::ZERO; N];
    for k in 0..N {
        v[k] = w[k].reduce()
    }
    v
}

#[inline]
fn add_term<const D: usize, const N: usize>(
    g: &mut [Wide<D>; N],
    tb: &[Tables<D>; N],
    kr: usize,
    t: &Term<D>,
) -> Result<(), Error> {
    if t.coef == E::ONE {
        return add_run(g, tb, kr, t.run);
    }
    let mut one = [Wide::zero(); N];
    add_run(&mut one, tb, kr, t.run)?;
    for k in 0..N {
        g[k].add_e(one[k].reduce() * t.coef)
    }
    Ok(())
}

/// The sum of the terms from i on that share table and template, and the place after them.
#[inline]
fn stretch<const D: usize, const N: usize>(
    ts: &[Term<D>],
    i: usize,
    tb: &[Tables<D>; N],
    kr: usize,
) -> Result<([Wide<D>; N], usize), Error> {
    let (ty, tpl) = (ts[i].ty, ts[i].tpl);
    let mut g = [Wide::zero(); N];
    let mut j = i;
    while j < ts.len() && ts[j].ty == ty && ts[j].tpl == tpl {
        add_term(&mut g, tb, kr, &ts[j])?;
        j += 1;
    }
    Ok((g, j))
}

#[inline]
fn add_weighed<const D: usize, const N: usize>(
    kappa: &mut [Wide<D>; N],
    g: &[Wide<D>; N],
    tb: &[Tables<D>; N],
    ty: usize,
) {
    for k in 0..N {
        kappa[k].add_mul(g[k].reduce(), tb[k].ty_eq[ty])
    }
}

#[inline]
fn add_products<const D: usize, const N: usize>(acc: &mut [Wide<D>; N], kappa: &[Wide<D>; N], v: &[E<D>; N]) {
    for k in 0..N {
        acc[k].add_mul(kappa[k].reduce(), v[k])
    }
}

/// The weights of one point.
struct Tables<const D: usize> {
    col_hi: Vec<E<D>>,
    row_hi: [Vec<E<D>>; 2],
    outer: [Vec<E<D>>; 2],
    ty_eq: Vec<E<D>>,
}

impl<const D: usize> Terms<D> {
    fn tables(&self, p: &[E<D>]) -> Result<Tables<D>, Error> {
        let (mu, m, lty) = (self.mu_max as usize, self.m_max as usize, self.lty as usize);
        if mu < 6 || m < 6 || mu > 29 || m > 30 || lty > 16 || p.len() != mu + m + 2 + lty {
            return Err(Error::Encoding);
        }
        let (pc, rest) = p.split_at(mu);
        let (pr, rest) = rest.split_at(m);
        let (ps, pt) = rest.split_at(2);
        let col_lo = eq_table(&pc[..6], E::ONE);
        let sel = eq_table(ps, E::ONE);
        let row_lo = [eq_table(&pr[..5], E::ONE), eq_table(&pr[..6], E::ONE)];
        let outer = [outer_table(&sel, &row_lo[0], &col_lo), outer_table(&sel, &row_lo[1], &col_lo)];
        Ok(Tables {
            col_hi: eq_table(&pc[6..], E::ONE),
            row_hi: [eq_table(&pr[5..], E::ONE), eq_table(&pr[6..], E::ONE)],
            outer,
            ty_eq: type_table(pt, self.types.len()),
        })
    }

    fn template_values<const N: usize>(&self, tb: &[Tables<D>; N]) -> Result<Vec<[E<D>; N]>, Error> {
        let mut tval = Vec::with_capacity(self.templates.len());
        for t in 0..self.templates.len() {
            tval.push(template_value(&self.templates[t], tb)?)
        }
        Ok(tval)
    }

    /// The weight of each template: the sum over its terms.
    fn kappas<const N: usize>(&self, tb: &[Tables<D>; N]) -> Result<Vec<[Wide<D>; N]>, Error> {
        let mut kappa: Vec<[Wide<D>; N]> = alloc::vec![[Wide::zero(); N]; self.templates.len()];
        let ts = &self.terms;
        let mut i = 0;
        while i < ts.len() {
            let (ty, tpl) = (ts[i].ty as usize, ts[i].tpl as usize);
            let tp = self.templates.get(tpl).ok_or(Error::Encoding)?;
            let (g, j) = stretch(ts, i, tb, row_table(tp.rb)?)?;
            if ty >= tb[0].ty_eq.len() {
                return Err(Error::Encoding);
            }
            add_weighed(&mut kappa[tpl], &g, tb, ty);
            i = j;
        }
        Ok(kappa)
    }

    fn eval_n<const N: usize>(&self, tb: &[Tables<D>; N]) -> Result<[E<D>; N], Error> {
        let tval = self.template_values(tb)?;
        let kappa = self.kappas(tb)?;
        let mut acc = [Wide::zero(); N];
        for t in 0..kappa.len() {
            add_products(&mut acc, &kappa[t], &tval[t])
        }
        Ok(reduced(&acc))
    }

    /// Tab(p), for a well-formed list.
    pub fn eval(&self, p: &[E<D>]) -> Result<E<D>, Error> {
        Ok(self.eval_n(&[self.tables(p)?])?[0])
    }
}
