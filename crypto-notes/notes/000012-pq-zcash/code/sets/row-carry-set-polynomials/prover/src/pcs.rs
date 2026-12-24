//! Committed matrices and the closing tail (fold rows, recommit, pin, query; last message in clear).
use crate::{field::*, hash::*, poly::*};
/// Johnson-regime agreement 1.05 sqrt(rho) and the query count for lam bits.
pub fn alpha(b: usize) -> f64 {
    1.05 * 2f64.powf(-(b as f64) / 2.)
}
pub fn queries(lam: f64, b: usize) -> usize {
    (lam / -alpha(b).log2()).ceil() as usize
}
/// Rows of length 2^lk at rate 2^-b, opened t times.
#[derive(Clone, Copy, Debug)]
pub struct Code {
    pub lk: usize,
    pub b: usize,
    pub t: usize,
}
impl Code {
    pub fn ln(&self) -> usize {
        self.lk + self.b
    }
    pub fn cap(&self) -> usize {
        best_cap(self.ln(), self.t)
    }
}
#[derive(Clone)]
pub struct Com<F> {
    pub m: Vec<Vec<F>>,
    pub w: Vec<F>,
    pub tree: Tree,
}
impl<F: Fld> Com<F> {
    pub fn new(m: Vec<Vec<F>>, c: Code) -> Self {
        let w = encode(&refs(&m), c.b);
        let tree = Tree::new(&w, m.len(), c.cap());
        Com { m, w, tree }
    }
}
pub fn lg(n: usize) -> usize {
    n.next_power_of_two().ilog2() as usize
}
/// c_i = prod r_b^(i_b) for i < n
pub fn coefs<F: Fld>(r: &[F], n: usize) -> Vec<F> {
    let mut c = vec![F::ONE; n];
    for i in 1..n {
        let b = i.ilog2() as usize;
        c[i] = if i == 1 << b { r[b] } else { c[i - (1 << b)] * r[b] };
    }
    c
}
/// Later levels (fold bits, log inverse rate, queries) and grinding bits per query round.
#[derive(Clone, Debug)]
pub struct Tail {
    pub lv: Vec<(usize, usize, usize)>,
    pub g: u32,
}
/// Proves sum c <M, tensor(pt)> = claim; pt covers the column bits, then lg(rows) row bits (missing rows are zero). The
/// claim is already bound in tr.
pub fn tail_prove<F: Fld>(tr: &mut Tr, com: &Com<F>, mut cd: Code, terms: &[(F, Pt<F>)], tl: &Tail) {
    let n = cd.lk + lg(com.m.len());
    let mut f = com.m.concat();
    f.resize(1 << n, F::ZERO);
    let mut w = vec![F::ZERO; 1 << n];
    let add = |w: &mut Vec<F>, p: &[Option<F>], c: F| {
        for (x, y) in w.iter_mut().zip(tensor(p, c)) {
            *x += y;
        }
    };
    for (c, p) in terms {
        add(&mut w, p, *c);
    }
    let sc = |tr: &mut Tr, f: &mut Vec<F>, w: &mut Vec<F>, to: usize| {
        while f.len() > 1 << to {
            tr.sendf(&round(f, w));
            let r = tr.cf();
            fold(f, r);
            foldw(w, r);
        }
    };
    let mut own: Option<Com<F>> = None;
    for l in 0..=tl.lv.len() {
        sc(tr, &mut f, &mut w, cd.lk);
        let mut nx = None;
        if let Some(&(fb, b, t)) = tl.lv.get(l) {
            let c2 = Code { lk: cd.lk - fb, b, t };
            let c = Com::new(f.chunks(1 << c2.lk).map(|r| r.to_vec()).collect(), c2);
            tr.send(c.tree.root);
            let z: F = tr.cf();
            tr.sendf(&[eval(&f, z)]);
            nx = Some((c, c2, z));
        } else {
            tr.sendf(&f);
        }
        let xs = tr.strata(tl.g, true, &[(cd.t, cd.ln())]).unwrap().remove(0);
        let cur = own.as_ref().unwrap_or(com);
        cur.tree.open(&cur.w, &xs, tr);
        let g: F = tr.cf();
        let mut p = g;
        if let Some(x) = &nx {
            add(&mut w, &some(&spt(x.2, cd.lk)), p);
        }
        dom_weights(
            &mut xs
                .iter()
                .map(|&x| {
                    p = p * g;
                    (x, p)
                })
                .collect(),
            &mut w,
        );
        if let Some(x) = nx {
            own = Some(x.0);
            cd = x.1;
        }
    }
    sc(tr, &mut f, &mut w, 0);
}
pub fn tail_verify<F: Fld>(
    tr: &mut Tr,
    mut root: Dg,
    mut rows: usize,
    mut cd: Code,
    terms: &[(F, Pt<F>)],
    mut claim: F,
    tl: &Tail,
) -> Res<()> {
    let mut n = cd.lk + lg(rows);
    let mut r = vec![F::ZERO; n];
    let (mut groups, mut last) = (vec![], vec![]);
    for l in 0..=tl.lv.len() + 1 {
        let to = if l > tl.lv.len() { 0 } else { cd.lk };
        while n > to {
            let m = tr.recvf(2)?;
            n -= 1;
            r[n] = tr.cf();
            claim = next(claim, &m, r[n]);
        }
        if l > tl.lv.len() {
            break;
        }
        let mut nx = None;
        let mut y = F::ZERO;
        if let Some(&(fb, b, t)) = tl.lv.get(l) {
            let rt = tr.recv()?;
            let z: F = tr.cf();
            y = tr.recvf(1)?[0];
            nx = Some((rt, Code { lk: cd.lk - fb, b, t }, z));
        } else {
            last = tr.recvf(1 << cd.lk)?;
        }
        let xs = tr.strata(tl.g, false, &[(cd.t, cd.ln())])?.remove(0);
        let lv: Vec<Vec<F>> = tr.opened(&root, cd.ln(), rows, cd.cap(), &xs)?;
        let g: F = tr.cf();
        let c = coefs(&r[n..], rows);
        claim += g * (y + lv.iter().rev().fold(F::ZERO, |s, v| g * (s + v[0] + F::dot(&c[1..], &v[1..]))));
        groups.push((g, n, xs, nx.map(|x| x.2)));
        if let Some(x) = nx {
            root = x.0;
            rows = 1 << (cd.lk - x.1.lk);
            cd = x.1;
        }
    }
    let mut w = F::ZERO;
    for (c, p) in terms {
        w += wfold(p, &r, Some(*c));
    }
    for (g, n, xs, z) in groups {
        w += g
            * (z.map_or(F::ZERO, |z| wfold(&some(&spt(z, n)), &r, None))
                + xs.iter().rev().fold(F::ZERO, |s, &x| g * (s + wfold(&dpt(x, n), &r, None))));
    }
    need(mle(&last, &r[..cd.lk]) * w == claim, "tail final")
}
