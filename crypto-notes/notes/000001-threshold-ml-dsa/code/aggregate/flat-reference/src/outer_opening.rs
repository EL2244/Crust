//! The opening of the outer proof (tools 7.3) over E2, which the whole forms at category 1 use.
use crate::binary::{E, E2, K, cantor_basis, cm, extend, inner, row_weight};
use crate::class::OuterLevel;
use crate::hash::Node;
use crate::transcript::{Transcript, distinct, position};
use crate::{Check, Checked};

/// Five points (z, y), and the two halves (b1, b2) at each.
pub struct Samples {
    points: Vec<[E2; 2]>,
    halves: Vec<[E2; 2]>,
}

/// Points, then Halves.
pub fn points_and_halves(t: &mut Transcript) -> Checked<Samples> {
    let points: Vec<[E2; 2]> = (0..5).map(|_| [t.chal(), t.chal()]).collect();
    let equal = (0..5).any(|a| (0..a).any(|b| points[a][0] == points[b][0]));
    t.require(!equal, Check::EqualPoints)?;
    let halves = t.reads(10)?.as_chunks().0.to_vec();
    Ok(Samples { points, halves })
}

/// s_0(z), ..., s_n(z).
fn subspace(z: E2, n: usize) -> Vec<E2> {
    core::iter::successors(Some(z), |&s| Some(s * s + s)).take(n + 1).collect()
}

/// prod_(bit b of j set) f_b for all j < 2^|f|.
pub fn basis<const D: usize>(f: &[E<D>]) -> Vec<E<D>> {
    let mut products = vec![E::ONE];
    for &factor in f {
        for j in 0..products.len() {
            products.push(products[j] * factor);
        }
    }
    products
}

/// Over(f_0, ..., f_n), for at most eight coefficients o.
fn over(o: &[E2], f: &[E2]) -> E2 {
    f[f.len() - 1] * inner(o, &basis(&f[..3]))
}

/// The weight of each element of row x in Fold.
fn fold_weights(cf: &[E2], bf: &[E2], x: K) -> Vec<E2> {
    let mut weights = vec![E::ONE];
    for (&c, &b) in cf.iter().zip(bf) {
        for j in 0..weights.len() {
            weights.push(weights[j] * (c + b.scale(x)));
            weights[j] *= E::ONE + c;
        }
    }
    weights
}

/// What step 1 leaves: the challenges cf and bf, the merged samples (g, z, y), and the last V with its points.
struct Folds {
    cf: Vec<E2>,
    bf: Vec<E2>,
    merged: Vec<[E2; 3]>,
    values: Vec<E2>,
    old: Vec<[E2; 2]>,
}

impl Folds {
    /// Adds sum_s coins_s V_s to the claim, and merges the points with these coins.
    fn merge(&mut self, coins: &[E2], claim: &mut E2) {
        *claim += inner(coins, &self.values);
        self.merged.extend(coins.iter().zip(&self.old).map(|(&g, &[z, y])| [g, z, y]));
    }
}

/// Step 1: the k folds of a level.
fn folds(t: &mut Transcript, k: usize, claim: &mut E2, mut samples: Samples) -> Checked<Folds> {
    let zeros = vec![E::ZERO; k];
    let mut f = Folds { cf: zeros.clone(), bf: zeros, merged: vec![], values: vec![], old: vec![] };
    for c in (0..k).rev() {
        let m: Vec<E2> = t.reads(4)?;
        t.pow(4)?;
        let (r, beta) = (t.chal(), t.chal());
        t.require(r != E::ONE, Check::FoldAtOne)?;
        *claim = m[0] + r * (*claim + m[1] + r * m[1]) + beta * (m[2] + r * (m[2] + m[3]));
        (f.cf[c], f.bf[c]) = (r, beta);
        for [g, _, y] in &mut f.merged {
            *g *= E::ONE + r + r * y.frob(c);
        }
        let value = |(&[z, _], &[b1, b2]): (&[E2; 2], &[E2; 2])| (E::ONE + r) * b1 + (r + beta * z) * b2;
        f.values = samples.points.iter().zip(&samples.halves).map(value).collect();
        f.old = samples.points.clone();
        if c > 0 {
            samples = points_and_halves(t)?;
            t.pow(1)?;
            f.merge(&t.chals(5), claim);
        }
    }
    Ok(f)
}

/// Open(claim, w0, root, pts, hv) on a table of 2^mu words, of which level 0 lists this many columns.
pub fn open(
    t: &mut Transcript,
    levels: &[OuterLevel],
    (mu, columns): (usize, usize),
    mut claim: E2,
    w0: impl Fn(&[E2]) -> E2,
    mut root: Node,
    first: Samples,
) -> Checked<()> {
    let (cb, trees) = (cantor_basis(), t.trees.clone());
    let (mut n, mut samples, mut g) = (mu, Some(first), Vec::new());
    let mut kept = Vec::new();
    for (i, &(k, rate, gq, count)) in levels.iter().enumerate() {
        let Some(current) = samples.take() else { break };
        let last = i + 1 == levels.len();
        n -= k;
        let mut f = folds(t, k, &mut claim, current)?;
        // Step 2.
        let next = if last { root } else { t.read_root()? };
        if last {
            g = t.read_list(1 << n)?;
        }
        let o = t.reads(k)?;
        if !last {
            samples = Some(points_and_halves(t)?);
        }
        // Steps 3 and 4.
        t.nonce(gq, Check::OpeningNonce)?;
        let drawn = t.chal_ws(count.div_ceil(2));
        let (ga, gb) = (t.chals(5), t.chals(if last { 0 } else { count }));
        let x: Vec<u64> = (0..count).map(|h| position(&drawn, h, n + rate)).collect();
        f.merge(&ga, &mut claim);
        claim += f.merged.iter().map(|&[g, z, _]| g * over(&o, &subspace(z, n))).sum();
        // Step 5. Level 0 is never the last one.
        let (tree, places) = (if i == 0 { 1 } else { 15 + i as u8 }, distinct(&x));
        let (mut rows, mut values) = (Vec::new(), Vec::new());
        for &at in &places {
            let weights = fold_weights(&f.cf, &f.bf, cm(&cb, at));
            let code: Vec<E2> = (0..=n).map(|b| E::of(cm(&cb, at >> b))).collect();
            let omitted = if last { 2 } else { 0 };
            let mut words = vec![0; omitted];
            words.extend(t.hint(if i == 0 { columns } else { (2 << k) - omitted })?);
            let row: Vec<E2> = match i {
                0 => words.iter().map(|&w| E::of(K(w))).collect(),
                _ => words.chunks(2).map(E::from_words).collect(),
            };
            let value = inner(&row, &weights) + over(&o, &code);
            if last {
                let element = (value + inner(&g, &basis(&code[..n]))) * weights[0].inverse();
                words[..2].copy_from_slice(&element.words());
            }
            rows.push((at, trees.row(tree, at, &words)));
            values.push(value);
        }
        let top = t.climb(&trees, tree, n + rate, rows)?;
        t.require(top == root, Check::Root)?;
        // Step 6.
        for (at, &coin) in x.iter().zip(&gb) {
            claim += coin * values[places.partition_point(|p| p < at)];
        }
        root = next;
        kept.push((n, f, x, gb));
    }
    let mut p = vec![E::ZERO; n];
    for c in p.iter_mut().rev() {
        let m: Vec<E2> = t.reads(2)?;
        t.pow(2)?;
        *c = t.chal();
        claim = m[0] + *c * (claim + m[1] + *c * m[1]);
    }
    let folded = extend(&g, &p);
    kept.iter().rev().for_each(|level| p.extend(&level.1.cf));
    let mut w = w0(&p);
    for (n, f, x, gb) in &kept {
        for &[g, z, _] in &f.merged {
            w += g * p.iter().zip(&subspace(z, *n)[..*n]).map(|(&c, &s)| E::ONE + c + c * s).product();
        }
        w += x.iter().zip(gb).map(|(&at, &coin)| coin * row_weight(&cb, &p[..*n], at)).sum();
    }
    t.require(w * folded == claim, Check::Last)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The known answer of tools 11.
    #[test]
    fn over_on_three_coefficients() {
        let o = [[1, 2], [3, 4], [5, 6]].map(|words| E::from_words(&words));
        assert_eq!(over(&o, &subspace(E::from_words(&[7, 8]), 3)).words(), [0x213a211be94, 0x568c20ad774]);
    }
}
