//! The opening at category 3 and in the registered form (flat 6).
use crate::binary::{E, K, cantor_basis, eq, eq_at, eq_table, extend, powers, ring_switch, row_weight};
use crate::binary::{squares, switched_weight};
use crate::boolean::Claim;
use crate::class::Levels;
use crate::hash::Node;
use crate::rounds::Run;
use crate::transcript::{distinct, position};
use crate::{Check, Checked};

/// A committed table with the claims on it.
pub struct Table<const D: usize> {
    /// lo, lj and kw.
    pub shape: [usize; 3],
    /// The listed columns, rising.
    pub columns: Vec<usize>,
    /// The rate.
    pub rate: usize,
    /// The count of queries.
    pub queries: usize,
    /// The root.
    pub root: Node,
    /// The claims.
    pub claims: Vec<Claim<D>>,
}

/// What Group keeps.
struct Group<const D: usize> {
    h: E<D>,
    /// The count of row variables.
    rows: usize,
    /// pr || pc, xi and cp.
    point: Vec<E<D>>,
    xi: Vec<E<D>>,
    cp: Vec<E<D>>,
}

impl<const D: usize> Group<D> {
    /// RS(p[0..rows]).
    fn rs(&self, p: &[E<D>]) -> E<D> {
        switched_weight(&self.xi, &self.point, &[&p[..self.rows], &self.cp].concat())
    }
}

/// Group(claims).
fn group<const D: usize>(run: &mut Run<D>, table: &Table<D>) -> Checked<Group<D>> {
    let ([lo, lj, kw], claims) = (table.shape, &table.claims);
    // The row point, then the column point.
    let both = |c: &Claim<D>| [&c.slot[..lo], &c.word[..], &c.slot[lo..]].concat();
    let points: Vec<Vec<E<D>>> = claims.iter().map(both).collect();
    let (rows, columns) = (lo + lj - kw, points[0].len() - (lo + lj - kw));
    let u = powers(run.chal()?, claims.len());
    run.claim = claims.iter().zip(&u).map(|(c, &ui)| ui * c.value).sum();
    let (point, slices);
    if let [claim] = &claims[..] {
        (point, slices) = (points[0].clone(), run.read_list(64)?);
        run.t.require(claim.sliced(&slices) == run.claim, Check::Slices)?;
    } else {
        point = [run.falling(2, rows)?, run.falling(2, columns)?].concat();
        let pb = run.falling(2, 6)?;
        slices = run.read_list(64)?;
        let weight = |i: usize| u[i] * eq(&points[i], &point) * claims[i].bit_weight(&pb);
        let holds = extend(&slices, &pb) * (0..claims.len()).map(weight).sum() == run.claim;
        run.t.require(holds, Check::MergedSlices)?;
    }
    let ch = [squares(run.chal()?, 64), squares(run.chal()?, 64)];
    let mut xi = vec![E::ONE];
    for i in 0..63 {
        xi.push(xi[i] * ch[i / 32][i]);
    }
    run.claim = ring_switch(&xi, &slices);
    let cp = run.falling(2, columns)?;
    Ok(Group { h: run.claim, rows, point, xi, cp })
}

/// A tree that a boundary queries.
struct Set<const D: usize> {
    tree: u8,
    rows: usize,
    rate: usize,
    queries: usize,
    root: Node,
    /// eq(cw, k) for each listed k.
    weights: Vec<E<D>>,
}

/// Opens the rows of a set at these positions, and gives y_q for each.
fn open_set<const D: usize>(run: &mut Run<D>, set: &Set<D>, x: &[u64]) -> Checked<Vec<E<D>>> {
    let (trees, places, words_alone) = (run.t.trees.clone(), distinct(x), set.tree < 16);
    let (mut rows, mut values) = (Vec::new(), Vec::<E<D>>::new());
    for &at in &places {
        let row = run.t.hint(set.weights.len() * if words_alone { 1 } else { D })?;
        values.push(match words_alone {
            true => row.iter().zip(&set.weights).map(|(&word, w)| w.scale(K(word))).sum(),
            false => row.chunks(D).zip(&set.weights).map(|(e, &w)| w * E::from_words(e)).sum(),
        });
        rows.push((at, trees.row(set.tree, at, row)));
    }
    let top = run.t.climb(&trees, set.tree, set.rows + set.rate, rows)?;
    run.t.require(top == set.root, Check::Root)?;
    Ok(x.iter().map(|at| values[places.partition_point(|p| p < at)]).collect())
}

/// Open, on tree 1 and in the registered form on C2.
pub fn open<const D: usize>(run: &mut Run<D>, tables: &[Table<D>], (levels, pow): Levels) -> Checked<()> {
    // Step 1.
    let groups: Vec<Group<D>> = tables.iter().map(|table| group(run, table)).collect::<Checked<_>>()?;
    let (m0, second) = (groups[0].rows, groups.get(1));
    let be = if second.is_some() { run.chal()? } else { E::ZERO };
    run.claim = groups[0].h + second.map_or(E::ZERO, |g| be * g.h);
    let mut size = m0 + groups.len() - 1;
    let mut sets = Vec::new();
    for (i, (table, g)) in tables.iter().zip(&groups).enumerate() {
        let all = eq_table(&g.cp);
        let weights = table.columns.iter().map(|&k| all[k]).collect();
        let (rate, queries, root) = (table.rate, table.queries, table.root);
        sets.push(Set { tree: 1 + i as u8, rows: g.rows, rate, queries, root, weights });
    }
    // Step 2. A query is kept as (coin, position, row variables, tree), and a sample as (gq, zd, size).
    let (mut p, mut queries, mut samples) = (vec![E::ZERO; size], Vec::new(), Vec::new());
    let mut last = E::ZERO;
    for l in 0..=levels.len() {
        let level = levels.get(l);
        let (mut root, mut zd, mut vd, mut g) = ([0; 6], E::ZERO, E::ZERO, Vec::new());
        match level {
            Some(_) => (root, zd, vd) = (run.t.read_root()?, run.chal()?, run.read()?),
            None => g = run.read_list(1 << size)?,
        }
        run.t.grind(pow[l], Check::OpeningNonce)?;
        let t: usize = sets.iter().map(|s| s.queries).sum();
        let drawn = run.t.chal_ws(t.div_ceil(2));
        let gq = powers(run.chal()?, t + 2);
        let mut q = 0;
        for set in &sets {
            let x: Vec<u64> =
                (q..q + set.queries).map(|h| position(&drawn, h, set.rows + set.rate)).collect();
            for (y, at) in open_set(run, set, &x)?.into_iter().zip(x) {
                run.claim += gq[t + 1 - q] * y;
                queries.push((gq[t + 1 - q], at, set.rows, set.tree));
                q += 1;
            }
        }
        let Some(&(fold, rate, count)) = level else {
            let rest = run.falling(2, size)?;
            p[..size].copy_from_slice(&rest);
            last = extend(&g, &rest);
            break;
        };
        run.claim += gq[1] * vd;
        samples.push((gq[1], zd, size));
        let folded = run.falling(2, fold)?;
        size -= fold;
        p[size..size + fold].copy_from_slice(&folded);
        // After the join a row of level 0 lists the elements that are not zero by the shape of the table.
        let listed = match second {
            Some(c2) if l == 0 => (1 << (fold - 1)) + (1 << (c2.rows + fold - m0 - 1)),
            _ => 1 << fold,
        };
        let weights = eq_table(&folded)[..listed].to_vec();
        sets = vec![Set { tree: 16 + l as u8, rows: size, rate, queries: count, root, weights }];
    }
    // Step 3.
    let (b1, b2) = match second {
        Some(c2) => (E::ONE + p[m0], p[m0] * eq_at(&p[c2.rows..m0], 0)),
        None => (E::ONE, E::ONE),
    };
    let cb = cantor_basis();
    let mut w = b1 * groups[0].rs(&p) + second.map_or(E::ZERO, |c2| be * b2 * c2.rs(&p));
    for (coin, at, rows, tree) in queries {
        let block = if tree == 1 {
            b1
        } else if tree == 2 {
            b2
        } else {
            E::ONE
        };
        w += coin * block * row_weight(&cb, &p[..rows], at);
    }
    for (gq, zd, size) in samples {
        let zd = squares(zd, size);
        w += gq * (0..size).map(|b| E::ONE + p[b] + p[b] * zd[size - 1 - b]).product();
    }
    // Step 4.
    run.t.require(b1 != E::ZERO && !p.contains(&E::ZERO) && last != E::ZERO, Check::ZeroFactor)?;
    run.t.require(w * last == run.claim, Check::Last)
}
