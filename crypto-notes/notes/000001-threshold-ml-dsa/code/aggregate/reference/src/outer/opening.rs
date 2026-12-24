//! The levels and the opening (shared tools, sections 7.2 and 7.3): a proof of claim = sum_y w0(y) W(y).
use super::{W0, plain};
use crate::Refusal;
use crate::code::{enc, lift, over, row_basis, row_weight, subspace};
use crate::constants::System;
use crate::field::{Cm, E2, Field, extend};
use crate::oracle::{Key, tree_node, tree_row};
use crate::outer_hash::Rounds;

/// Five points (z_s, y_s), with the values (b1_s, b2_s) that the prover gives for the two halves of the columns.
pub struct Samples {
    points: [(E2, E2); 5],
    halves: [(E2, E2); 5],
}

/// Points, then Halves, which always follow them.
pub fn points_and_halves(t: &mut Rounds) -> Result<Samples, Refusal> {
    let (mut points, mut halves) = ([(E2::ZERO, E2::ZERO); 5], [(E2::ZERO, E2::ZERO); 5]);
    for s in 0..5 {
        points[s] = (t.chal(), t.chal());
        for other in 0..s {
            if points[s].0 == points[other].0 {
                return Err(Refusal::Proof("points"));
            }
        }
    }
    for s in 0..5 {
        halves[s] = (t.read()?, t.read()?);
    }
    Ok(Samples { points, halves })
}

/// The inverse in E2, x^(2^128 - 2).
fn inverse(x: E2) -> E2 {
    let (mut r, mut b) = (E2::ONE, x * x);
    for _ in 1..128 {
        r *= b;
        b *= b;
    }
    r
}

/// What the verifier gathers at one level.
struct Level {
    /// The level's number i, its k_i and n_i, and the depth of its tree.
    i: usize,
    k: usize,
    n: usize,
    depth: usize,
    /// The challenges cf_c and bf_c of the folds.
    cf: Vec<E2>,
    bf: Vec<E2>,
    /// The samples (g, z, y) that have joined the claim.
    merged: Vec<(E2, E2, E2)>,
    /// V_s and old_s of the newest fold.
    v: [E2; 5],
    old: [(E2, E2); 5],
    /// The k_i coefficients above the table.
    o: Vec<E2>,
    /// The queries x_h with their coins gb_h, at each level but the last.
    queries: Vec<(u64, E2)>,
}

impl Level {
    /// claim += sum_s coins_s V_s, and the five old points join the merged samples under these coins.
    fn merge(&mut self, claim: &mut E2, coins: &[E2]) {
        for s in 0..5 {
            *claim += coins[s] * self.v[s];
            self.merged.push((coins[s], self.old[s].0, self.old[s].1));
        }
    }

    /// Step 1: the k_i folds, from column bit k_i - 1 down.
    fn folds(&mut self, t: &mut Rounds, claim: &mut E2, samples: &mut Samples) -> Result<(), Refusal> {
        for c in (0..self.k).rev() {
            let (c0, c2, e0, e1) = (t.read()?, t.read()?, t.read()?, t.read()?);
            t.pow(4)?;
            let (r, beta) = (t.chal(), t.chal());
            if r == E2::ONE {
                return Err(Refusal::Proof("a fold at 1"));
            }
            *claim = c0 + r * (*claim + c2 + r * c2) + beta * (e0 + r * (e0 + e1));
            (self.cf[c], self.bf[c]) = (r, beta);
            for m in self.merged.iter_mut() {
                let mut power = m.2;
                for _ in 0..c {
                    power *= power;
                }
                m.0 *= E2::ONE + r + r * power;
            }
            for s in 0..5 {
                let (b1, b2) = samples.halves[s];
                self.v[s] = (E2::ONE + r) * b1 + (r + beta * samples.points[s].0) * b2;
            }
            self.old = samples.points;
            if c > 0 {
                *samples = points_and_halves(t)?;
                t.pow(1)?;
                let eta = t.chals(5);
                self.merge(claim, &eta);
            }
        }
        Ok(())
    }

    /// Fold(x, row), with the weight of the first element. Columns past the end of the row are zero.
    fn fold(&self, x: u64, row: &[E2], cm: &Cm) -> (E2, E2) {
        let z = E2::of(cm.at(x));
        let mut w = vec![E2::ONE];
        for b in 0..self.k {
            for j in 0..w.len() {
                w.push(w[j] * (self.cf[b] + self.bf[b] * z));
                w[j] *= E2::ONE + self.cf[b];
            }
        }
        let mut s = E2::ZERO;
        for j in 0..row.len() {
            s += row[j] * w[j];
        }
        (s, w[0])
    }

    /// Step 5, one row: its words and, except at the last level, where last holds G, Fold(x, row) + Over(x).
    fn row(
        &self,
        t: &mut Rounds,
        sys: &System,
        x: u64,
        last: &[E2],
        cm: &Cm,
    ) -> Result<(Vec<u64>, E2), Refusal> {
        let (mut words, mut elements) = (Vec::new(), Vec::new());
        if self.i == 0 {
            words.extend_from_slice(t.hint((((1 << sys.mu) - sys.cut) >> self.n) as usize)?);
            for j in 0..words.len() {
                elements.push(lift(words[j]));
            }
        } else {
            words.resize(if last.is_empty() { 0 } else { 2 }, 0);
            words.extend_from_slice(t.hint((2 << self.k) - words.len())?);
            for j in 0..1 << self.k {
                elements.push(E2::from_words(&words[2 * j..]));
            }
        }
        let (folded, first) = self.fold(x, &elements, cm);
        let value = folded + over(&self.o, &row_basis(x, self.n, cm));
        if !last.is_empty() {
            // The first element was left out. Its weight is not zero, since no fold is at 1, so Enc(G)(x) fixes it.
            let element = (enc(last, x, cm) + value) * inverse(first);
            (words[0], words[1]) = (element.0[0].0, element.0[1].0);
        }
        Ok((words, value))
    }

    /// Step 5, the climb: height by height and by rising index, known siblings pair up and others come by Hint(4).
    fn climb(&self, t: &mut Rounds, key: &Key, rows: &[(u64, Vec<u64>)]) -> Result<[u64; 4], Refusal> {
        let tree = if self.i == 0 { 1 } else { 15 + self.i as u8 };
        let mut known = Vec::with_capacity(rows.len());
        for (x, words) in rows {
            known.push((*x, tree_row(key, words, *x as u32, tree)));
        }
        for height in 1..=self.depth {
            let (mut next, mut a) = (Vec::with_capacity(known.len()), 0);
            while a < known.len() {
                let (index, digest) = known[a];
                let paired = index & 1 == 0 && a + 1 < known.len() && known[a + 1].0 == index + 1;
                let mut other = [0; 4];
                other.copy_from_slice(if paired { &known[a + 1].1 } else { t.hint(4)? });
                let (left, right) = if index & 1 == 0 { (digest, other) } else { (other, digest) };
                next.push((
                    index >> 1,
                    tree_node(key, &left, &right, (index >> 1) as u32, height as u8, tree),
                ));
                a += if paired { 2 } else { 1 };
            }
            known = next;
        }
        Ok(known[0].1)
    }

    /// The level's part of the weight w at the final point p.
    fn weight(&self, p: &[E2], cm: &Cm) -> E2 {
        let mut w = E2::ZERO;
        for &(g, z, _) in &self.merged {
            let (s, mut term) = (subspace(z, self.n), g);
            for b in 0..self.n {
                term *= E2::ONE + p[b] + p[b] * s[b];
            }
            w += term;
        }
        for &(x, gb) in &self.queries {
            w += gb * row_weight(&p[..self.n], x, cm);
        }
        w
    }
}

/// Open(claim, w0, root, pts, hv).
pub fn open(
    t: &mut Rounds,
    sys: &System,
    key: &Key,
    mut claim: E2,
    w0: &W0,
    mut root: [u64; 4],
    mut samples: Samples,
) -> Result<(), Refusal> {
    let cm = Cm::new();
    let (mut n, mut levels, mut table) = (sys.mu, Vec::new(), Vec::new());
    for i in 0..sys.levels.len() {
        let (par, last) = (sys.levels[i], i + 1 == sys.levels.len());
        n -= par.k;
        let (cf, bf, v, old) = (vec![E2::ZERO; par.k], vec![E2::ZERO; par.k], [E2::ZERO; 5], samples.points);
        let (merged, o, queries) = (Vec::new(), Vec::new(), Vec::new());
        let mut level = Level { i, k: par.k, n, depth: n + par.rate, cf, bf, merged, v, old, o, queries };
        level.folds(t, &mut claim, &mut samples)?;
        // Step 2: the next commitment, or the last table G in the clear, with the coefficients above it.
        let mut next = root;
        if last {
            table = t.read_list(1 << n)?;
            level.o = t.reads(par.k)?;
        } else {
            next = t.read_root()?;
            level.o = t.reads(par.k)?;
            samples = points_and_halves(t)?;
        }
        // Step 3: the queries and their coins. A drawn word serves two queries.
        t.nonce(par.gq)?;
        let (mut iw, mut x) = (Vec::new(), Vec::new());
        for _ in 0..par.t.div_ceil(2) {
            iw.push(t.draw());
        }
        let ga = t.chals(5);
        let gb = t.chals(if last { 0 } else { par.t });
        for h in 0..par.t {
            x.push((iw[h % iw.len()] >> (32 * (h / iw.len()))) % (1 << level.depth));
        }
        // Step 4: the last samples join, and each merged sample weighs the overflow.
        level.merge(&mut claim, &ga);
        for &(g, z, _) in &level.merged {
            claim += g * over(&level.o, &subspace(z, n));
        }
        // Step 5: each row once, by rising index, then the paths.
        let mut distinct = x.clone();
        distinct.sort_unstable();
        distinct.dedup();
        let (mut rows, mut values) = (Vec::new(), Vec::new());
        for &at in &distinct {
            let (words, value) = level.row(t, sys, at, &table, &cm)?;
            rows.push((at, words));
            values.push(value);
        }
        if level.climb(t, key, &rows)? != root {
            return Err(Refusal::Proof("merkle"));
        }
        // Step 6: the folded rows join the claim on the next table.
        for h in 0..gb.len() {
            for d in 0..distinct.len() {
                if distinct[d] == x[h] {
                    claim += gb[h] * values[d];
                }
            }
            level.queries.push((x[h], gb[h]));
        }
        root = next;
        levels.push(level);
    }
    // The last rounds. The point p lists all challenges r in reverse order of drawing, so cf_c lands at n_i + c.
    let mut p = vec![E2::ZERO; n];
    for b in (0..n).rev() {
        p[b] = plain(t, &mut claim)?;
    }
    for level in levels.iter().rev() {
        p.extend_from_slice(&level.cf);
    }
    let mut w = w0.at(&p);
    for level in &levels {
        w += level.weight(&p, &cm);
    }
    if w * extend(&table, &p[..n]) != claim {
        return Err(Refusal::Proof("opening final"));
    }
    Ok(())
}
