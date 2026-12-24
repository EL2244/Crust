//! The opening of the outer proof near category 3 (variants, section 2).

use crate::Check;
use crate::E;
use crate::Error;
use crate::check;
use crate::field::eq_table;
use crate::forms::level3::rounds::DIGEST;
use crate::forms::level3::rounds::Digest;
use crate::forms::level3::rounds::Rounds;
use crate::outer::points::omega;
use alloc::vec::Vec;

const D: usize = 4;
const MOST_QUERIES: u64 = 256;
const MOST_COLUMNS: u64 = 64;

/// One level: k folds, 2^n entries after them, the tree's depth, rows of wd words and t queries.
#[derive(Clone, Debug)]
pub(crate) struct Level {
    k: usize,
    n: usize,
    depth: usize,
    wd: usize,
    t: usize,
    grind: u64,
}

/// The levels in these words, and the count of words read.
pub(crate) fn read_levels(mu: usize, cut: u64, w: &[u64]) -> Result<(Vec<Level>, usize), Error> {
    let [3, nl @ 2..64, rest @ ..] = w else {
        return Err(Error::Encoding);
    };
    let words = rest.get(..4 * *nl as usize).ok_or(Error::Encoding)?;
    let top = (1u64 << mu).checked_sub(cut).ok_or(Error::Encoding)?;
    let (mut levels, mut before) = (Vec::new(), mu as u64);
    for (i, &[k, rate, grind, t]) in words.as_chunks::<4>().0.iter().enumerate() {
        if k == 0 || k > 64 || rate == 0 || rate > 64 || t == 0 || t > MOST_QUERIES || k + 3 > before {
            return Err(Error::Encoding);
        }
        let n = before - k;
        let wd = if i == 0 { top >> n } else { (D as u64) << k };
        let columns = i > 0 || (cut.is_multiple_of(1 << n) && (1..=MOST_COLUMNS).contains(&wd));
        if n + rate > if i == 0 { 26 } else { 32 } || grind % 64 > 56 || grind / 64 >= 8 || !columns {
            return Err(Error::Encoding);
        }
        let wd = usize::try_from(wd).map_err(|_| Error::Encoding)?;
        levels.push(Level {
            k: k as usize,
            n: n as usize,
            depth: (n + rate) as usize,
            wd,
            t: t as usize,
            grind,
        });
        before = n
    }
    Ok((levels, 2 + words.len()))
}

fn round(tr: &mut Rounds, t: &mut E<D>, ro: &mut Vec<E<D>>) -> Result<(), Error> {
    let (c0, c2) = (tr.read_e()?, tr.read_e()?);
    let r = tr.chale();
    ro.push(r);
    *t = c0 + r * (c2 * r + c2 + *t);
    Ok(())
}

/// What a level before the last adds to the final weight.
struct Done {
    n: usize,
    gamma: E<D>,
    z: E<D>,
    xs: Vec<u64>,
}

/// Checks the claim t on the table under the root, and gives the final point. om0 gives the claim's weight
/// there.
pub(crate) fn open(
    tr: &mut Rounds,
    levels: &[Level],
    mut root: Digest,
    mut t: E<D>,
    om0: impl FnOnce(&mut Rounds, &[E<D>]) -> Result<E<D>, Error>,
) -> Result<Vec<E<D>>, Error> {
    let (last, inner) = levels.split_last().ok_or(Error::Encoding)?;
    let (mut ro, mut done) = (Vec::new(), Vec::new());
    for (i, lv) in inner.iter().enumerate() {
        let c = folds(tr, lv, &mut t, &mut ro)?;
        let next = tr.digest()?;
        let z = tr.chale();
        let sample = tr.read_e()?;
        let words = query_words(tr, lv)?;
        let gamma = tr.chale();
        let (xs, distinct) = queries(lv, &words);
        let rows = tr.hint(distinct.len() * lv.wd)?;
        climb(tr, (i, lv), &distinct, rows, &root)?;
        let eqc = eq_head(&c, if i == 0 { lv.wd } else { lv.wd / D });
        let mut gp = gamma;
        t += gp * sample;
        for x in xs.iter().rev() {
            let at = distinct.partition_point(|y| y < x) * lv.wd;
            gp *= gamma;
            t += gp * fold_row(i == 0, &rows[at..at + lv.wd], &eqc)
        }
        done.push(Done { n: lv.n, gamma, z, xs: xs.into_iter().rev().collect() });
        root = next
    }
    let c = folds(tr, last, &mut t, &mut ro)?;
    let g: Vec<E<D>> = tr.list(1 << last.n)?;
    let words = query_words(tr, last)?;
    let distinct = queries(last, &words).1;
    let rows = last_rows(tr, last, &distinct, &c, &g)?;
    climb(tr, (inner.len(), last), &distinct, &rows, &root)?;
    for _ in 0..last.n {
        round(tr, &mut t, &mut ro)?
    }
    let p: Vec<E<D>> = ro.iter().rev().copied().collect();
    check(p[..levels[0].n].iter().all(|x| !x.is_zero()), Check::OpeningPoint)?;
    let gp: E<D> = E::dot(&eq_table(&p[..last.n], E::ONE), &g);
    check(!gp.is_zero(), Check::OpeningValue)?;
    let mut w = om0(tr, &p)?;
    for d in &done {
        let mut gpow = d.gamma;
        w += gpow * (0..d.n).map(|b| E::ONE + d.z.sq_n(d.n - 1 - b) + p[b]).product();
        for &x in &d.xs {
            gpow *= d.gamma;
            w += gpow * (0..d.n).map(|b| E::ONE + p[b] + p[b].mul_k(omega(x >> b))).product()
        }
    }
    check(w * gp == t, Check::OpeningFinal)?;
    Ok(p)
}
/// The rounds that fold a level, and their point.
fn folds(tr: &mut Rounds, lv: &Level, t: &mut E<D>, ro: &mut Vec<E<D>>) -> Result<Vec<E<D>>, Error> {
    let from = ro.len();
    for _ in 0..lv.k {
        round(tr, t, ro)?
    }
    Ok(ro[from..].iter().rev().copied().collect())
}
fn query_words(tr: &mut Rounds, lv: &Level) -> Result<Vec<u64>, Error> {
    tr.grind(lv.grind)?;
    Ok((0..lv.t.div_ceil(2)).map(|_| tr.word()).collect())
}
/// The rows in the order drawn, and each row once in rising order.
fn queries(lv: &Level, words: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let row = |q: usize| words[q % words.len()] >> (32 * (q / words.len())) & ((1 << lv.depth) - 1);
    let xs: Vec<u64> = (0..lv.t).map(row).collect();
    let mut distinct = xs.clone();
    distinct.sort_unstable();
    distinct.dedup();
    (xs, distinct)
}
/// eq(c, j) for the places j of a row.
fn eq_head(c: &[E<D>], len: usize) -> Vec<E<D>> {
    let k = (len.next_power_of_two().trailing_zeros() as usize).min(c.len());
    eq_table(&c[..k], c[k..].iter().map(|&x| E::ONE + x).product())
}
/// The row under these weights: words at level 0, else elements.
fn fold_row(level0: bool, row: &[u64], eqc: &[E<D>]) -> E<D> {
    if level0 {
        E::dot_k(eqc, row)
    } else {
        eqc.iter().zip(row.as_chunks::<D>().0).map(|(&e, w)| e * E::join(w)).sum()
    }
}
/// The rows of the last level, each with its first element restored.
fn last_rows(tr: &mut Rounds, lv: &Level, xs: &[u64], c: &[E<D>], g: &[E<D>]) -> Result<Vec<u64>, Error> {
    let eq = eq_table(c, E::ONE);
    let (inverse, mut rows) = (eq[0].inv(), Vec::with_capacity(xs.len() * lv.wd));
    for &x in xs {
        let rest = tr.hint(lv.wd - D)?;
        check(!eq[0].is_zero(), Check::DirectRow)?;
        rows.extend_from_slice(&((enc_at(g, x) + fold_row(false, rest, &eq[1..])) * inverse).0);
        rows.extend_from_slice(rest)
    }
    Ok(rows)
}
/// Climbs from the rows to the root, taking each open sibling from the proof.
fn climb(
    tr: &mut Rounds,
    (level, lv): (usize, &Level),
    xs: &[u64],
    rows: &[u64],
    root: &Digest,
) -> Result<(), Error> {
    let (mut at, mut known) = (xs.to_vec(), tr.placed((level, 0), lv.wd, xs, rows));
    for height in 1..=lv.depth {
        let (mut above, mut pairs, mut i) = (Vec::new(), Vec::new(), 0);
        while i < at.len() {
            let j = at[i];
            let both = j & 1 == 0 && at.get(i + 1) == Some(&(j + 1));
            let other = if both { &known[i + 1][..] } else { tr.hint(DIGEST)? };
            let (left, right) = if j & 1 == 0 { (&known[i][..], other) } else { (other, &known[i][..]) };
            above.push(j >> 1);
            pairs.extend_from_slice(left);
            pairs.extend_from_slice(right);
            i += 1 + usize::from(both)
        }
        known = tr.placed((level, height), 2 * DIGEST, &above, &pairs);
        at = above
    }
    check(known[..] == [*root], Check::Merkle)
}
/// Enc(u)(x).
fn enc_at(u: &[E<D>], x: u64) -> E<D> {
    let mut a = u.to_vec();
    let n = a.len().trailing_zeros() as usize;
    for b in (0..n).rev() {
        let o = omega(x >> b);
        for z in 0..1 << b {
            let h = a[z + (1 << b)].mul_k(o);
            a[z] += h
        }
        a.truncate(1 << b);
    }
    a[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::tests::planting;

    #[test]
    fn a_climb_compares_the_whole_root_and_opens_a_row_once() {
        let lv = Level { k: 1, n: 0, depth: 1, wd: 2, t: 3, grind: 0 };
        assert_eq!(queries(&lv, &[1 << 32 | 1, 0]), (alloc::vec![1, 0, 1], alloc::vec![0, 1]));
        let mut tr = Rounds::keyed(&[7; 8], 61, &[]);
        let rows = tr.placed((1, 0), 2, &[0, 1], &[1, 2, 3, 4]);
        let root = tr.placed((1, 1), 2 * DIGEST, &[0], rows.as_flattened())[0];
        assert_eq!(climb(&mut tr, (1, &lv), &[0, 1], &[1, 2, 3, 4], &root), Ok(()));
        for i in 0..DIGEST {
            let mut other = root;
            other[i] ^= 1;
            let got = climb(&mut tr, (1, &lv), &[0, 1], &[1, 2, 3, 4], &other);
            assert_eq!(got, Err(Error::Check(Check::Merkle)))
        }
    }

    /// One level over a constant table of two rows: one fold, one query and one last round. The draws are the
    /// fold's challenge, the query's word and the last challenge.
    #[test]
    fn unlucky_draws_and_a_zero_table_are_refused() {
        let lv = [Level { k: 1, n: 1, depth: 1, wd: 2 * D, t: 1, grind: 0 }];
        let opened = |g: u64, fold: u64, last: u64| {
            let (tr, e) = (Rounds::keyed(&[7; 8], 61, &[]), [g, 0, 0, 0]);
            let rows = tr.placed((0, 0), 2 * D, &[0, 1], [e; 4].as_flattened());
            let root = tr.placed((0, 1), 2 * DIGEST, &[0], rows.as_flattened())[0];
            let table = [g, 0, 0, 0, 0, 0, 0, 0];
            let proof = [&[0; 2 * D][..], &table, &e, &rows[1], &[0; 2 * D]].concat();
            let run =
                || open(&mut Rounds::keyed(&[7; 8], 61, &proof), &lv, root, E::ZERO, |_, _| Ok(E::ZERO));
            planting(0, &[fold, 0, 0, 0, 0, last, 0, 0, 0], run).0.map(drop)
        };
        assert_eq!(opened(5, 2, 3), Ok(()));
        assert_eq!(opened(5, 1, 3), Err(Error::Check(Check::DirectRow)));
        assert_eq!(opened(5, 2, 0), Err(Error::Check(Check::OpeningPoint)));
        assert_eq!(opened(0, 2, 3), Err(Error::Check(Check::OpeningValue)))
    }

    /// Two levels with true paths and a false claim. Each challenge after the folds of level 0 must differ from zero.
    #[test]
    fn a_zero_challenge_after_level_0_is_refused() {
        let lv = [(2, 2), (1, 2 * D)].map(|(n, wd)| Level { k: 1, n, depth: 1, wd, t: 1, grind: 0 });
        let (tr, e, round) = (Rounds::keyed(&[7; 8], 61, &[]), [5, 0, 0, 0], [0; 2 * D]);
        let rows = [
            tr.placed((0, 0), 2, &[0, 1], &[1, 2, 3, 4]),
            tr.placed((1, 0), 2 * D, &[0, 1], &[e; 4].concat()),
        ];
        let roots = [0, 1].map(|i| tr.placed((i, 1), 2 * DIGEST, &[0], rows[i].as_flattened())[0]);
        let first = [&round[..], &roots[1], &e, &[1, 2], &rows[0][1]].concat();
        let proof = [&first[..], &round, &[5, 0, 0, 0, 0, 0, 0, 0], &e, &rows[1][1], &round].concat();
        let opened = |[a, b, c]: [u64; 3]| {
            let drawn = [a, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, b, 0, 0, 0, 0, c, 0, 0, 0];
            let run =
                || open(&mut Rounds::keyed(&[7; 8], 61, &proof), &lv, roots[0], E::ONE, |_, _| Ok(E::ZERO));
            planting(0, &drawn, run).0.err()
        };
        let [last, point] = [Check::OpeningFinal, Check::OpeningPoint].map(|x| Some(Error::Check(x)));
        assert_eq!([[2, 3, 4], [0, 3, 4], [2, 0, 4], [2, 3, 0]].map(opened), [last, last, point, point])
    }
}
