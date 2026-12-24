//! The terms: for each template, blocks of runs, each block for a set of tables.

use crate::table::decode::coder::*;
use crate::table::decode::rows::*;
use crate::table::decode::*;
use crate::table::terms::Key;
use crate::table::terms::Run;
use crate::table::terms::Term;
use crate::table::terms::four;
use crate::table::terms::from_four;

/// What passes from one run to the next.
struct Walk {
    keys: Vec<Key>,
    /// Changes from the run at the same place in the block before.
    near: Vec<Record>,
    /// Changes from the run before, with the length.
    far: Vec<Record>,
    r0: i64,
    off: i64,
}

fn add(a: i64, b: i64) -> Result<i64, Error> {
    a.checked_add(b).ok_or(BAD)
}
/// The first row, first column and length of run k.
fn read_start<S: Src>(rd: &mut Rd<S>, w: &mut Walk, before: &[Record], k: usize) -> Result<Record, Error> {
    if k < before.len() {
        let q = before[k];
        let x = mtf(rd, &mut w.near, 24, true)?;
        Ok((add(q.0, x.0)?, add(q.1, x.1)?, add(q.2, x.2)?))
    } else {
        let x = mtf(rd, &mut w.far, 28, false)?;
        let r0 = add(w.r0, x.0)?;
        let off = add(w.off, x.1)?;
        Ok((r0, add(r0, off)?, x.2))
    }
}
fn read_strides<S: Src>(rd: &mut Rd<S>, kind: u64) -> Result<(u64, u64), Error> {
    if kind == 0 {
        Ok((0, 0))
    } else if kind == 1 {
        Ok((1, 1))
    } else if kind == 2 {
        Ok((1, 0))
    } else if kind == 3 {
        Ok((0, 1))
    } else {
        let sr = rd.v(32)?;
        Ok((sr, rd.v(32)?))
    }
}
fn read_run_coef<const D: usize, S: Src>(rd: &mut Rd<S>, coefs: &[E<D>], given: bool) -> Result<E<D>, Error> {
    if !given {
        return Ok(E::ONE);
    }
    let i = rd.v(33)?;
    if i == 0 {
        return Err(BAD);
    }
    coef_at(coefs, i)
}
/// Appends the key once for each table of the set.
fn for_types(keys: &mut Vec<Key>, set: &[u64], mut key: Key, max_terms: usize) -> Result<(), Error> {
    for i in 0..set.len() {
        if keys.len() >= max_terms {
            return Err(BAD);
        }
        key[0] = set[i];
        keys.push(key);
    }
    Ok(())
}
/// Run k of a block, as a key with table and template left zero.
fn read_run<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    w: &mut Walk,
    before: &[Record],
    k: usize,
    coefs: &[E<D>],
) -> Result<(Key, Record), Error> {
    let h = rd.v(23)?;
    if h > 15 || h % 8 > 4 {
        return Err(BAD);
    }
    let kind = h % 8;
    let (r0, c0, len) = read_start(rd, w, before, k)?;
    if r0 < 0 || c0 < 0 || len < 1 {
        return Err(BAD);
    }
    let (sr, sc) = read_strides(rd, kind)?;
    if (kind == 0) != (len == 1) {
        return Err(BAD);
    }
    let e = four(read_run_coef(rd, coefs, h >= 8)?);
    w.r0 = r0;
    w.off = c0 - r0;
    Ok(([0, 0, r0 as u64, sr, c0 as u64, sc, len as u64, e[0], e[1], e[2], e[3]], (r0, c0, len)))
}
/// A block. It gives the starts of its runs.
fn read_block<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    w: &mut Walk,
    before: &[Record],
    tpl: u32,
    (sets, coefs, max_terms): (&[Vec<u64>], &[E<D>], usize),
) -> Result<Vec<Record>, Error> {
    let si = ix(rd.v(21)?)?;
    if si >= sets.len() {
        return Err(BAD);
    }
    let nr = rd.count(22)?;
    let mut block = Vec::new();
    for k in 0..nr {
        block.push(read_keyed_run(rd, w, (before, k), tpl, (&sets[si], coefs, max_terms))?);
    }
    Ok(block)
}
fn read_keyed_run<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    w: &mut Walk,
    (before, k): (&[Record], usize),
    tpl: u32,
    (set, coefs, max_terms): (&[u64], &[E<D>], usize),
) -> Result<Record, Error> {
    let (mut key, start) = read_run(rd, w, before, k, coefs)?;
    key[1] = tpl as u64;
    for_types(&mut w.keys, set, key, max_terms)?;
    Ok(start)
}
fn read_blocks<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    w: &mut Walk,
    tpl: u32,
    (sets, coefs, max_terms): (&[Vec<u64>], &[E<D>], usize),
) -> Result<(), Error> {
    let nb = rd.count(20)?;
    if nb > sets.len() {
        return Err(BAD);
    }
    let mut before = Vec::new();
    for _ in 0..nb {
        before = read_block(rd, w, &before, tpl, (sets, coefs, max_terms))?;
    }
    Ok(())
}
/// The terms of all templates, as keys.
pub(crate) fn read_terms<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    nt: usize,
    sets: &[Vec<u64>],
    coefs: &[E<D>],
    max_terms: usize,
) -> Result<Vec<Key>, Error> {
    let mut w = Walk { keys: Vec::new(), near: Vec::new(), far: Vec::new(), r0: 0, off: 0 };
    for j in 0..nt {
        read_blocks(rd, &mut w, j as u32, (sets, coefs, max_terms))?;
    }
    Ok(w.keys)
}
pub(crate) fn terms_of<const D: usize>(keys: &[Key]) -> Vec<Term<D>> {
    let mut terms = Vec::with_capacity(keys.len());
    for i in 0..keys.len() {
        let [ty, tpl, r0, sr, c0, sc, len, a, b, c, d] = keys[i];
        let run = Run { r0, sr, c0, sc, len };
        terms.push(Term { ty: ty as u32, tpl: tpl as u32, run, coef: from_four([a, b, c, d]) });
    }
    terms
}
