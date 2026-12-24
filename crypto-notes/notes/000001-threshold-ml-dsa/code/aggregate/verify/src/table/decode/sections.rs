//! The sections before the terms.

use crate::table::decode::coder::*;
use crate::table::decode::rows::*;
use crate::table::decode::*;
use crate::table::terms::Template;
use crate::table::terms::TypeDims;
use crate::table::terms::four;
use crate::table::terms::from_four;

pub(crate) fn read_types<S: Src>(rd: &mut Rd<S>, ntypes: usize) -> Result<Vec<TypeDims>, Error> {
    let mut types = Vec::with_capacity(ntypes);
    for _ in 0..ntypes {
        let mu = rd.u32(0)?;
        let m = rd.u32(0)?;
        let rb = rd.u32(0)?;
        types.push(TypeDims { mu, m, rb })
    }
    Ok(types)
}

fn read_k_value<S: Src>(rd: &mut Rd<S>, cantor: &[u64; 64]) -> Result<u64, Error> {
    let fam = rd.v(1)?;
    let x = rd.v(2)?;
    if fam == 0 {
        Ok(x)
    } else if fam == 1 && x < 64 {
        Ok(1u64 << x)
    } else if fam == 2 && x < 64 {
        Ok(cantor[x as usize])
    } else if fam == 3 && x < 4096 {
        Ok(frob_inv(1u64 << (x / 64), (x % 64) as u32))
    } else {
        Err(BAD)
    }
}
/// Values of K, each by a family and an argument.
pub(crate) fn read_k_values<S: Src>(rd: &mut Rd<S>) -> Result<Vec<u64>, Error> {
    let cantor = cantor_basis();
    let nk = rd.count(3)?;
    let mut kv = Vec::with_capacity(nk);
    for _ in 0..nk {
        kv.push(read_k_value(rd, &cantor)?);
    }
    Ok(kv)
}

fn k_at(kv: &[u64], i: u64) -> Result<u64, Error> {
    let i = ix(i)?;
    if i < kv.len() { Ok(kv[i]) } else { Err(BAD) }
}
/// A limb: 0 for zero, else one more than its place among the values.
fn read_limb<S: Src>(rd: &mut Rd<S>, kv: &[u64]) -> Result<u64, Error> {
    let v = rd.v(5)?;
    if v == 0 { Ok(0) } else { k_at(kv, v - 1) }
}
fn read_limbs<const D: usize, S: Src>(rd: &mut Rd<S>, kv: &[u64]) -> Result<E<D>, Error> {
    let a = read_limb(rd, kv)?;
    let b = read_limb(rd, kv)?;
    let c = read_limb(rd, kv)?;
    let d = if D > 3 { read_limb(rd, kv)? } else { 0 };
    Ok(from_four([a, b, c, d]))
}
fn read_coef<const D: usize, S: Src>(rd: &mut Rd<S>, kv: &[u64]) -> Result<E<D>, Error> {
    let l = rd.v(4)?;
    let e = if l < D as u64 {
        let mut e = E::<D>::ZERO;
        e.0[l as usize] = k_at(kv, rd.v(5)?)?;
        e
    } else if l == D as u64 {
        read_limbs(rd, kv)?
    } else {
        return Err(BAD);
    };
    if e.is_zero() || e == E::ONE {
        return Err(BAD);
    }
    Ok(e)
}
/// Coefficients, each one value at one limb or all limbs.
pub(crate) fn read_coefs<const D: usize, S: Src>(rd: &mut Rd<S>, kv: &[u64]) -> Result<Vec<E<D>>, Error> {
    let nc = rd.count(3)?;
    let mut coefs = Vec::with_capacity(nc);
    for _ in 0..nc {
        coefs.push(read_coef(rd, kv)?);
    }
    Ok(coefs)
}
/// Coefficient i, where 0 names the element 1.
pub(crate) fn coef_at<const D: usize>(coefs: &[E<D>], i: u64) -> Result<E<D>, Error> {
    if i == 0 {
        return Ok(E::ONE);
    }
    let i = ix(i)? - 1;
    if i < coefs.len() { Ok(coefs[i]) } else { Err(BAD) }
}

/// The columns of a row pattern with their values.
type Pattern<const D: usize> = Vec<(u64, E<D>)>;

/// Appends k Y^l at column c + l, for each limb l.
fn spread<const D: usize>(items: &mut Pattern<D>, c: u64, k: E<D>) {
    for l in 0..D {
        items.push((c + l as u64, k * E::basis(l)))
    }
}
/// Appends Y^l (X^(z + j))^(2^-a) at column c + j, for j < n.
fn generated<const D: usize>(items: &mut Pattern<D>, c: u64, (l, a, z): (u64, u64, u64), n: u64) {
    for j in 0..n as usize {
        let j = j as u64;
        items.push((c + j, E::basis(l as usize).mul_k(frob_inv(1u64 << (z + j), a as u32))))
    }
}
/// One item of a pattern: a value, a spread or a generated run.
fn read_item<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    coefs: &[E<D>],
    items: &mut Pattern<D>,
) -> Result<(), Error> {
    let v = rd.v(7)?;
    let (c, kind, pay) = (v % 64, (v / 64) % 4, v / 256);
    if kind == 0 {
        items.push((c, coef_at(coefs, pay)?));
    } else if kind == 1 {
        let k = coef_at(coefs, pay)?;
        if c + D as u64 > 64 {
            return Err(BAD);
        }
        spread(items, c, k);
    } else if kind == 2 {
        let (l, a, z) = (pay % 4, pay / 4 % 64, pay / 256);
        let n = rd.v(8)?;
        if l >= D as u64 || z >= 64 || n < 3 || n > 64 || z + n > 64 || c + n > 64 {
            return Err(BAD);
        }
        generated(items, c, (l, a, z), n);
    } else {
        return Err(BAD);
    }
    Ok(())
}
fn read_pattern<const D: usize, S: Src>(rd: &mut Rd<S>, coefs: &[E<D>]) -> Result<Pattern<D>, Error> {
    let ni = rd.count(6)?;
    if ni == 0 || ni > 64 {
        return Err(BAD);
    }
    let mut items = Vec::new();
    for _ in 0..ni {
        read_item(rd, coefs, &mut items)?;
    }
    Ok(items)
}
pub(crate) fn read_patterns<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    coefs: &[E<D>],
    budget: &mut u64,
) -> Result<Vec<Pattern<D>>, Error> {
    let np = rd.count(3)?;
    let mut pats = Vec::with_capacity(np);
    for _ in 0..np {
        pats.push(read_paid_pattern(rd, coefs, budget)?);
    }
    Ok(pats)
}
fn read_paid_pattern<const D: usize, S: Src>(
    rd: &mut Rd<S>,
    coefs: &[E<D>],
    budget: &mut u64,
) -> Result<Pattern<D>, Error> {
    let items = read_pattern(rd, coefs)?;
    spend(budget, items.len())?;
    Ok(items)
}
fn read_following<S: Src>(
    rd: &mut Rd<S>,
    last: Option<u64>,
    context: usize,
    bound: usize,
) -> Result<u64, Error> {
    let x = following(last, rd.v(context)?)?;
    if x >= bound as u64 {
        return Err(BAD);
    }
    Ok(x)
}

/// The rising places that a template drops from an earlier one.
fn read_dropped<S: Src>(rd: &mut Rd<S>, nbase: usize) -> Result<Vec<u64>, Error> {
    let ndrop = rd.count(16)?;
    let mut drop = Vec::new();
    let mut last: Option<u64> = None;
    for _ in 0..ndrop {
        let idx = read_following(rd, last, 17, nbase)?;
        last = Some(idx);
        drop.push(idx);
    }
    Ok(drop)
}
fn keep(rows: &mut Vec<Row>, base: &[Row], drop: &[u64]) {
    let mut d = 0;
    for i in 0..base.len() {
        if d < drop.len() && drop[d] == i as u64 { d += 1 } else { rows.push(base[i]) }
    }
}
/// Whether two neighbours share their first word.
fn repeats<const N: usize>(v: &[[u64; N]]) -> bool {
    let mut i = 1;
    while i < v.len() && v[i - 1][0] != v[i][0] {
        i += 1
    }
    i < v.len()
}
type Rows = (u32, Vec<Row>);

/// A template, given whole or as a change of an earlier one.
fn read_template<S: Src>(rd: &mut Rd<S>, np: usize, earlier: &[Rows]) -> Result<Rows, Error> {
    let h = rd.v(9)?;
    if h & 1 == 0 {
        if h != 10 && h != 12 {
            return Err(BAD);
        }
        let rb = (h >> 1) as u32;
        return Ok((rb, read_rows(rd, np, 4 << rb, rb)?));
    }
    let d = ix(h >> 1)?;
    if d == 0 || d > earlier.len() {
        return Err(BAD);
    }
    let (rb, base) = &earlier[earlier.len() - d];
    let drop = read_dropped(rd, base.len())?;
    let mut rows = read_rows(rd, np, 4096, *rb)?;
    keep(&mut rows, base, &drop);
    sort_keys(&mut rows);
    if repeats(&rows) {
        return Err(BAD);
    }
    Ok((*rb, rows))
}
pub(crate) fn read_templates<S: Src>(
    rd: &mut Rd<S>,
    np: usize,
    mut room: u64,
    budget: &mut u64,
) -> Result<Vec<Rows>, Error> {
    let nt = rd.count(3)?;
    let mut trows = Vec::with_capacity(nt);
    for _ in 0..nt {
        let t = read_paid_template(rd, np, &trows, &mut room, budget)?;
        trows.push(t);
    }
    Ok(trows)
}
fn read_paid_template<S: Src>(
    rd: &mut Rd<S>,
    np: usize,
    earlier: &[Rows],
    room: &mut u64,
    budget: &mut u64,
) -> Result<Rows, Error> {
    let t = read_template(rd, np, earlier)?;
    spend(room, t.1.len())?;
    spend(budget, t.1.len())?;
    Ok(t)
}

/// An entry as it is sorted: its position, then its limbs.
type Placed = [u64; 5];

/// Appends the entries of a pattern, shifted, in the row at this position.
fn place_row<const D: usize>(
    out: &mut Vec<Placed>,
    pat: &[(u64, E<D>)],
    at: u64,
    shift: u64,
) -> Result<(), Error> {
    for i in 0..pat.len() {
        let (c, e) = pat[i];
        if c >= 64 || shift >= 64 - c {
            return Err(BAD);
        }
        let w = four(e);
        out.push([at + shift + c, w[0], w[1], w[2], w[3]]);
    }
    Ok(())
}
fn place_rows<const D: usize>(
    t: &Rows,
    pats: &[Pattern<D>],
    room: &mut u64,
    budget: &mut u64,
) -> Result<Vec<Placed>, Error> {
    let mut out = Vec::new();
    for i in 0..t.1.len() {
        let [key, pat, shift] = t.1[i];
        if key / 4 >= 1u64 << t.0 || pat >= pats.len() as u64 {
            return Err(BAD);
        }
        let pat = &pats[pat as usize];
        spend(room, pat.len())?;
        spend(budget, pat.len())?;
        place_row(&mut out, pat, 4096 * (key % 4) + 64 * (key / 4), shift)?;
    }
    Ok(out)
}
fn entries_of<const D: usize>(placed: &[Placed]) -> Vec<(u8, u8, u8, E<D>)> {
    let mut entries = Vec::with_capacity(placed.len());
    for i in 0..placed.len() {
        let [p, a, b, c, d] = placed[i];
        entries.push(((p / 4096) as u8, (p / 64 % 64) as u8, (p % 64) as u8, from_four([a, b, c, d])));
    }
    entries
}
/// The templates with their entries in order.
pub(crate) fn built_templates<const D: usize>(
    trows: &[Rows],
    pats: &[Pattern<D>],
    mut room: u64,
    budget: &mut u64,
) -> Result<Vec<Template<D>>, Error> {
    let mut templates = Vec::with_capacity(trows.len());
    for j in 0..trows.len() {
        let mut placed = place_rows(&trows[j], pats, &mut room, budget)?;
        sort_keys(&mut placed);
        if placed.is_empty() || repeats(&placed) {
            return Err(BAD);
        }
        templates.push(Template { rb: trows[j].0, entries: entries_of(&placed) });
    }
    Ok(templates)
}

fn read_set<S: Src>(rd: &mut Rd<S>, ntypes: usize) -> Result<Vec<u64>, Error> {
    let size = rd.count(18)?;
    if size == 0 || size > ntypes {
        return Err(BAD);
    }
    let mut set = Vec::with_capacity(size);
    let mut last: Option<u64> = None;
    for _ in 0..size {
        let t = read_following(rd, last, 19, ntypes)?;
        last = Some(t);
        set.push(t);
    }
    Ok(set)
}
/// Sets of tables that share terms.
pub(crate) fn read_sets<S: Src>(rd: &mut Rd<S>, ntypes: usize) -> Result<Vec<Vec<u64>>, Error> {
    let nsets = rd.count(18)?;
    let mut sets = Vec::with_capacity(nsets);
    for _ in 0..nsets {
        sets.push(read_set(rd, ntypes)?);
    }
    Ok(sets)
}
