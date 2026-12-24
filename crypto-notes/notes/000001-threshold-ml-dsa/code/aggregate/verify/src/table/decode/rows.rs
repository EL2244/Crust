//! The rows of a template, and move-to-front lists.

use crate::table::decode::coder::*;
use crate::table::decode::*;

/// A row: its key (matrix and row), its pattern and its shift.
pub(crate) type Row = [u64; 3];

/// The number after "last" by the change ch, which is at least 1 after the first.
pub(crate) fn following(last: Option<u64>, ch: u64) -> Result<u64, Error> {
    match last {
        None => Ok(ch),
        Some(k) => {
            if ch == 0 {
                return Err(BAD);
            }
            k.checked_add(ch).ok_or(BAD)
        }
    }
}

/// Appends rows whose keys and shifts move by fixed steps.
fn progression(
    rows: &mut Vec<Row>,
    cnt: usize,
    pat: u64,
    lim: u64,
    (k0, step): (u64, u64),
    (s0, sstep): (i64, i64),
) -> Result<u64, Error> {
    let (mut k, mut s) = (k0, s0);
    for j in 0..cnt {
        if j > 0 {
            k = k.checked_add(step).ok_or(BAD)?;
            s = s.checked_add(sstep).ok_or(BAD)?
        }
        if k >= lim || s < 0 || s >= 64 {
            return Err(BAD);
        }
        rows.push([k, pat, s as u64]);
    }
    Ok(k)
}

/// One row or one progression. It gives the last key.
fn read_row<S: Src>(
    rd: &mut Rd<S>,
    rows: &mut Vec<Row>,
    key: Option<u64>,
    n: usize,
    npat: usize,
    lim: u64,
) -> Result<u64, Error> {
    let op = rd.v(11)?;
    if op & 1 == 0 {
        let k = following(key, op >> 1)?;
        let pat = rd.v(12)?;
        let shift = rd.v(13)?;
        if pat >= npat as u64 || k >= lim || shift >= 64 {
            return Err(BAD);
        }
        rows.push([k, pat, shift]);
        Ok(k)
    } else {
        let cnt = ix(op >> 1)?;
        if cnt < 3 || cnt > n - rows.len() {
            return Err(BAD);
        }
        let k0 = following(key, rd.v(11)?)?;
        let pat = rd.v(12)?;
        let shift = rd.v(13)?;
        let step = rd.v(14)?;
        let sstep = rd.z(15)?;
        if pat >= npat as u64 || step == 0 || shift >= 64 {
            return Err(BAD);
        }
        progression(rows, cnt, pat, lim, (k0, step), (shift as i64, sstep))
    }
}

/// At most "max" rows.
pub(crate) fn read_rows<S: Src>(rd: &mut Rd<S>, npat: usize, max: usize, rb: u32) -> Result<Vec<Row>, Error> {
    let n = rd.v(10)?;
    if n > max as u64 {
        return Err(BAD);
    }
    let n = n as usize;
    let lim = 4u64 << rb;
    let mut rows = Vec::with_capacity(n);
    let mut key: Option<u64> = None;
    while rows.len() < n {
        key = Some(read_row(rd, &mut rows, key, n, npat, lim)?);
    }
    Ok(rows)
}

pub(crate) type Record = (i64, i64, i64);

/// The list with x at its front and without place i, cut to sixteen records.
fn to_front(list: &[Record], x: Record, i: usize) -> Vec<Record> {
    let mut out = Vec::with_capacity(16);
    out.push(x);
    let mut k = 0;
    while k < list.len() && out.len() < 16 {
        if k != i {
            out.push(list[k])
        }
        k += 1;
    }
    out
}

/// A new record from the three channels after ch.
fn new_record<S: Src>(rd: &mut Rd<S>, ch: usize, signed: bool) -> Result<Record, Error> {
    let a = rd.z(ch + 1)?;
    let b = rd.z(ch + 2)?;
    if signed {
        return Ok((a, b, rd.z(ch + 3)?));
    }
    let c = rd.v(ch + 3)?;
    if c > i64::MAX as u64 {
        return Err(BAD);
    }
    Ok((a, b, c as i64))
}

/// A record by its place in the list, or a new one after the index 16.
pub(crate) fn mtf<S: Src>(
    rd: &mut Rd<S>,
    list: &mut Vec<Record>,
    ch: usize,
    signed: bool,
) -> Result<Record, Error> {
    let i = ix(rd.v(ch)?)?;
    let x = if i == 16 {
        new_record(rd, ch, signed)?
    } else if i < list.len() {
        list[i]
    } else {
        return Err(BAD);
    };
    *list = to_front(list, x, i);
    Ok(x)
}
