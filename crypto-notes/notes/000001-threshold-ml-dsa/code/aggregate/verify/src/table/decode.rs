//! The packed form of a term list, which keeps the pinned files small. It decodes to the list of the plain
//! form.
//!
//! A file is "TRC2", a count n, and n bytes under an adaptive range coder. The bytes are LEB128 integers,
//! each on a channel that picks the coder's probabilities. They give, in order: the sizes, the tables, values
//! of K, coefficients, row patterns, templates, sets of tables, and the terms of each template. The
//! decoded list must be well formed. Loading tests it at one point, and a test ties it to the key's pieces.
#![allow(clippy::manual_range_contains, clippy::needless_range_loop)]
pub(crate) mod coder;
pub(crate) mod rows;
pub(crate) mod sections;
pub(crate) mod walk;
use crate::Error;
use crate::field::E;
use crate::field::kmul;
use crate::table::terms::Terms;
use crate::table::terms::sort_keys;
use alloc::vec::Vec;

use crate::table::decode::coder::*;
use crate::table::decode::sections::*;
use crate::table::decode::walk::*;

/// The most terms and the most template entries.
pub const MAX_TERMS: usize = 1 << 22;
pub const MAX_ENTRIES: usize = 1 << 22;
/// The Cantor basis, by elimination.
pub fn cantor_basis() -> [u64; 64] {
    let mut pivots = [(0u64, 0u64); 64];
    for j in 1..64usize {
        let x = 1u64 << j;
        let (v, p) = eliminate(&pivots, kmul(x, x) ^ x, x);
        pivots[top_bit(v)] = (v, p);
    }
    let mut b = [1u64; 64];
    for i in 1..64 {
        let (t, x) = eliminate(&pivots, b[i - 1], 0);
        debug_assert!(t == 0);
        b[i] = x;
    }
    b
}
/// Reduces an image v with its preimage p by the pivots.
fn eliminate(pivots: &[(u64, u64); 64], mut v: u64, mut p: u64) -> (u64, u64) {
    for k in 0..64 {
        if v >> (63 - k) & 1 == 1 {
            let (bv, bp) = pivots[63 - k];
            v ^= bv;
            p ^= bp
        }
    }
    (v, p)
}
fn top_bit(v: u64) -> usize {
    let mut k = 63;
    while k > 0 && v >> k == 0 {
        k -= 1
    }
    k
}

const BAD: Error = Error::Encoding;

/// A count or an index as a size, refused if it does not fit.
fn ix(x: u64) -> Result<usize, Error> {
    if x > usize::MAX as u64 {
        return Err(BAD);
    }
    Ok(x as usize)
}

/// Takes n from what is left of a cap.
fn spend(left: &mut u64, n: usize) -> Result<(), Error> {
    if n as u64 > *left {
        return Err(BAD);
    }
    *left -= n as u64;
    Ok(())
}

/// x^(2^-a) in K.
fn frob_inv(x: u64, a: u32) -> u64 {
    let mut y = x;
    for _ in 0..((64 - a) % 64) as usize {
        y = kmul(y, y)
    }
    y
}

/// The sections in turn, with work bounded by the count of bytes.
fn decode_from<const D: usize, S: Src>(
    mut rd: Rd<S>,
    nbytes: usize,
    max_terms: usize,
    max_entries: usize,
) -> Result<(Terms<D>, Rd<S>), Error> {
    let mut budget = 4 * nbytes as u64 + (1 << 16);
    let mu_max = rd.u32(0)?;
    let m_max = rd.u32(0)?;
    let lty = rd.u32(0)?;
    if mu_max > 29 || m_max > 30 || lty > 16 {
        return Err(BAD);
    }
    let ntypes = rd.count(0)?;
    if ntypes != 1usize << lty {
        return Err(BAD);
    }
    let types = read_types(&mut rd, ntypes)?;
    let kv = read_k_values(&mut rd)?;
    let coefs = read_coefs::<D, S>(&mut rd, &kv)?;
    let pats = read_patterns(&mut rd, &coefs, &mut budget)?;
    let trows = read_templates(&mut rd, pats.len(), max_entries as u64, &mut budget)?;
    let templates = built_templates(&trows, &pats, max_entries as u64, &mut budget)?;
    let sets = read_sets(&mut rd, ntypes)?;
    let mut keys = read_terms(&mut rd, trows.len(), &sets, &coefs, max_terms)?;
    sort_keys(&mut keys);
    let out = Terms { mu_max, m_max, lty, types, templates, terms: terms_of(&keys) };
    out.check_form()?;
    Ok((out, rd))
}

fn coded<'a>(b: &'a [u8], keep: bool) -> Result<Coded<'a>, Error> {
    if b.len() < 4 || b[0] != b'T' || b[1] != b'R' || b[2] != b'C' || b[3] != b'2' {
        return Err(BAD);
    }
    let mut plain = Rd { s: Plain { b, i: 4 } };
    let n = plain.v(0)?;
    let body = &b[plain.s.i..];
    if n > 1 << 24 || body.len() < 5 || body.len() as u64 > 2 * n + 64 || n > 8 * body.len() as u64 + 4096 {
        return Err(BAD);
    }
    if body[0] != 0 {
        return Err(BAD);
    }
    Ok(Coded {
        body,
        pos: 5,
        offset: (body[1] as u32) << 24 | (body[2] as u32) << 16 | (body[3] as u32) << 8 | body[4] as u32,
        width: u32::MAX,
        probs: alloc::vec![1024u16; 3 * CHANNELS * 256],
        n: n as usize,
        done: 0,
        out: if keep { Some(Vec::new()) } else { None },
    })
}

/// The list in a file. Exactly n bytes must be read.
pub fn decode<const D: usize>(b: &[u8]) -> Result<Terms<D>, Error> {
    let c = coded(b, false)?;
    let n = c.n;
    let (t, rd) = decode_from::<D, _>(Rd { s: c }, n, MAX_TERMS, MAX_ENTRIES)?;
    if rd.s.left() != 0 {
        return Err(BAD);
    }
    Ok(t)
}
