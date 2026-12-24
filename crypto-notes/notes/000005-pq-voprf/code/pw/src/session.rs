//! The client's side of an evaluation.

use crate::fail::{Error, check, need};
use crate::host::{Host, Named};
use crate::strings::{put32, same};
use alloc::vec::Vec;
use sylvanite_ct::public_slice;

/// A session and the length of its response.
pub struct Pending<S> {
    pub state: S,
    pub len: usize,
}

/// A session is taken out of its place when it is used.
pub type Sessions<S> = Vec<Option<Pending<S>>>;

pub fn claim<S>(all: &mut Sessions<S>, i: usize) -> Option<Pending<S>> {
    core::mem::replace(&mut all[i], None)
}

/// Evaluations at enrolment. A plain suite asks twice and compares, to catch faults.
pub fn enrolment<H: Host>(h: &H, kref: &[u8]) -> Result<usize, Error> {
    let s = need(Error::UnknownKey, h.shape(kref))?;
    Ok(if s.verifiable { 1 } else { 2 })
}

/// Blinds `x` and appends the request to `out`.
pub fn ask<H: Host>(
    h: &mut H,
    k: &Named<H::Key>,
    tag: &[u8],
    x: &[u8],
    out: &mut Vec<u8>,
) -> Result<Pending<H::State>, Error> {
    let s = need(Error::UnknownKey, h.shape(&k.kref))?;
    // The server computes the same tag.
    public_slice(tag);
    let (request, state) = need(Error::Oprf, h.blind(&k.key, tag, x))?;
    put32(out, &request);
    Ok(Pending { state, len: s.response })
}

/// As `ask`, adding the session to a list.
pub fn ask_into<H: Host>(
    h: &mut H,
    k: &Named<H::Key>,
    tag: &[u8],
    x: &[u8],
    out: &mut Vec<u8>,
    all: &mut Sessions<H::State>,
) -> Result<(), Error> {
    all.push(Some(ask(h, k, tag, x, out)?));
    Ok(())
}

/// `n` requests on one input.
pub fn ask_n<H: Host>(
    h: &mut H,
    k: &Named<H::Key>,
    tag: &[u8],
    x: &[u8],
    n: usize,
    out: &mut Vec<u8>,
) -> Result<Sessions<H::State>, Error> {
    let mut all = Vec::new();
    let mut status = Ok(());
    let mut i = 0;
    while status.is_ok() && i < n {
        status = ask_into(h, k, tag, x, out, &mut all);
        i += 1;
    }
    status?;
    Ok(all)
}

fn one<H: Host>(
    h: &mut H,
    p: Option<Pending<H::State>>,
    b: &[u8],
    at: &mut usize,
    out: &mut Vec<Vec<u8>>,
) -> Result<(), Error> {
    let p = need(Error::Malformed, p)?;
    check(Error::BadServer, p.len <= b.len() - *at)?;
    out.push(need(Error::BadServer, h.finalize(p.state, &b[*at..*at + p.len]))?);
    *at += p.len;
    Ok(())
}

/// Reads one response for each session. Returns the outputs and the number of bytes read.
pub fn finalize<H: Host>(
    h: &mut H,
    mut sessions: Sessions<H::State>,
    b: &[u8],
) -> Result<(Vec<Vec<u8>>, usize), Error> {
    let mut out = Vec::new();
    let mut at = 0;
    let mut status = Ok(());
    let mut i = 0;
    while status.is_ok() && i < sessions.len() {
        status = one(h, claim(&mut sessions, i), b, &mut at, &mut out);
        i += 1;
    }
    status?;
    Ok((out, at))
}

fn all_same(ys: &[Vec<u8>]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < ys.len() {
        ok = same(&ys[i], &ys[0]);
        i += 1;
    }
    ok
}

/// The output, if all responses give the same one.
pub fn agree<H: Host>(h: &mut H, sessions: Sessions<H::State>, b: &[u8]) -> Result<Vec<u8>, Error> {
    let (ys, at) = finalize(h, sessions, b)?;
    check(Error::Malformed, ys.len() > 0)?;
    check(Error::BadServer, at == b.len() && all_same(&ys))?;
    Ok(ys[0].clone())
}
