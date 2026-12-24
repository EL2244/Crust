//! An instance of the slot for virtual actions (Section 15): LOCK and STEP.
//! A row has the words (theta, s, y, R), the numbers (n, w, i, j), the bit lock, and a path under R.
use crate::checks::*;
use crate::history::Row;
use crate::net::Net;
use crate::word::*;

const LOCK: u8 = 128;
const OPEN: u8 = 129;
const STEP: u8 = 130;
const MU: u8 = 131;
const LEAF: u8 = 132;
pub const NODE: u8 = 133;
const WORD: u8 = 134;
pub const DEPTH: usize = 3;

pub fn blank() -> Row {
    Row { ws: vec![ZERO; 4], ns: vec![0; 4], bs: vec![false], path: vec![(false, ZERO); DEPTH] }
}

fn lock(r: &Row) -> bool {
    r.bs[0]
}

/// A STEP with y = 0 is a root, and uses epoch 0 and slot 0.
fn root(r: &Row) -> bool {
    r.ws[2] == ZERO
}

/// The key of a LOCK, with its birth epoch; mu of a STEP.
pub fn key(net: &Net, ak: W, r: &Row) -> (bool, W, u64) {
    (lock(r), if lock(r) { net.h(LOCK, &[r.ws[1], num(r.ns[0])]) } else { net.h(MU, &[ak, r.ws[1]]) }, r.ns[0])
}

pub fn alpha(net: &Net, ak: W, r: &Row) -> W {
    if lock(r) { net.h(OPEN, &[r.ws[0], key(net, ak, r).1, ZERO]) } else { net.h(STEP, &[r.ws[0], r.ws[3], r.ws[2]]) }
}

/// The tachygrams of a STEP.
pub fn pair(net: &Net, ak: W, e: u64, r: &Row) -> (W, W) {
    let (mu, e, i) = (key(net, ak, r).1, if root(r) { 0 } else { e }, if root(r) { 0 } else { r.ns[2] });
    (net.h(WORD, &[mu, [e, i, 0, 0]]), net.h(WORD, &[mu, [e, i, 1, 0]]))
}

/// The leaf that a STEP other than a root reads.
pub fn leaf(net: &Net, ak: W, e: u64, r: &Row) -> Option<W> {
    (!lock(r) && !root(r)).then(|| if r.ns[3] > 0 { net.h(WORD, &[key(net, ak, r).1, [e, r.ns[3], 0, 0]]) } else { r.ws[2] })
}

/// The leaf under R that grants a STEP its epoch and width.
pub fn grant(net: &Net, ak: W, e: u64, r: &Row) -> W {
    net.h(LEAF, &[key(net, ak, r).1, num2(if root(r) { 0 } else { e }, r.ns[1])])
}

pub fn check(net: &Net, ak: W, e: u64, r: &Row) -> Verdict {
    let (n, w, i, j, step) = (r.ns[0], r.ns[1], r.ns[2], r.ns[3], !lock(r) && !root(r));
    net.need(slot(32), !lock(r) || n <= e)?;
    net.need(slot(33), !lock(r) || e.wrapping_sub(n) < net.p.lock_age)?;
    net.need(slot(34), lock(r) || net.climb(NODE, grant(net, ak, e, r), &r.path) == r.ws[3])?;
    net.need(slot(35), !step || j < i)?;
    net.need(slot(36), !step || i.wrapping_sub(j) <= w)?;
    net.need(slot(37), w < 8)?;
    net.need(slot(38), i < 1 << 32)
}
