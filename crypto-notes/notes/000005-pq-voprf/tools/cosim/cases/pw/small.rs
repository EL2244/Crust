//! strings, stretch, quota, gate, session, envelope, hashing, refs.
use sylvanite_core::params::REF_LEN;
use crate::cosim::rig::*;
use crate::envelope::disclose;
use crate::fail::Error;
use crate::gate::{evaluate, Ask};
use crate::hashing::{frame, tag};
use crate::quota::{charge, spend, Allowance, Rate};
use crate::session::{agree, Pending};
use crate::stretch::Stretch;
use alloc::vec::Vec;
use sylvanite_core::cosim::util::bytes;

/// runs: 60
pub fn buckets(x: &[u64; 16]) -> Vec<u64> {
    let r = [Rate { burst: x[0], every_ms: x[1] }, Rate { burst: x[2], every_ms: x[3] }];
    match charge(r, [x[4], x[5]], x[6], x[7]) {
        Ok(v) => v.to_vec(),
        Err(e) => single(code(e)),
    }
}

/// runs: 8, counted
pub fn spending(x: &[u64; 16]) -> Vec<u64> {
    let mut t = One { at: [0; 2], full: x[0] % 2 == 1, writes: 0, bad: NEVER };
    let r = [Rate { burst: 2, every_ms: 1000 }, Rate { burst: 9, every_ms: 1 }];
    let mut out = Vec::new();
    status(spend(&mut t, r, b"n", 5, 1 + x[0] / 2, true), &mut out);
    out.extend_from_slice(&t.at);
    out
}

/// runs: 10, counted
pub fn costs(x: &[u64; 16]) -> Vec<u64> {
    let c = [(19456, 2, 1), (1, 2, 1), (1 << 22, 1, 1), (19456, 1, 1), (1 << 21, 3, 1), (19456, 2, 0), (19456, 2, 17), (19456, 3, 1), (20000, 2, 16), (19456, 2, 16)];
    let (a, b, l) = c[x[0] as usize];
    let mut out = Vec::new();
    match Stretch::new(a, b, l) {
        Ok(s) => out.extend_from_slice(&[s.same(&COSTS) as u64, (s == COSTS) as u64, s.clone().kib as u64]),
        Err(e) => out.push(code(e)),
    }
    status(Stretch::read(&COSTS.bytes()[..x[0] as usize + 2]), &mut out);
    out.push((Error::Limited(x[0]) == Error::Limited(3).clone()) as u64);
    out.push((Error::Host == Error::Oprf) as u64);
    out.push((Error::Host == Error::Host) as u64);
    out
}

/// runs: 6, counted
pub fn asking(x: &[u64; 16]) -> Vec<u64> {
    let mut h = rig();
    let mut t = table();
    t.bad = x[0];
    let asks = pair(Ask { kref: single(1), request: alloc::vec![0; 9] }, Ask { kref: single(1), request: alloc::vec![1; 5 + x[0] as usize] });
    let n = if x[0] < 3 { 1 } else { 2 };
    let mut b = Allowance { table: t, rates: WIDE, name: single(1), now: 9 };
    let mut out = Vec::new();
    match evaluate(&mut h, &single(named(single(1), 3)), &unseen(), b"t", &asks[..n], &mut b) {
        Ok((r, fresh)) => {
            maybe(&r, &mut out);
            out.push(fresh.len() as u64);
        }
        Err(e) => out.push(code(e)),
    }
    h.bad = h.calls + 1;
    let Ok((_, all)) = evaluate(&mut h, &single(named(single(1), 3)), &unseen(), b"t", &asks[..1], &mut b) else { return out };
    status(evaluate(&mut h, &single(named(single(1), 3)), &Seen { all }, b"t", &asks[..1], &mut b), &mut out);
    let long = single(Ask { kref: single(1), request: alloc::vec![0; 11] });
    status(evaluate(&mut h, &single(named(single(1), 3)), &unseen(), b"t", &long, &mut b), &mut out);
    out
}

/// runs: 1
pub fn odd_calls(x: &[u64; 16]) -> Vec<u64> {
    let mut h = rig();
    let mut out = Vec::new();
    put(agree(&mut h, Vec::new(), &[]), &mut out);
    put(agree(&mut h, single(None), &[]), &mut out);
    let both = pair(Some(Pending { state: 1, len: 9 }), Some(Pending { state: 2, len: 9 }));
    put(agree(&mut h, both, &[0; 18]), &mut out);
    put(disclose(&[1], &[], &[0; 9]), &mut out);
    out.push(crate::strings::same(&[1], &[]) as u64);
    put(tag(&[0; 256], &[], &[]), &mut out);
    put(tag(&[], &[], &[0; 256]), &mut out);
    note(&frame(b"a").mask(&bytes(x[0], 140)), &mut out);
    out
}

/// runs: 8, counted
pub fn many_references(x: &[u64; 16]) -> Vec<u64> {
    let (first, len) = [(2, REF_LEN), (4, REF_LEN), (9, REF_LEN), (1, REF_LEN), (5, REF_LEN), (2, REF_LEN + 1), (2, 300), (3, 0)][x[0] as usize];
    let kref = alloc::vec![first; len];
    let mut out = Vec::new();
    match crate::refs::lengths(&kref) {
        Some(s) => out.extend_from_slice(&[s.verifiable as u64, s.min_request as u64, s.max_request as u64, s.response as u64]),
        None => out.push(9),
    }
    out.push(crate::refs::code(&kref).is_some() as u64);
    status(crate::refs::unstore(&[]), &mut out);
    status(crate::refs::unstore(&[0]), &mut out);
    status(crate::refs::unstore(&[0; REF_LEN]), &mut out);
    let Ok(mut b) = crate::refs::stored(&kref, &[7]) else { return out };
    note(&b, &mut out);
    status(crate::refs::unstore(&b), &mut out);
    b[len + 1] ^= 1;
    status(crate::refs::unstore(&b), &mut out);
    out
}
