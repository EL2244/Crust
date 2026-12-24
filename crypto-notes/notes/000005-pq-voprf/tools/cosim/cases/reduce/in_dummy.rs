use super::*;
use crate::cosim::aid::*;
use crate::cosim::walk::sum;
use sylvanite_core::keygen::shorten;
use sylvanite_core::suites::toy;

/// runs: 2, counted
pub fn dummies(x: &[u64; 16]) -> Vec<u64> {
    let id = 0x90 + 16 * x[0] as u8;
    let cx = Ctx::new(&toy(id));
    let (pk, _) = keys(&cx, x[1]);
    let (info, long, huge) = (alloc::vec![3u8; 1 - x[0] as usize], alloc::vec![1u8; 65535], alloc::vec![0u8; CUT]);
    let Some(key) = load(&cx, &pk) else { panic!() };
    let r = reference(&cx, &key.kid);
    let Ok(sh) = shorten(&cx, &pk) else { panic!() };
    let mut out = Vec::new();
    out.extend_from_slice(&[load(&cx, &huge).is_some() as u64, vet(&cx, &pk[..9], &r).is_some() as u64, vet(&cx, &pk, &[]).is_some() as u64]);
    out.extend_from_slice(&[stored(&cx, &sh, &r).is_some() as u64, stored(&cx, &sh, &[]).is_some() as u64, stored(&cx, &pk, &r).is_some() as u64]);
    out.push(prepare(&cx, &key, &info, &[], 0).is_some() as u64);
    out.push(prepare(&cx, &key, &info, &m1(&long), 0).is_some() as u64);
    out.push(prepare(&cx, &key, &long, &m1(&[]), 0).is_some() as u64);
    let Some(tw) = prepare(&cx, &key, &info, &m1(&[]), 0) else { panic!() };
    out.push(blind(&Ctx::new(&toy(id + 2)), &key, &info, &tw).is_some() as u64);
    let Some((req, d)) = blind(&cx, &key, &info, &tw) else { panic!() };
    let resp = answer(&cx, &d);
    out.extend_from_slice(&[sum(&req), sum(&resp), accepts(&cx, &d, pick(&cx), &resp) as u64, accepts(&cx, &d, pick(&cx), &[]) as u64]);
    out.extend_from_slice(&[verified(&cx, &key, &info, &huge) as u64, verified(&cx, &key, &info, &[]) as u64]);
    out.extend_from_slice(&[again(&cx, &pk, &info, &req) as u64, again(&cx, &[], &info, &req) as u64]);
    out.extend_from_slice(&[permit(&cx, &r, &info, 1) as u64, permit(&cx, &r, &long, 1) as u64, permit(&cx, &r, &info, 65535) as u64]);
    out.extend_from_slice(&[permit(&cx, &[], &info, 1) as u64, permit(&cx, &with(&r, 0, 0), &info, 1) as u64]);
    out
}
