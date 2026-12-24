//! Branches that no suite takes.
use crate::params::HW;
use crate::cosim::util::*;
use crate::fp::FpCtx;
use crate::nizk_decs::{root_ok, Decs};
use crate::nizk_proj::{exceeds, transposed, Proj};
use crate::nizk_stmt::{adjoint, Shape};
use crate::nizk_vec::{concat, cut, kv_fold};
use crate::ntt::{roots, Ntt};
use crate::rs::{coset_tw, rs_encode};
use crate::transcript::{positions, queries, uniform_fill, Transcript};
use crate::xof::{Stream, Xof};
use crate::zq::Zq;
use crate::{merkle, suites};
use alloc::vec::Vec;

/// runs: 4
pub fn exhausted(x: &[u64; 16]) -> Vec<u64> {
    let mut s = Stream::new(x[0], &[x[1]; HW], x[2]);
    let mut o = [0u64; 2];
    let mut r = Vec::new();
    r.push(uniform_fill(&mut s, 1, 63, &mut o) as u64);
    r.push(positions(&mut s, 1, 3).is_some() as u64);
    r.push(queries(x[3], &[x[4]; HW], 1 << 32, 0, 3, 1).is_some() as u64);
    r.push(s.word());
    let mut t = Transcript::new(x[5]);
    t.field(&[1, 2, 3]);
    r.extend_from_slice(&t.block());
    r
}

/// runs: 9, counted
pub fn roots_compared(x: &[u64; 16]) -> Vec<u64> {
    let d = Decs { suite: 1, sys: 0x40, psi: 1, logn: 2, lc: 0, d1: 1, nopen: 1, nr: 1, eta: 1, ell: 1, grind: 0 };
    let mut t = alloc::vec![crate::wire::digest_at(&x[1..16]); 8];
    t[5][0] ^= 1;
    merkle::build(crate::nizk_decs::dtag(&d, crate::tags::N_NODE, 0), &mut t);
    let mut pf = t[1].to_vec();
    let mut sibs = Vec::new();
    merkle::open(&t, 2, &[0], &mut sibs);
    pf.extend_from_slice(&sibs);
    pf.extend_from_slice(&[0; HW]);
    let k = if x[0] < 8 { x[0] as usize } else { 3 * HW };
    pf[k] ^= 1;
    let mut r = Vec::new();
    r.push(root_ok(&d, &[0], &t[4..5], &pf[..3 * HW], HW) as u64);
    r.push(root_ok(&d, &[0], &t[4..5], &pf, HW) as u64);
    r.push(merkle::root(x[7], 0, &[0, 0], &t[4..6], &[]).is_some() as u64);
    r
}

/// runs: 6
pub fn linear(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(1073479681);
    let p = Proj { rows: 8, cols: 8, zb: 20, zsq: 0, segs: Vec::new() };
    let gam = cut(&below(x[0], 64, z.q), 0, 8, 8);
    let mut r = concat(&transposed(&z, &p, &x[1..3], &gam, 0));
    r.extend_from_slice(&concat(&kv_fold(&z, &gam, &gam[..3], &[], 8)));
    r.push(exceeds(x[3] as u128, (x[4] as u128) << 64));
    r.push(exceeds((x[3] as u128) << 56, u128::MAX));
    let psi = z.pow(11, (z.q - 1) >> 3);
    let s = Shape { deg: 4, copies: 1, n: 1, m: 1, nb: 2, nx: 0 };
    let m = [gam[..3].to_vec(), gam[3..6].to_vec()];
    let t = Ntt::new(&z, 2, psi);
    r.extend_from_slice(&adjoint(&z, &t, &s, &narrow(&m), &[], &[], &gam[7]));
    r.push(roots(&z, 2, psi)[(x[5] % 4) as usize]);
    r
}

fn narrow(m: &[Vec<Vec<u64>>; 2]) -> Vec<Vec<Vec<u64>>> {
    let mut out = Vec::new();
    out.push(crate::nizk_vec::window(&m[0], 0, 4));
    out.push(crate::nizk_vec::window(&m[1], 0, 4));
    out
}

/// The encoder for a 31-bit modulus.
/// runs: 4
pub fn encoder31(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(2013265921);
    let rt = roots(&z, 6, z.pow(31, (z.q - 1) >> 7));
    let row = below(x[0], 5, z.q);
    let mut out = alloc::vec![[1u64; 4]; 8];
    rs_encode(&z, &coset_tw::<4>(&z, &rt, 3, 4), &row, &mut out);
    let mut r = out[0].to_vec();
    r.extend_from_slice(&out[7]);
    let c = FpCtx::<6>::new(&[u64::MAX, (1 << 63) - 1], 16);
    r.push(c.from_bytes(&bytes(x[1], 15)).is_some() as u64);
    r
}

/// runs: 7, counted
pub fn suite_ids(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    match suites::suite(x[0] as u8) {
        Some(s) => crate::cosim::consts::put_suite(&s, &mut r),
        None => r.push(0),
    }
    r
}

/// Shows that both sides have the intended width of usize.
/// runs: 12
pub fn width(x: &[u64; 16]) -> Vec<u64> {
    [usize::MAX as u64, x[0] as usize as u64, (x[1] as usize).wrapping_add(x[2] as usize) as u64, (x[3] as usize + x[4] as usize) as u64].to_vec()
}

/// runs: 2
pub fn long_grind(x: &[u64; 16]) -> Vec<u64> {
    let mut r = Vec::new();
    opt(crate::transcript::grind(x[0], &[x[1]; HW], 11), &mut r);
    r
}
