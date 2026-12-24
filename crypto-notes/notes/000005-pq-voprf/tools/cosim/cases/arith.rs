//! zq, ntt, ring, rs, ext, pack, fp, slot.
use crate::cosim::util::*;
use crate::ext::*;
use crate::fp::*;
use crate::fp_lanes::pow_all;
use crate::halves::*;
use crate::ntt::*;
use crate::pack::*;
use crate::ring::Ring;
use crate::rs::*;
use crate::slot::*;
use crate::zq::*;
use alloc::vec::Vec;

fn modulus(x: u64) -> u64 {
    if x % 2 == 0 { 1073479681 } else { 35154307317761 }
}

pub fn scalars(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(modulus(x[0]));
    let (a, b) = (z.reduce(x[1]), z.reduce(x[2]));
    [a, b, z.add(a, b), z.sub(a, b), z.neg(a), z.mul(a, b), z.pow(a, x[3] % 1000), z.inv(a), z.centre(a) as u64,
     z.from_i64((x[4] as i64) >> 20), z.mul_tw(z.tw(a), b), decompress(&z, x[5] % 2048, 11)].to_vec()
}

/// runs: 12
pub fn vectors(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(modulus(x[0]));
    let mut a = below(x[1], 9, z.q);
    let b = below(x[2], 9, z.q);
    z.vadd(&mut a, &b);
    z.vscale(&mut a, b[0]);
    z.vsub(&mut a, &b);
    let mut acc = AccVec::new(9);
    acc.axpy(&z, b[1], &a);
    acc.mac(&z, &a, &b);
    let mut r = acc.finish(&z);
    r.extend_from_slice(&z.vfrom_i64(&z.vcentre(&a)));
    r.extend_from_slice(&z.powers(b[2], 5));
    r.extend_from_slice(&decompress_vec(&z, &compress_vec(&z, &a, 15), 15));
    r.push(z.dot(&a, &b));
    if !z.small {
        r.push(dot_halves(&z, &split24(&a, a.len()), 1, &split24(&b, 4), 4));
    }
    r
}

/// runs: 8
pub fn transforms(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(modulus(x[0]));
    let logn = 3 + (x[1] % 4) as usize;
    let psi = z.pow(11, (z.q - 1) >> (logn + 1));
    let t = Ntt::new(&z, logn, psi);
    let mut a = below(x[2], 1 << logn, z.q);
    t.fwd(&z, &mut a);
    let mut r = a.clone();
    t.inv(&z, &mut a);
    r.extend_from_slice(&a);
    let rt = roots(&z, logn, psi);
    r.push(rt[3]);
    r
}

/// runs: 8
pub fn modules(x: &[u64; 16]) -> Vec<u64> {
    let q = modulus(x[0]);
    let z = Zq::new(q);
    let g = Ring::new(q, z.pow(11, (q - 1) >> 4), 3);
    let m = below(x[1], 48, q);
    let mut v = below(x[2], 24, q);
    g.ntt_vec(&mut v);
    let mut r = g.matvec(&m, 2, 3, &v);
    r.extend_from_slice(&g.matvec_t(&m, 3, 2, &v));
    r.extend_from_slice(&g.scale(&m[..8], &v));
    g.intt_vec(&mut v);
    r.extend_from_slice(&v);
    r
}

/// runs: 8
pub fn encoder(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(modulus(x[0]));
    let rt = roots(&z, 8, z.pow(11, (z.q - 1) >> 9));
    let lc = 2 + (x[1] % 4) as usize;
    let row = below(x[2], 1 + (x[3] % (1 << lc)) as usize, z.q);
    let mut out = alloc::vec![[1u64; 4]; 1 << lc];
    rs_encode(&z, &coset_tw::<4>(&z, &rt, lc, 4), &row, &mut out);
    let mut r = out[0].to_vec();
    r.extend_from_slice(&out[3]);
    r.extend_from_slice(&out[(1 << lc) - 1]);
    r
}

/// runs: 4
pub fn extension(x: &[u64; 16]) -> Vec<u64> {
    let z = Zq::new(modulus(x[0]));
    let e = Ext::new(&z, 3, 2);
    let w = below(x[1], 6, z.q);
    let a = [w[0], w[1], w[2], 0, 0, 0, 0, 0];
    let b = [w[3], w[4], w[5], 0, 0, 0, 0, 0];
    let mut r = e.kmul(&z, &a, &b).to_vec();
    r.extend_from_slice(&e.kinv(&z, &a));
    r.extend_from_slice(&e.mulmat(&z, &b)[1]);
    r
}

fn or_empty(o: Option<Vec<u64>>) -> Vec<u64> {
    match o {
        Some(v) => v,
        None => Vec::new(),
    }
}

pub fn packing(x: &[u64; 16]) -> Vec<u64> {
    let bits = 1 + (x[0] % 63) as u32;
    let n = (x[1] % 12) as usize;
    let v = below(x[2], n, 1 << bits);
    let mut w = Vec::new();
    w.push(x[3]);
    pack(bits, &v, &mut w);
    let mut r = or_empty(unpack(bits, n, (1 << bits) - x[4] % 2 * ((1 << bits) / 8), &w, (x[5] % 3) as usize));
    let mut b = Vec::new();
    words_to_bytes(&w, &mut b);
    let k = b.len() - (x[6] % 4 == 0) as usize;
    r.extend_from_slice(&or_empty(bytes_to_words(&b[..k])));
    r
}

/// runs: 6
pub fn prime_field(x: &[u64; 16]) -> Vec<u64> {
    // p = 2^127 - 1.
    let c = FpCtx::<6>::new(&[u64::MAX, (1 << 63) - 1], 16);
    let (a, b) = (c.from_wide(&x[..3]), c.from_wide(&x[3..5]));
    let s = c.select(x[5], &c.add(&a, &b), &c.add(&a, &c.neg(&b)));
    let t = c.mul(&c.sqr(&s), &c.inv(&b));
    let u = c.fold(&[a, c.pow_pub(&b, &[x[7]]), t, c.zero()]);
    let mut r = widen(&c.to_bytes(&u));
    r.push(c.eq(&a, &b));
    r.push(c.is_zero(&a));
    r.push(c.from_bytes(&bytes(x[8], 16)).is_some() as u64);
    r.push(c.from_bytes(&c.to_bytes(&t)).is_some() as u64);
    let sl = Slots::new(&c, &[5, 1, 0, -1], &a, &b);
    let z = [(x[9] as i64) >> 18, 1, -3, (x[10] as i64) >> 18, 7, 0, -1, 2];
    r.extend_from_slice(&widen(&c.to_bytes(&sl.pi(&c, &z, 1, 2))));
    r.extend_from_slice(&unsigned(&sl.round_lift(&c, &t)));
    r
}

/// runs: 3
pub fn prime_field_lanes(x: &[u64; 16]) -> Vec<u64> {
    let c = FpCtx::<9>::new(&[u64::MAX, (1 << 63) - 1], 16);
    let mut v = Vec::new();
    let mut i = 0;
    while i < 9 + 5 * (x[15] % 2) as usize {
        v.push(c.from_wide(&x[i..i + 2]));
        i += 1;
    }
    let w = pow_all(&c, &v, &[x[14] & 0xf0f]);
    let mut r = Vec::new();
    let mut j = 0;
    while j < w.len() {
        r.extend_from_slice(&widen(&c.to_bytes(&w[j])));
        j += 1;
    }
    r
}
