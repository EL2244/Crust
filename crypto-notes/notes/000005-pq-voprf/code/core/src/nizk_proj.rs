//! Masked projections z = R s + y mod q, their norm test, and the transposed product gamma^T R.
//! Byte g * cols + j of R holds rows 4g..4g+3 of column j; entry t is bit 2t minus bit 2t+1.
use crate::nizk_vec::{vadd, vscale};
use crate::zq::Zq;
use alloc::vec;
use alloc::vec::Vec;
use sylvanite_ct::{barrier64, public_bool};

/// weight * s[off..off + len].
#[derive(Clone, Copy)]
pub struct Seg {
    pub off: usize,
    pub len: usize,
    pub weight: u64,
}

/// One projection: rows (a multiple of 8), cols (a multiple of 8, the total length of segs if there are any),
/// zb bits per entry of z, and the bound zsq on the squared norm of z.
pub struct Proj {
    pub rows: usize,
    pub cols: usize,
    pub zb: u32,
    pub zsq: u128,
    pub segs: Vec<Seg>,
}

/// The projected vector: the weighted segments of s one after another.
pub fn gather(z: &Zq, segs: &[Seg], s: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < segs.len() {
        let g = segs[i];
        out.extend_from_slice(&vscale(z, &s[g.off..g.off + g.len], g.weight));
        i += 1;
    }
    out
}

/// Adds x[8j + t] to the bucket named by byte t of word j, in a for even t and in b for odd t. The bucket index is public.
fn fill_buckets(r: &[u64], x: &[u64]) -> ([u64; 256], [u64; 256]) {
    let mut a = [0u64; 256];
    let mut b = [0u64; 256];
    let mut j = 0;
    while j < r.len() {
        let w = r[j];
        let v = &x[8 * j..8 * j + 8];
        a[(w & 255) as usize] += v[0];
        b[((w >> 8) & 255) as usize] += v[1];
        a[((w >> 16) & 255) as usize] += v[2];
        b[((w >> 24) & 255) as usize] += v[3];
        a[((w >> 32) & 255) as usize] += v[4];
        b[((w >> 40) & 255) as usize] += v[5];
        a[((w >> 48) & 255) as usize] += v[6];
        b[(w >> 56) as usize] += v[7];
        j += 1;
    }
    (a, b)
}

/// Adds buckets h..2h onto buckets 0..h and returns the sum of buckets h..2h.
fn halve(bk: &mut [u64; 256], h: usize) -> u64 {
    let mut s = 0;
    let mut i = 0;
    while i < h {
        let v = bk[h + i];
        s += v;
        bk[i] += v;
        i += 1;
    }
    s
}

/// The four row sums of buckets whose total is below 2^64.
fn rows4(z: &Zq, bk: &mut [u64; 256]) -> (u64, u64, u64, u64) {
    let s7 = halve(bk, 128);
    let s6 = halve(bk, 64);
    let s5 = halve(bk, 32);
    let s4 = halve(bk, 16);
    let s3 = halve(bk, 8);
    let s2 = halve(bk, 4);
    let s1 = halve(bk, 2);
    let s0 = halve(bk, 1);
    let r0 = z.sub(z.reduce(s0), z.reduce(s1));
    let r1 = z.sub(z.reduce(s2), z.reduce(s3));
    let r2 = z.sub(z.reduce(s4), z.reduce(s5));
    let r3 = z.sub(z.reduce(s6), z.reduce(s7));
    (r0, r1, r2, r3)
}

/// Four rows of R x, appended to out. Even and odd columns are summed apart: x.len() * q < 2^65.
fn project4(z: &Zq, r: &[u64], x: &[u64], out: &mut Vec<u64>) {
    let (mut a, mut b) = fill_buckets(r, x);
    let (a0, a1, a2, a3) = rows4(z, &mut a);
    let (b0, b1, b2, b3) = rows4(z, &mut b);
    out.push(z.add(a0, b0));
    out.push(z.add(a1, b1));
    out.push(z.add(a2, b2));
    out.push(z.add(a3, b3));
}

/// R x mod q.
pub fn project(z: &Zq, p: &Proj, r: &[u64], x: &[u64]) -> Vec<u64> {
    let nw = p.cols / 8;
    let mut out = Vec::with_capacity(p.rows);
    let mut o = 0;
    let mut g = 0;
    while g < p.rows / 4 {
        project4(z, &r[o..o + nw], x, &mut out);
        o += nw;
        g += 1;
    }
    out
}

/// v + 2^(zb-1) mod q for each entry: the value sent for z.
pub fn z_shift(z: &Zq, zb: u32, v: &[u64]) -> Vec<u64> {
    let h = 1u64 << (zb - 1);
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(z.add(v[i], h));
        i += 1;
    }
    out
}

/// u - 2^(zb-1) mod q for each entry.
pub fn z_unshift(z: &Zq, zb: u32, u: &[u64]) -> Vec<u64> {
    let h = 1u64 << (zb - 1);
    let mut out = Vec::with_capacity(u.len());
    let mut i = 0;
    while i < u.len() {
        out.push(z.sub(u[i], h));
        i += 1;
    }
    out
}

/// 1 if s > bound, else 0, for secret s < 2^120 and public bound.
pub fn exceeds(s: u128, bound: u128) -> u64 {
    let top = 1u128 << 120;
    let b = if bound > top { top } else { bound };
    barrier64(((s + (2 * top - 1 - b)) >> 121) as u64)
}

/// Whether every u[i] < 2^zb and sum_i (u[i] - 2^(zb-1))^2 <= zsq. Only the result is branched on.
pub fn z_ok(zb: u32, zsq: u128, u: &[u64]) -> bool {
    let h = 1u64 << (zb - 1);
    let mut high = 0u64;
    let mut s = 0u128;
    let mut i = 0;
    while i < u.len() {
        let v = u[i];
        high |= v >> zb;
        // (v - h)^2 = v^2 + h^2 - 2vh, with no sign to select.
        s += (v as u128) * (v as u128) + (h as u128) * (h as u128) - 2 * (v as u128) * (h as u128);
        i += 1;
    }
    // A rejection decision.
    public_bool(high | exceeds(s, zsq) == 0)
}

#[inline(always)]
fn lanes_add<const W: usize>(a: &[u64; W], b: &[u64; W]) -> [u64; W] {
    let mut o = [0u64; W];
    let mut i = 0;
    while i < W {
        o[i] = a[i] + b[i];
        i += 1;
    }
    o
}

#[inline(always)]
fn lanes_neg<const W: usize>(q: u64, a: &[u64; W]) -> [u64; W] {
    let mut o = [0u64; W];
    let mut i = 0;
    while i < W {
        o[i] = q - a[i];
        i += 1;
    }
    o
}

/// Entry i of every plane of gam, zero in the lanes beyond the planes.
#[inline(always)]
fn lanes_at<const W: usize>(gam: &[Vec<u64>], i: usize) -> [u64; W] {
    let mut o = [0u64; W];
    let mut c = 0;
    while c < gam.len() {
        o[c] = gam[c][i];
        c += 1;
    }
    o
}

/// tb[h + v] = tb[v] + c for v < h.
#[inline(always)]
fn double<const W: usize>(tb: &mut [[u64; W]; 256], h: usize, c: &[u64; W]) {
    let mut v = 0;
    while v < h {
        tb[h + v] = lanes_add(&tb[v], c);
        v += 1;
    }
}

/// tb[v] = sum_t (bit 2t of v - bit 2t+1 of v) gam[i + t] mod q, each lane at most 8q.
fn table<const W: usize>(q: u64, gam: &[Vec<u64>], i: usize) -> [[u64; W]; 256] {
    sylvanite_ct::avx2! { _ =>
        let mut tb = [[0u64; W]; 256];
        let mut h = 1;
        let mut t = 0;
        while t < 4 {
            let c = lanes_at::<W>(gam, i + t);
            double(&mut tb, h, &c);
            double(&mut tb, 2 * h, &lanes_neg(q, &c));
            h *= 4;
            t += 1;
        }
        tb
    }
}

#[inline(always)]
fn add_word<const W: usize>(a: &mut [[u64; W]; 8], t0: &[[u64; W]; 256], t1: &[[u64; W]; 256], w0: u64, w1: u64) {
    let mut x0 = w0;
    let mut x1 = w1;
    let mut t = 0;
    while t < 8 {
        let u = lanes_add(&t0[(x0 & 255) as usize], &t1[(x1 & 255) as usize]);
        a[t] = lanes_add(&a[t], &u);
        // The barriers stop the compiler from turning the loop into slow gathers.
        x0 = barrier64(x0 >> 8);
        x1 = barrier64(x1 >> 8);
        t += 1;
    }
}

/// Adds eight rows of gamma^T R, given as two tables and two byte rows.
#[inline(always)]
fn add_rows<const W: usize>(acc: &mut [[[u64; W]; 8]], t0: &[[u64; W]; 256], t1: &[[u64; W]; 256], r0: &[u64], r1: &[u64]) {
    let mut j = 0;
    while j < acc.len() {
        add_word(&mut acc[j], t0, t1, r0[j], r1[j]);
        j += 1;
    }
}

/// Lane c of the accumulators, reduced.
#[inline(always)]
fn plane<const W: usize>(z: &Zq, acc: &[[[u64; W]; 8]], c: usize) -> Vec<u64> {
    let n = 8 * acc.len();
    let mut out = Vec::with_capacity(n);
    let mut j = 0;
    while j < n {
        out.push(z.reduce(acc[j / 8][j % 8][c]));
        j += 1;
    }
    out
}

fn transposed_w<const W: usize>(z: &Zq, p: &Proj, r: &[u64], gam: &[Vec<u64>], first: usize) -> Vec<Vec<u64>> {
    sylvanite_ct::avx2! { _ =>
        let nw = p.cols / 8;
        let mut acc = vec![[[0u64; W]; 8]; nw];
        let mut o = 0;
        let mut i = 0;
        while i < p.rows {
            let t0 = table::<W>(z.q, gam, first + i);
            let t1 = table::<W>(z.q, gam, first + i + 4);
            add_rows(&mut acc, &t0, &t1, &r[o..o + nw], &r[o + nw..o + 2 * nw]);
            o += 2 * nw;
            i += 8;
        }
        planes(z, &acc, gam.len())
    }
}

#[inline(always)]
fn planes<const W: usize>(z: &Zq, acc: &[[[u64; W]; 8]], e: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(e);
    let mut c = 0;
    while c < e {
        out.push(plane(z, acc, c));
        c += 1;
    }
    out
}

/// gam[first..first + rows]^T R for each of the at most 8 planes of gam.
pub fn transposed(z: &Zq, p: &Proj, r: &[u64], gam: &[Vec<u64>], first: usize) -> Vec<Vec<u64>> {
    if gam.len() <= 5 {
        transposed_w::<5>(z, p, r, gam, first)
    } else if gam.len() <= 7 {
        transposed_w::<7>(z, p, r, gam, first)
    } else {
        transposed_w::<8>(z, p, r, gam, first)
    }
}

/// g[off + i] += v[i].
fn add_at(z: &Zq, g: &mut [u64], off: usize, v: &[u64]) {
    let mut i = 0;
    while i < v.len() {
        g[off + i] = z.add(g[off + i], v[i]);
        i += 1;
    }
}

/// The transpose of gather, added to g.
pub fn scatter(z: &Zq, segs: &[Seg], x: &[u64], g: &mut [u64]) {
    let mut o = 0;
    let mut i = 0;
    while i < segs.len() {
        let s = segs[i];
        add_at(z, g, s.off, &vscale(z, &x[o..o + s.len], s.weight));
        o += s.len;
        i += 1;
    }
}

/// The shifted z = R x + y, if it passes the norm test.
pub fn masked(z: &Zq, p: &Proj, r: &[u64], x: &[u64], y: &[u64]) -> Option<Vec<u64>> {
    let u = z_shift(z, p.zb, &vadd(z, &project(z, p, r, x), y));
    if z_ok(p.zb, p.zsq, &u) {
        Some(u)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_at_the_limit() {
        let z = Zq::new(65535 << 32 | 1);
        let p = Proj { rows: 8, cols: 1 << 17, zb: 1, zsq: 0, segs: Vec::new() };
        for w in [0x5555_5555_5555_5555u64, !0, 0xaaaa_aaaa_aaaa_aaaa] {
            let got = project(&z, &p, &vec![w; 2 << 14], &vec![z.q - 1; 1 << 17]);
            let one = (w & 1) as i64 - (w >> 1 & 1) as i64;
            assert_eq!(got, [z.from_i64(-one << 17); 8]);
        }
    }

    #[test]
    fn buckets_and_lanes_start_from_zero() {
        let (mut a, b) = fill_buckets(&[0x0303_0202_0101_0000], &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!((&a[..5], &b[..5]), (&[1, 3, 5, 7, 0][..], &[2, 4, 6, 8, 0][..]));
        assert_eq!((halve(&mut a, 2), &a[..2]), (12, &[6, 10][..]));
        assert_eq!(lanes_at::<3>(&[vec![4, 5], vec![6, 7]], 1), [5, 7, 0]);
    }
}
