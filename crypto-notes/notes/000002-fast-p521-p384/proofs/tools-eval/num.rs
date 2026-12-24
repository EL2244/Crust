//! Integers of any size.  A number is a small integer whenever it fits in 63 bits.  Arguments are borrowed.
use crate::heap::*;
use std::cmp::Ordering::{self, *};
type L<'a> = &'a [u64];
fn limbs<'a>(v: V) -> &'a mut [u64] {
    assert!(h(v).kind == BIG);
    unsafe { std::slice::from_raw_parts_mut((v + 24) as *mut u64, *w(v, 0)) }
}
#[inline]
fn view<'a>(v: V, t: &'a mut [u64; 1]) -> (bool, L<'a>) {
    if is_imm(v) {
        let n = val(v);
        t[0] = n.unsigned_abs();
        (n < 0, &t[..(n != 0) as usize])
    } else {
        (h(v).tag != 0, limbs(v))
    }
}
#[inline]
fn new(n: usize) -> V {
    let v = cell(BIG, 0, 0, 2 + n);
    *w(v, 0) = n;
    *w(v, 1) = n;
    v
}
fn zeroed(n: usize) -> V {
    let v = new(n);
    limbs(v).fill(0);
    v
}
#[inline]
fn norm(v: V, neg: bool) -> V {
    let l = limbs(v);
    let mut n = l.len();
    while n > 0 && l[n - 1] == 0 {
        n -= 1;
    }
    if n == 0 || n == 1 && (l[0] < 1 << 62 || neg && l[0] == 1 << 62) {
        let x = if n == 0 { 0 } else { l[0] as i64 };
        let room = *w(v, 1);
        release(v, 2 + room);
        return imm(if neg { -x } else { x });
    }
    *w(v, 0) = n;
    h(v).tag = neg as u16;
    v
}
pub fn of_limbs(neg: bool, l: L) -> V {
    let v = new(l.len());
    limbs(v).copy_from_slice(l);
    norm(v, neg)
}
#[inline]
pub fn of_u64(x: u64) -> V {
    if x < 1 << 62 {
        imm(x as i64)
    } else {
        let v = new(1);
        limbs(v)[0] = x;
        v
    }
}
#[inline]
pub fn of_i128(x: i128) -> V {
    if x >= -(1 << 62) && x < 1 << 62 {
        return imm(x as i64);
    }
    let m = x.unsigned_abs();
    let n = 1 + (m >> 64 != 0) as usize;
    let v = new(n);
    let l = limbs(v);
    l[0] = m as u64;
    if n == 2 {
        l[1] = (m >> 64) as u64;
    }
    h(v).tag = (x < 0) as u16;
    v
}
#[inline]
fn word(v: V) -> Option<i128> {
    // of at most 64 bits
    if is_imm(v) {
        Some(val(v) as i128)
    } else if *w(v, 0) == 1 {
        let m = limbs(v)[0] as i128;
        Some(if h(v).tag != 0 { -m } else { m })
    } else {
        None
    }
}
#[inline]
pub fn low64(v: V) -> u64 {
    if is_imm(v) {
        val(v).unsigned_abs()
    } else {
        limbs(v)[0]
    }
}
#[inline]
pub fn is_neg(v: V) -> bool {
    if is_imm(v) {
        val(v) < 0
    } else {
        assert!(h(v).kind == BIG);
        h(v).tag != 0
    }
}
fn mcmp(a: L, b: L) -> Ordering { a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())) }
fn madd(a: L, b: L, neg: bool) -> V {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let r = new(a.len() + 1);
    let l = limbs(r);
    let mut c = 0u128;
    for i in 0..a.len() {
        c += a[i] as u128 + if i < b.len() { b[i] as u128 } else { 0 };
        l[i] = c as u64;
        c >>= 64;
    }
    l[a.len()] = c as u64;
    norm(r, neg)
}
fn msub(a: L, b: L, neg: bool) -> V {
    // a >= b
    let r = new(a.len());
    let l = limbs(r);
    let mut c = false;
    for i in 0..a.len() {
        let (x, c1) = a[i].overflowing_sub(if i < b.len() { b[i] } else { 0 });
        let (y, c2) = x.overflowing_sub(c as u64);
        l[i] = y;
        c = c1 | c2;
    }
    norm(r, neg)
}
fn sum(a: V, b: V, flip: bool) -> V {
    let (mut s, mut t) = ([0], [0]);
    let ((an, a), (bn, b)) = (view(a, &mut s), view(b, &mut t));
    let bn = bn != flip;
    if an == bn {
        madd(a, b, an)
    } else if mcmp(a, b) != Less {
        msub(a, b, an)
    } else {
        msub(b, a, bn)
    }
}
pub fn add(a: V, b: V) -> V {
    if let (Some(x), Some(y)) = (word(a), word(b)) {
        of_i128(x + y)
    } else {
        sum(a, b, false)
    }
}
pub fn sub(a: V, b: V) -> V {
    if let (Some(x), Some(y)) = (word(a), word(b)) {
        of_i128(x - y)
    } else {
        sum(a, b, true)
    }
}
pub fn neg(a: V) -> V { sub(imm(0), a) }
pub fn cmp(a: V, b: V) -> Ordering {
    if let (Some(x), Some(y)) = (word(a), word(b)) {
        return x.cmp(&y);
    }
    let (mut s, mut t) = ([0], [0]);
    let ((an, a), (bn, b)) = (view(a, &mut s), view(b, &mut t));
    if an != bn {
        if an {
            Less
        } else {
            Greater
        }
    } else if an {
        mcmp(b, a)
    } else {
        mcmp(a, b)
    }
}
pub fn mul(a: V, b: V) -> V {
    if is_imm(a) && is_imm(b) {
        return of_i128(val(a) as i128 * val(b) as i128);
    }
    let (mut s, mut t) = ([0], [0]);
    let ((an, a), (bn, b)) = (view(a, &mut s), view(b, &mut t));
    let r = zeroed(a.len() + b.len());
    let l = limbs(r);
    for (i, &x) in a.iter().enumerate() {
        let mut c = 0u128;
        for (p, &y) in l[i..].iter_mut().zip(b) {
            c += x as u128 * y as u128 + *p as u128;
            *p = c as u64;
            c >>= 64;
        }
        l[i + b.len()] = c as u64;
    }
    norm(r, an != bn)
}
fn shl_into(l: &mut [u64], a: L, s: u32) {
    // l has a.len() + 1 limbs
    let mut c = 0;
    for i in 0..a.len() {
        l[i] = a[i] << s | c;
        c = if s == 0 { 0 } else { a[i] >> (64 - s) };
    }
    l[a.len()] = c;
}
/// Quotient and remainder of the magnitudes (Knuth's algorithm D); b is not zero.
fn mdiv(a: L, b: L) -> (V, V) {
    if mcmp(a, b) == Less {
        return (imm(0), of_limbs(false, a));
    }
    let (n, m) = (b.len(), a.len() - b.len());
    let q = new(m + 1);
    let ql = limbs(q);
    if n == 1 {
        let mut r = 0u128;
        for i in (0..a.len()).rev() {
            let x = r << 64 | a[i] as u128;
            let d = x / b[0] as u128;
            ql[i] = d as u64;
            r = x - d * b[0] as u128;
        }
        return (norm(q, false), of_u64(r as u64));
    }
    let s = b[n - 1].leading_zeros();
    let (uv, vv) = (new(a.len() + 1), new(n + 1));
    let (u, v) = (limbs(uv), limbs(vv));
    shl_into(u, a, s);
    shl_into(v, b, s);
    for j in (0..=m).rev() {
        let top = (u[j + n] as u128) << 64 | u[j + n - 1] as u128;
        let (mut qh, mut rh) = if u[j + n] >= v[n - 1] {
            (u64::MAX as u128, top - u64::MAX as u128 * v[n - 1] as u128)
        } else {
            let d = top / v[n - 1] as u128;
            (d, top - d * v[n - 1] as u128)
        };
        while rh >> 64 == 0 && qh * v[n - 2] as u128 > (rh << 64 | u[j + n - 2] as u128) {
            qh -= 1;
            rh += v[n - 1] as u128;
        }
        let (mut c, mut bw) = (0u128, false);
        for i in 0..=n {
            c += qh * v[i] as u128;
            let (x, b1) = u[i + j].overflowing_sub(c as u64);
            let (y, b2) = x.overflowing_sub(bw as u64);
            u[i + j] = y;
            bw = b1 | b2;
            c >>= 64;
        }
        if bw {
            qh -= 1;
            let mut c = 0u128;
            for i in 0..=n {
                c += u[i + j] as u128 + v[i] as u128;
                u[i + j] = c as u64;
                c >>= 64;
            }
        }
        ql[j] = qh as u64;
    }
    for i in 0..n {
        u[i] = if s == 0 { u[i] } else { u[i] >> s | u[i + 1] << (64 - s) };
    }
    u[n..].fill(0);
    dec(vv);
    (norm(q, false), norm(uv, false))
}
fn mags(a: V, b: V) -> (V, V) {
    let (mut s, mut t) = ([0], [0]);
    mdiv(view(a, &mut s).1, view(b, &mut t).1)
}
/// Euclidean division, with x / 0 = 0 and x % 0 = x; on naturals these are Nat.div and Nat.mod.
pub fn divmod(a: V, b: V) -> (V, V) {
    if b == imm(0) {
        return (imm(0), inc(a));
    }
    if let (Some(x), Some(y)) = (word(a), word(b)) {
        if x >= 0 && y > 0 {
            return (of_u64(x as u64 / y as u64), of_u64(x as u64 % y as u64));
        }
        return (of_i128(x.div_euclid(y)), of_i128(x.rem_euclid(y)));
    }
    let (mut q, mut r) = mags(a, b);
    let swap = |old: V, new: V| {
        dec(old);
        new
    };
    if is_neg(a) && r != imm(0) {
        q = swap(q, add(q, imm(1)));
        r = if is_neg(b) {
            let t = add(b, r);
            swap(t, swap(r, neg(t)))
        } else {
            swap(r, sub(b, r))
        };
    }
    if is_neg(a) != is_neg(b) {
        q = swap(q, neg(q));
    }
    (q, r)
}
pub fn div(a: V, b: V) -> V {
    let (q, r) = divmod(a, b);
    dec(r);
    q
}
pub fn rem(a: V, b: V) -> V {
    let (q, r) = divmod(a, b);
    dec(q);
    r
}
pub fn natsub(a: V, b: V) -> V {
    if cmp(a, b) == Greater {
        sub(a, b)
    } else {
        imm(0)
    }
}
pub fn gcd(a: V, b: V) -> V {
    let (mut a, mut b) = (inc(a), inc(b));
    while a != imm(0) {
        let r = rem(b, a);
        dec(b);
        b = a;
        a = r;
    }
    b
}
pub fn bits(op: u8, a: V, b: V) -> V {
    // of naturals
    let f = |x: u64, y: u64| match op {
        0 => x & y,
        1 => x | y,
        _ => x ^ y,
    };
    if let (Some(x), Some(y)) = (word(a), word(b)) {
        return of_u64(f(x as u64, y as u64));
    }
    let (mut s, mut t) = ([0], [0]);
    let (a, b) = (view(a, &mut s).1, view(b, &mut t).1);
    let n = if op == 0 { a.len().min(b.len()) } else { a.len().max(b.len()) };
    let r = new(n);
    for (i, p) in limbs(r).iter_mut().enumerate() {
        *p = f(a.get(i).copied().unwrap_or(0), b.get(i).copied().unwrap_or(0));
    }
    norm(r, false)
}
pub fn shl(a: V, k: usize) -> V {
    if a == imm(0) {
        return a;
    }
    if k < 63 {
        if let Some(x) = word(a) {
            return of_i128(x << k);
        }
    }
    let mut t = [0];
    let a = view(a, &mut t).1;
    let r = zeroed(a.len() + k / 64 + 1);
    shl_into(&mut limbs(r)[k / 64..], a, (k % 64) as u32);
    norm(r, false)
}
pub fn shr(a: V, k: usize) -> V {
    if let Some(x) = word(a) {
        return if k < 64 { of_u64(x as u64 >> k) } else { imm(0) };
    }
    let a = limbs(a);
    let (d, s) = (k / 64, k % 64);
    if d >= a.len() {
        return imm(0);
    }
    let r = new(a.len() - d);
    for (i, p) in limbs(r).iter_mut().enumerate() {
        *p = a[i + d] >> s | if s != 0 && i + d + 1 < a.len() { a[i + d + 1] << (64 - s) } else { 0 };
    }
    norm(r, false)
}
/// a mod 2^k, of a natural
pub fn low(a: V, k: usize) -> V {
    if is_imm(a) {
        return if k >= 62 { a } else { imm(val(a) & ((1 << k) - 1)) };
    }
    let l = limbs(a);
    if 64 * l.len() <= k {
        return inc(a);
    }
    if k <= 64 {
        return of_u64(if k == 64 { l[0] } else { l[0] & ((1 << k) - 1) });
    }
    let n = (k + 63) / 64;
    let r = new(n);
    limbs(r).copy_from_slice(&l[..n]);
    if k % 64 != 0 {
        limbs(r)[n - 1] &= (1 << (k % 64)) - 1;
    }
    norm(r, false)
}
pub fn bitlen(a: V) -> usize {
    let mut t = [0];
    let l = view(a, &mut t).1;
    l.last().map_or(0, |x| 64 * l.len() - x.leading_zeros() as usize)
}
pub fn pow(a: V, mut k: usize) -> V {
    if a == imm(2) {
        return shl(imm(1), k);
    }
    let (mut r, mut b) = (imm(1), inc(a));
    while k > 0 {
        if k & 1 == 1 {
            let t = mul(r, b);
            dec(r);
            r = t;
        }
        k >>= 1;
        if k > 0 {
            let t = mul(b, b);
            dec(b);
            b = t;
        }
    }
    dec(b);
    r
}
/// k if a = 2^k
pub fn power_of_two(a: V) -> Option<usize> {
    let mut t = [0];
    let (n, l) = view(a, &mut t);
    if !n && l.iter().map(|x| x.count_ones()).sum::<u32>() == 1 {
        Some(bitlen(a) - 1)
    } else {
        None
    }
}
pub fn show(a: V) -> String {
    if is_imm(a) {
        return val(a).to_string();
    }
    format!("{}0x{}", if is_neg(a) { "-" } else { "" }, limbs(a).iter().rev().map(|x| format!("{:016x}", x)).collect::<String>())
}
