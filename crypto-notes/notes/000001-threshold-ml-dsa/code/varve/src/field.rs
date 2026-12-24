//! Arithmetic modulo 3329, the prime of ML-KEM. A value is a u16 below P. No call branches on a value or
//! divides one, but for those marked public.

/// The prime.
pub const P: u32 = 3329;
/// Columns that one pass of a long sum holds in cache.
const BLOCK: usize = 1024;

/// x mod P for any x, by Barrett's method with floor(2^43 / P).
pub fn reduce(x: u32) -> u16 {
    let t = ((x as u64).wrapping_mul(2_642_262_848) >> 43) as u32;
    let r = x.wrapping_sub(t.wrapping_mul(P)).wrapping_sub(P);
    r.wrapping_add(P & 0u32.wrapping_sub(r >> 31)) as u16
}

/// a + b.
pub fn add(a: u16, b: u16) -> u16 {
    reduce(a as u32 + b as u32)
}

/// a - b.
pub fn sub(a: u16, b: u16) -> u16 {
    reduce(a as u32 + P - b as u32)
}

/// a b.
pub fn mul(a: u16, b: u16) -> u16 {
    reduce(a as u32 * b as u32)
}

/// a^(P - 2), the inverse of a nonzero a.
pub fn inverse(a: u16) -> u16 {
    let mut result = 1;
    for bit in 0..12u32 {
        result = mul(result, result);
        if ((P - 2) >> (11 - bit)) & 1 == 1 {
            result = mul(result, a);
        }
    }
    result
}

/// Adds b to a, place by place. b is at least as long as a.
pub fn add_assign(a: &mut [u16], b: &[u16]) {
    let b = &b[..a.len()];
    for i in 0..a.len() {
        a[i] = reduce((a[i] as u32).wrapping_add(b[i] as u32));
    }
}

/// Subtracts b from a, place by place. b is at least as long as a.
pub fn sub_assign(a: &mut [u16], b: &[u16]) {
    let b = &b[..a.len()];
    for i in 0..a.len() {
        a[i] = reduce((a[i] as u32).wrapping_add(P).wrapping_sub(b[i] as u32));
    }
}

/// Adds w times row to the sums. A sum takes 387 products before it can wrap.
fn add_scaled(sums: &mut [u32], w: u16, row: &[u16]) {
    let row = &row[..sums.len()];
    for i in 0..sums.len() {
        sums[i] = sums[i].wrapping_add((w as u32).wrapping_mul(row[i] as u32));
    }
}

/// The sum over k of weights[k] times rows[which[k]], on the places from .. from + len. It takes at most 387 rows.
pub fn combine(weights: &[u16], rows: &[Vec<u16>], which: &[usize], from: usize, len: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(len);
    let mut done = 0;
    while done < len {
        let n = if len - done < BLOCK { len - done } else { BLOCK };
        let mut sums = [0u32; BLOCK];
        for k in 0..which.len() {
            add_scaled(&mut sums[..n], weights[k], &rows[which[k]][from + done..]);
        }
        for i in 0..n {
            out.push(reduce(sums[i]));
        }
        done += n;
    }
    out
}

/// The Hankel matrix of g times x: row i is the sum over j of g[i + j] x[j]. g has R + len(x) - 1 values or more.
pub fn hankel<const R: usize>(g: &[u16], x: &[u16]) -> [u16; R] {
    let mut sums = [0u32; R];
    for j in 0..x.len() {
        add_scaled(&mut sums, x[j], &g[j..j + R]);
        if j % 256 == 255 {
            for i in 0..R {
                sums[i] = reduce(sums[i]) as u32;
            }
        }
    }
    let mut out = [0; R];
    for i in 0..R {
        out[i] = reduce(sums[i]);
    }
    out
}

/// The Lagrange weights that carry values at the distinct public points xs to the point at.
pub fn weights(xs: &[u16], at: u16) -> Vec<u16> {
    let mut out = Vec::with_capacity(xs.len());
    for i in 0..xs.len() {
        let (mut above, mut below) = (1, 1);
        for l in 0..xs.len() {
            if l != i {
                above = mul(above, sub(at, xs[l]));
                below = mul(below, sub(xs[i], xs[l]));
            }
        }
        out.push(mul(above, inverse(below)));
    }
    out
}

/// The values at the point at of the polynomials through the rows, which lie at the points xs.
pub fn through(xs: &[u16], rows: &[Vec<u16>], len: usize, at: u16) -> Vec<u16> {
    combine(&weights(xs, at), rows, &first(xs.len()), 0, len)
}

/// Whether a and b are equal. It reads all places, unless the lengths differ.
pub fn equal(a: &[u16], b: &[u16]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut difference = 0;
    for i in 0..a.len() {
        difference |= a[i] ^ b[i];
    }
    difference == 0
}

/// The list 0, 1, .., n - 1.
pub fn first(n: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(i);
    }
    out
}

/// The bytes of n packed values.
pub fn packed_len(n: usize) -> usize {
    n + n.div_ceil(2)
}

/// Appends values of 12 bits, low bits first. An odd count ends in four zero bits.
pub fn pack(values: &[u16], out: &mut Vec<u8>) {
    for i in 0..values.len() / 2 {
        let (a, b) = (values[2 * i], values[2 * i + 1]);
        out.push(a as u8);
        out.push((a >> 8) as u8 | (b << 4) as u8);
        out.push((b >> 4) as u8);
    }
    if values.len() % 2 == 1 {
        let a = values[values.len() - 1];
        out.push(a as u8);
        out.push((a >> 8) as u8);
    }
}

/// The n values of public bytes, or None for another length, a value from P on or a spare bit that is set.
pub fn unpack(bytes: &[u8], n: usize) -> Option<Vec<u16>> {
    if bytes.len() != packed_len(n) {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    let mut largest = 0;
    for i in 0..n / 2 {
        let (x, y, z) = (bytes[3 * i] as u16, bytes[3 * i + 1] as u16, bytes[3 * i + 2] as u16);
        let (a, b) = (x | (y & 15) << 8, y >> 4 | z << 4);
        largest = largest.max(a).max(b);
        out.push(a);
        out.push(b);
    }
    if n % 2 == 1 {
        let a = bytes[bytes.len() - 2] as u16 | (bytes[bytes.len() - 1] as u16) << 8;
        largest = largest.max(a);
        out.push(a);
    }
    if (largest as u32) < P { Some(out) } else { None }
}
