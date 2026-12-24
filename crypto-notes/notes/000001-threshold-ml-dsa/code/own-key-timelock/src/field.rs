//! Arithmetic in F = Z_3329, and in V = F^21, whose elements carry 245.7 bits.

/// The prime, as in ML-KEM.
pub const P: u32 = 3329;
/// The number of coordinates of a value.
pub const W: usize = 21;
/// An element of V, each coordinate below P.
pub type Value = [u16; W];
/// The bytes of an encoded value: 12 bits a coordinate, and four zero bits.
pub const VALUE_BYTES: usize = 32;

/// x mod P for x < 2P, with no branch.
fn fold(x: u32) -> u16 {
    let y = x.wrapping_sub(P);
    y.wrapping_add(P & 0u32.wrapping_sub(y >> 31)) as u16
}

/// a + b mod P.
pub fn add(a: u16, b: u16) -> u16 {
    fold(a as u32 + b as u32)
}

/// a - b mod P.
pub fn sub(a: u16, b: u16) -> u16 {
    fold(a as u32 + P - b as u32)
}

/// a b mod P by Barrett reduction: 5039 is floor(2^24 / P), so the quotient is short by at most one.
pub fn mul(a: u16, b: u16) -> u16 {
    let x = a as u64 * b as u64;
    fold((x - ((x * 5039) >> 24) * P as u64) as u32)
}

/// a^(P - 2), the inverse of a nonzero a.
pub fn inv(a: u16) -> u16 {
    let mut result = 1;
    for i in 0..12u32 {
        result = mul(result, result);
        if ((P - 2) >> (11 - i)) & 1 == 1 {
            result = mul(result, a);
        }
    }
    result
}

/// a + c b.
pub fn add_scaled(a: &Value, c: u16, b: &Value) -> Value {
    let mut out = [0; W];
    for i in 0..W {
        out[i] = add(a[i], mul(c, b[i]));
    }
    out
}

/// Packs a value, 12 bits a coordinate, lowest bits first.
pub fn encode(v: &Value) -> [u8; VALUE_BYTES] {
    let mut out = [0; VALUE_BYTES];
    for i in 0..10 {
        let (a, b) = (v[2 * i], v[2 * i + 1]);
        out[3 * i] = a as u8;
        out[3 * i + 1] = ((a >> 8) | (b << 4)) as u8;
        out[3 * i + 2] = (b >> 4) as u8;
    }
    out[30] = v[20] as u8;
    out[31] = (v[20] >> 8) as u8;
    out
}

fn reduced(v: &Value) -> bool {
    let mut fits = true;
    for i in 0..W {
        if v[i] as u32 >= P {
            fits = false;
        }
    }
    fits
}

/// The value whose encoding these bytes are, if any.
pub fn decode(bytes: &[u8; VALUE_BYTES]) -> Option<Value> {
    let mut v = [0; W];
    for i in 0..10 {
        let (a, b, c) = (bytes[3 * i] as u16, bytes[3 * i + 1] as u16, bytes[3 * i + 2] as u16);
        v[2 * i] = a | ((b & 15) << 8);
        v[2 * i + 1] = (b >> 4) | (c << 4);
    }
    v[20] = bytes[30] as u16 | ((bytes[31] as u16) << 8);
    if reduced(&v) { Some(v) } else { None }
}

/// sigma + a[0] z + ... + a[t - 2] z^(t - 1): the polynomial of degree below t, for 1 <= t <= a.len() + 1.
pub fn poly(t: usize, sigma: &Value, a: &[Value], z: u16) -> Value {
    let mut sum = *sigma;
    let mut power = 1;
    for i in 0..t - 1 {
        power = mul(power, z);
        sum = add_scaled(&sum, power, &a[i]);
    }
    sum
}

/// The Lagrange weight at 0 of the j-th of the first t points, which are public, distinct and nonzero.
fn weight(t: usize, x: &[u16], j: usize) -> u16 {
    let (mut above, mut below) = (1, 1);
    for i in 0..t {
        if i != j {
            above = mul(above, x[i]);
            below = mul(below, sub(x[i], x[j]));
        }
    }
    mul(above, inv(below))
}

/// The value at 0 of the polynomial through the first t points (x[j], y[j]).
pub fn at_zero(t: usize, x: &[u16], y: &[Value]) -> Value {
    let mut sum = [0; W];
    for j in 0..t {
        sum = add_scaled(&sum, weight(t, x, j), &y[j]);
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_matches_integers_on_all_pairs() {
        for a in 0..P {
            for b in 0..P {
                let (x, y) = (a as u16, b as u16);
                assert_eq!((add(x, y), sub(x, y)), (((a + b) % P) as u16, ((a + P - b) % P) as u16));
                assert_eq!(mul(x, y) as u32, a * b % P);
            }
            assert!(a == 0 || mul(a as u16, inv(a as u16)) == 1);
        }
    }

    #[test]
    fn only_canonical_bytes_decode() {
        let v: Value = core::array::from_fn(|i| if i % 5 == 0 { 3328 } else { 517 * i as u16 % 3329 });
        assert_eq!(decode(&encode(&v)), Some(v));
        for i in 0..W {
            let mut over = v;
            over[i] = 3329;
            assert_eq!(decode(&encode(&over)), None);
        }
        let mut high = encode(&[0; W]);
        high[31] = 0x10;
        assert_eq!(decode(&high), None);
    }

    #[test]
    fn t_points_give_the_constant_and_fewer_do_not() {
        let a: Vec<Value> =
            (1..5).map(|k| core::array::from_fn(|i| ((k * 977 + i * 31) % 3329) as u16)).collect();
        let (sigma, x) = ([7; W], [2, 5, 9, 11]);
        let y: Vec<Value> = x.iter().map(|&z| poly(4, &sigma, &a, z)).collect();
        assert_eq!(at_zero(4, &x, &y), sigma);
        assert_ne!(at_zero(3, &x, &y), sigma);
    }
}
