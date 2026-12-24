//! SHA-256 (FIPS 180-4).
fn root(p: u128, k: u32) -> u32 {
    // the first 32 bits of the fractional part of the k-th root of p
    let n = p << (32 * k);
    (0..40).rev().fold(0u128, |r, b| if (r | 1 << b).pow(k) <= n { r | 1 << b } else { r }) as u32
}

pub fn sha256(m: &[u8]) -> [u8; 32] {
    let primes: Vec<u128> = (2..).filter(|&p| (2..p).all(|q| p % q != 0)).take(64).collect();
    let k: Vec<u32> = primes.iter().map(|&p| root(p, 3)).collect();
    let mut h: [u32; 8] = std::array::from_fn(|i| root(primes[i], 2));
    let mut p = [m, &[0x80]].concat();
    p.resize((p.len() + 8).div_ceil(64) * 64 - 8, 0);
    p.extend((8 * m.len() as u64).to_be_bytes());
    for b in p.chunks(64) {
        let mut w: Vec<u32> = b.chunks(4).map(|x| u32::from_be_bytes(x.try_into().unwrap())).collect();
        for i in 16..64 {
            let (x, y) = (w[i - 15], w[i - 2]);
            let s =
                (x.rotate_right(7) ^ x.rotate_right(18) ^ x >> 3).wrapping_add(y.rotate_right(17) ^ y.rotate_right(19) ^ y >> 10);
            w.push(s.wrapping_add(w[i - 16]).wrapping_add(w[i - 7]));
        }
        let mut v = h;
        for i in 0..64 {
            let [a, b, c, _, e, f, g, last] = v;
            let t = last.wrapping_add(e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)).wrapping_add(e & f ^ !e & g);
            let t = t.wrapping_add(k[i]).wrapping_add(w[i]);
            v.rotate_right(1);
            v[4] = v[4].wrapping_add(t);
            v[0] =
                t.wrapping_add(a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)).wrapping_add(a & b ^ a & c ^ b & c);
        }
        h.iter_mut().zip(v).for_each(|(h, v)| *h = h.wrapping_add(v));
    }
    std::array::from_fn(|i| h[i / 4].to_be_bytes()[i % 4])
}
