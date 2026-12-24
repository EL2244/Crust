use shifted_keys::{keccak::*, ring::*, words::*};
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
#[test]
fn keccak_vectors() {
    assert_eq!(hex(&shake128(&[]).vec(8)), "7f9c2ba4e88f827d");
    assert_eq!(hex(&shake256(&[]).vec(8)), "46b9dd2b0ba88d13");
    assert_eq!(hex(&cshake256(b"Email Signature", &[&[0, 1, 2, 3]]).vec(8)), "d008828e2b80ac9d");
    let m = shake256(&[b"m"]).vec(500);
    assert_eq!(shake256(&[&m]).vec(300), shake256(&[&m[..3], &m[3..141], &m[141..]]).take::<300>());
}
#[test]
fn products_are_negacyclic() {
    let mut x = shake128(&[b"p"]);
    for _ in 0..20 {
        let mut r = || -> Poly { std::array::from_fn(|_| cen(bits(&x.take::<3>(), 23, 0))) };
        let (a, b) = (r(), r());
        let mut s = [0i128; 256];
        for i in 0..256 {
            for j in 0..256 {
                let p = a[i] as i128 * b[j] as i128;
                if i + j < 256 {
                    s[i + j] += p
                } else {
                    s[i + j - 256] -= p
                }
            }
        }
        assert_eq!(mul(&ntt(&a), &ntt(&b)), s.map(|v| cen((v % Q as i128) as i32)));
        assert_eq!(intt(&ntt(&a)), a);
    }
}
#[test]
fn rounding_is_fips_204() {
    for x in 0..Q {
        let mut r = x % (2 * G2);
        if r > G2 {
            r -= 2 * G2
        }
        assert_eq!(dec(x), if x - r == Q - 1 { (0, r - 1) } else { ((x - r) / (2 * G2), r) });
        let (t, e) = p2r(x);
        assert!(t * 8192 + e == x && e > -4096 && e <= 4096);
    }
}
/// Key generation of an unmodified ML-DSA-87 agrees with ExpandA, ExpandS, the transform and the packing here.
#[test]
fn stock_key() {
    use fips204::traits::*;
    let xi = [7u8; 32];
    let pk = fips204::ml_dsa_87::KG::keygen_from_seed(&xi).0.into_bytes();
    let h = shake256(&[&xi, &[8, 7]]).vec(128);
    let a = expand_a::<8, 7>(&h[..32]);
    let s1: [Poly; 7] = std::array::from_fn(|j| expand_s(&h[32..96], j));
    let s2: [Poly; 8] = std::array::from_fn(|j| expand_s(&h[32..96], 7 + j));
    assert_eq!(pack(&zip(&mv(&a, &nttv(&s1)), &s2, |a, b| p2r(a + b).0), 10, |x| x), pk[32..]);
}
#[test]
fn codes_invert() {
    let b = shake128(&[b"c"]).vec(3072);
    assert_eq!(planes(&unplanes::<8>(&b), 12), b);
    assert_eq!(pack(&unpack::<4>(&b[..4 * 23 * 32], 23, |x| x), 23, |x| x), b[..4 * 23 * 32]);
    let c = Chain { net: 1, id: [2; 32] };
    assert_eq!(c.h(5, &[&b[..64]]), *blake3::hash(&[&c.block(5)[..], &b[..64]].concat()).as_bytes());
}
