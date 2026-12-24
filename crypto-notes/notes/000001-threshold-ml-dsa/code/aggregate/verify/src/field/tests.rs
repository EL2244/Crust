//! The fields against products done bit by bit.
use super::*;
use crate::subfield::Fe;
use crate::subfield::S2;

pub(crate) struct Draws(pub(crate) u64);
impl Draws {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    pub(crate) fn words<const N: usize>(&mut self) -> [u64; N] {
        core::array::from_fn(|_| self.next())
    }
}
fn in_k(mut a: u64, b: u64) -> u64 {
    let mut r = 0;
    for i in 0..64 {
        r ^= a * (b >> i & 1);
        a = a << 1 ^ (0x1b * (a >> 63))
    }
    r
}
/// The product modulo Y^D + the polynomial with the coefficients low.
fn over_k<const D: usize>(a: [u64; D], b: [u64; D], low: [u64; D]) -> [u64; D] {
    let mut c = [0; 8];
    for i in 0..D * D {
        c[i / D + i % D] ^= in_k(a[i / D], b[i % D])
    }
    for top in (D..2 * D - 1).rev() {
        for i in 0..D {
            c[top - D + i] ^= in_k(c[top], low[i])
        }
    }
    core::array::from_fn(|i| c[i])
}
fn products<const D: usize>(low: [u64; D]) {
    let mut r = Draws(D as u64);
    for round in 0..200 {
        let (a, b, k) = (if round == 0 { [u64::MAX; D] } else { r.words() }, r.words(), r.next());
        assert_eq!((E(a) * E(b)).0, over_k(a, b, low));
        assert_eq!(E(a).sq().0, over_k(a, a, low));
        assert_eq!(E(a).mul_k(k).0, a.map(|x| in_k(x, k)));
        assert_eq!(E::dot(&[E(a), E(b)], &[E(b), E(b)]), E(a) * E(b) + E(b).sq());
        assert_eq!(E::dot_k(&[E(a), E(b)], &[k, 3]), E(a).mul_k(k) + E(b).mul_k(3));
        assert_eq!(mul::<false, D>(E(a), E(b)), E(a) * E(b));
    }
    let a = E::<D>(r.words());
    assert_eq!((a * a.inv(), E::<D>::ZERO.inv()), (E::ONE, E::ZERO));
}

#[test]
fn products_are_those_of_the_definition() {
    products::<4>([1, 3, 0, 1]);
    products::<3>([1, 1, 0]);
    let mut r = Draws(2);
    for _ in 0..200 {
        let (a, b, k) = (r.words(), r.words(), r.next());
        assert_eq!(kmul(k, a[0]), in_k(k, a[0]));
        assert_eq!((kmul_const(k, a[1]), kmul_x(k)), (in_k(k, a[1]), in_k(k, 2)));
        assert_eq!((S2(a) * S2(b)).0, over_k(a, b, [1, 2]));
        assert_eq!((S2(a).sq().0, S2(a).mul_k(k).0), (over_k(a, a, [1, 2]), a.map(|x| in_k(x, k))));
    }
    let whole = (0..64).fold(0u128, |x, i| x ^ u128::from(u64::MAX) << i);
    assert_eq!(soft(u64::MAX, u64::MAX), (whole as u64, (whole >> 64) as u64));
}

#[test]
fn tables_of_eq_agree() {
    let mut r = Draws(7);
    let (p, scale): ([E<4>; 5], _) = (core::array::from_fn(|_| E(r.words())), E(r.words()));
    for (i, x) in eq_table(&p, scale).into_iter().enumerate() {
        let bits: Vec<E<4>> = (0..5).map(|k| E::from_k(i as u64 >> k & 1)).collect();
        assert_eq!((x, eq_at(&p, i)), (scale * eq(&p, &bits), eq(&p, &bits)));
    }
    assert_eq!(pow_point(scale, 3), [scale, scale.sq(), scale.sq_n(2)]);
}
