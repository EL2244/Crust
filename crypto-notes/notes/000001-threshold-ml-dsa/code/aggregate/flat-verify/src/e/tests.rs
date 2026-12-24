//! The quick kernels give the values of the plain ones.
use super::*;

fn elements(n: usize) -> Vec<E> {
    let mut x = E(each_word!(|l| CANTOR[7 + 11 * l]));
    let next = |_| {
        x = x.sq() * x + E::times_y(3);
        x
    };
    (0..n).map(next).collect()
}
#[test]
fn twins_agree() {
    let v = elements(300);
    for x in v[..20].iter().chain(&[E::ZERO, E::ONE, E::from_k(2)]) {
        assert_eq!(quick::inv(*x), plain::inv(*x));
        for k in [0, 1, 63, 64, 65, 191, 192, 255, 256, 520] {
            assert_eq!(quick::frob(*x, k), plain::frob(*x, k))
        }
    }
    for n in 0..9 {
        let p = &v[n..2 * n];
        assert_eq!(quick::eq_table_scaled(p, v[40]), plain::eq_table_scaled(p, v[40]));
        for len in [0, 1, (1 << n) / 2 + 1, (1 << n) - 1, 1 << n] {
            assert_eq!(quick::mle(&v[..len], p), plain::mle(&v[..len], p));
            assert_eq!(quick::dot(&v[..len], &v[9..]), plain::dot(&v[..len], &v[9..]))
        }
    }
}
