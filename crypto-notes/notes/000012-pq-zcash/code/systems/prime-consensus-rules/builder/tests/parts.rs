use prime_builder::gadgets::*;
use prime_builder::mux;
use prime_builder::names::*;
use prime_rows::base::Rng;
use prime_rows::field::kmul;

/// The product in K[z] / (z^4 + z^2 + X z + X^3).
fn product_256(a: &Dg, b: &Dg) -> Dg {
    let mut p = [0; 7];
    for i in 0..4 {
        for j in 0..4 {
            p[i + j] ^= kmul(a[i], b[j]);
        }
    }
    for k in (4..7).rev() {
        let top = p[k];
        p[k - 4] ^= kmul(top, 8);
        p[k - 3] ^= kmul(top, 2);
        p[k - 2] ^= top;
    }
    p[..4].try_into().unwrap()
}

/// The modulus is irreducible: z^(q^4) = z, and z^(q^2) - z is invertible.
#[test]
fn the_route_is_the_low_limb_of_a_product_in_a_field() {
    let square = |x: Dg, n: usize| (0..n).fold(x, |x, _| product_256(&x, &x));
    let z = [0, 1, 0, 0];
    let half = square(z, 128);
    assert_eq!(square(half, 128), z);
    let u: Dg = std::array::from_fn(|i| half[i] ^ z[i]);
    let power = (0..256).fold(([1, 0, 0, 0], u), |(r, s), _| (product_256(&r, &s), product_256(&s, &s))).0;
    assert_eq!(power, [1, 0, 0, 0]);
    let mut g = Rng::new(1);
    for _ in 0..100 {
        let (r, x) = (g.dg(), g.dg());
        assert_eq!(route(&r, &x), product_256(&r, &x)[0]);
    }
}

/// Two lists open to their names exactly when the room holds them.
#[test]
fn lists_open_when_they_fit() {
    let mut g = Rng::new(2);
    for room in
        [Room { group: 0, groups: 9, depth: 3 }, Room { group: 1, groups: 6, depth: 3 }, Room { group: 2, groups: 2, depth: 2 }]
    {
        for (a, b) in [(0, 0), (1, 128), (128, 1), (17, 100), (64, 64), (65, 64), (128, 16), (128, 17), (96, 96), (33, 0)] {
            let lists = [a, b].map(|n| List::new((0..n).map(|_| g.dg()).collect()));
            let mut c = Cx::native();
            mux::run(&mut c, 1, 0, &[], &|m, _| {
                let opened = open_lists(m, room, &m.k(TG), &lists);
                for (name, list) in opened.names.iter().zip(&lists) {
                    m.eq(name, &m.constant(&list.name(TG)));
                }
                Dv::default()
            });
            assert_eq!((c.ok, c.n.hash), (room.fits(a, b), room.calls()), "{room:?} {a} {b}");
        }
    }
}

#[test]
fn powers_stop_at_32() {
    for d in [0, 1, 13, 31, 32, 33, 63, 64, 1 << 40] {
        let mut c = Cx::native();
        mux::run(&mut c, 1, 0, &[], &|m, _| {
            let p = power(m, &m.k(d));
            assert!(d > 32 || (p.v(), below(m, &p).v()) == (1 << d, (1 << d) - 1));
            Dv::default()
        });
        assert_eq!(c.ok, d <= 32);
    }
}

#[test]
fn a_bit_is_a_trace() {
    use prime_builder::trace::*;
    let mut g = Rng::new(3);
    for j in 0..48 {
        let y = g.dg()[0];
        let v = kmul(dual(j), y) ^ (y >> j & 1) * odd();
        assert_eq!(kmul(root(v), root(v)) ^ root(v), v);
        assert_ne!(kmul(root(v ^ odd()), root(v ^ odd())) ^ root(v ^ odd()), v ^ odd());
    }
}
