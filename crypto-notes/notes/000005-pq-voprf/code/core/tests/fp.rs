use sylvanite_core::params::{FP_BYTES, FP_LIMBS};
use sylvanite_core::{fp::*, slot::*};

struct V {
    p: &'static [u64], nb: usize, g: &'static [u64], t: &'static [i64], y0: &'static [u64], tp0: &'static [u64],
    a: &'static [u64], b: &'static [u64], e: u64, z: &'static [i64], k: &'static [i64],
    out: &'static [&'static [u8]], cen: &'static [u128], lift: &'static [i64],
}
const VS: &[V] = include!("fp_vectors.in");

fn check<const L: usize>(v: &V) {
    let c = FpCtx::<L>::new(v.p, v.nb);
    let (a, b) = (c.from_wide(v.a), c.from_wide(v.b));
    let s = Slots::new(&c, v.t, &c.from_wide(v.y0), &c.from_wide(v.tp0));
    let got = [a, c.add(&a, &b), c.add(&a, &c.neg(&b)), c.mul(&a, &b), c.pow_pub(&a, v.g), c.inv(&a), c.pow_pub(&a, &[v.e % (1 << 25)]), c.fold(&[a, b, a]), s.pi(&c, v.z, 1, 2)];
    assert_eq!(got.len(), v.out.len());
    for (x, y) in got.iter().zip(v.out) {
        assert_eq!(&c.to_bytes(x), y);
        assert_eq!(c.eq(&c.from_bytes(y).unwrap(), x), 1);
    }
    assert_eq!(c.to_bytes(&c.sqr(&b)), c.to_bytes(&c.mul(&b, &b)));
    assert_eq!(c.eq(&a, &b), 0);
    assert_eq!(c.is_zero(&a), v.out[0].iter().all(|&x| x == 0) as u64);
    let pb: Vec<u8> = v.p.iter().flat_map(|x| x.to_le_bytes()).take(v.nb).collect();
    assert!(c.from_bytes(&pb).is_none() && c.from_bytes(&pb[1..]).is_none());
    let cen = s.centre(&c, &b);
    assert_eq!(cen, v.cen);
    assert_eq!(s.lift_with(&cen, v.k), v.lift);
    assert_eq!(c.eq(&s.pi(&c, v.lift, 0, 1), &b), 1);
    assert_eq!(c.eq(&s.pi(&c, &s.round_lift(&c, &b), 0, 1), &b), 1);
}

#[test]
fn vectors() {
    for v in VS {
        if v.nb == FP_BYTES { check::<FP_LIMBS>(v) } else { check::<15>(v) }
    }
}
