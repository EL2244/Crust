//! Tests of the key table's parameters, the link's factors and the check of the arithmetic table's wirings.
use super::key_table::*;
use super::link::{Form, factors_of};
use super::ring_check::{Kind, SEG_C, SEG_HC, SEG_HI, SEG_TR, SEG_Y, SEGMENTS};
use super::system::{InnerSystem, clear_shape};
use crate::lattice::fq::{DF, P2, Q};
use crate::lattice::set::Z_TOP;
use crate::outer::exponent::{FW, NONE, TW, XTab};

#[test]
fn points_of_the_key_table() {
    let p = super::pins::registered(10).par();
    let known = [((0, 1), [8_380_416, 8_257_536]), ((1, 0), [10, 5]), ((511, 8191), [3_543_496, 8_070_981])];
    for ((k, y), want) in known {
        assert_eq!([0, 1].map(|half| p.point_in(half, k, y)), want)
    }
    for x in [0, 1, Q as u64, BIG_P - 1] {
        assert_eq!(crt((x % Q as u64) as u32, (x % P2 as u64) as u32), x)
    }
}
#[test]
fn bounds_on_the_key_table() {
    let p = super::pins::registered(10).par();
    let queries = |queries: usize| KeyTableParams { queries, ..p.clone() }.valid();
    let cap = |cap_log: usize| KeyTableParams { cap_log, ..p.clone() }.valid();
    assert!(queries(63) && !queries(64) && !queries(0));
    assert!(cap(7) && !cap(8) && !cap(usize::MAX - 5))
}
/// Each segment of the table in section 5 is the sum of its planes under the weights that the link's factors give.
#[test]
fn factors_give_the_weights_of_planes() {
    use crate::boolean::slot::plane_block::{Z_OFF, block};
    let (q, mut rng) = (i64::from(Q), crate::outer::field::CheckRng::new(5));
    let mut below = |n: i64| (rng.e().0[0] % n as u64) as i64;
    let edge = |n: usize, most: i64, x: i64| {
        [0, most, 1 << most.ilog2(), (1 << most.ilog2()) - 1].get(n).copied().unwrap_or(x)
    };
    let z: [[i64; 256]; 5] =
        core::array::from_fn(|_| core::array::from_fn(|n| edge(n, 2 * Z_OFF, below(2 * Z_OFF + 1)) - Z_OFF));
    let w: [[i64; 256]; 6] = core::array::from_fn(|_| core::array::from_fn(|n| edge(n, q - 1, below(q))));
    let h: [[u8; 256]; 6] = core::array::from_fn(|_| core::array::from_fn(|_| below(2) as u8));
    let (c, tr): ([i32; 256], [u8; 64]) =
        (core::array::from_fn(|_| below(3) as i32 - 1), core::array::from_fn(|_| below(256) as u8));
    let planes = block(&z, &w, &h, &c, &tr);
    for n in 0..256 {
        let bit = |pi: usize| (planes[16 * (pi / 4) + n / 16] >> (4 * (n % 16) + pi % 4) & 1) as i64;
        let sum = |k0, m| -> i64 {
            factors_of(Form::Registered, k0, m).iter().map(|f| bit(f.pi.into()) << f.e).sum()
        };
        let segment = |m: usize| sum(0, m) - sum(1, m);
        for a in 0..5 {
            let (value, top) = (z[a][n] + Z_OFF, i64::from(z[a][n] + Z_OFF >= 1 << 19));
            assert_eq!(segment(a) + 1024 * segment(SEG_HI + a), value);
            assert_eq!(segment(a), ((value - top * i64::from(Z_TOP)) & 1023) + 631 * top)
        }
        let (pos, neg) = (i64::from(c[n] == 1), i64::from(c[n] == -1));
        assert_eq!(segment(SEG_C), pos + (q - 1) * neg);
        let hints: i64 = (0..6).map(|k| i64::from(h[k][n]) << k).sum();
        assert_eq!(segment(SEG_HC), hints + 64 * pos + 128 * neg);
        (0..6).for_each(|k| assert_eq!(segment(SEG_Y + k), (32 * w[k][n] - 1).rem_euclid(q)));
        assert_eq!(segment(SEG_TR), if n < 128 { i64::from(tr[n / 2] >> (4 * (n % 2)) & 15) } else { 0 })
    }
    for v in 0..9 {
        let of = |k0| factors_of(Form::Registered, k0, SEGMENTS + v);
        assert!(of(1).is_empty());
        assert!(of(0).iter().map(|f| (f.side, f.pi as usize, f.e as usize)).eq((0..23).map(|b| (
            1,
            24 * v + b,
            b
        ))))
    }
    assert_eq!((super::ring_check::ZOFF, super::digest::RX), (524_091, 64 * 1_048_183))
}
#[cfg(feature = "module")]
#[test]
fn places_and_entries_of_the_digest_are_one_to_one() {
    use super::module_digest::*;
    let mut seen = vec![0; ELEMENTS];
    (0..GROUPS * TALL).filter_map(|x| element(x / TALL, x % TALL)).for_each(|e| seen[e] += 1);
    assert!(seen.iter().all(|&x| x == 1));
    assert!((0..super::digest::DIGITS).all(|i| digit(place(i).0, place(i).1) == Some(i)));
    assert!((0..=GROUPS).flat_map(step).eq(0..ELEMENTS));
    assert_eq!((GROUPS, ENTRIES, ELEMENTS, SPARE), (6, 36, 107, 64))
}

/// The built wirings pass, and a cell is refused that takes a base or a half-word which no check weighs: a base of the
/// quotients, half-word 9 of an entry, a value or a constant, an entry past the keys, or a word past or between the
/// clear items and the constants.
fn free_words_are_refused(s: &InnerSystem) {
    let t = &s.shape;
    assert_eq!(s.check_wirings(t), Ok(()));
    let slot = t.beta.iter().position(|b| *b != NONE).unwrap();
    let refused = |beta: Option<usize>, alpha: Option<usize>, why: &str| {
        let set = |v: &[u32], x: Option<usize>| {
            let mut v = v.to_vec();
            v[slot] = x.map_or(v[slot], |x| x as u32);
            v
        };
        let changed =
            XTab { beta: set(&t.beta, beta).into(), alpha: set(&t.alpha, alpha).into(), ..t.clone() };
        assert!(s.check_wirings(&changed).is_err_and(|e| e.contains(why)))
    };
    refused(Some(t.rows()), None, "beta into Rk");
    let items = clear_shape(&s.p).items;
    let first = |kind| t.clear + s.clear_at[items.iter().position(|x| x.0 == kind).unwrap()];
    let constants = s.konsts[0].iter().step_by(FW).map(|k| t.clear + k.0);
    for at in [0, t.ehat, first(Kind::Read), first(Kind::Stmt)].into_iter().chain(constants) {
        refused(None, Some(2 * (at + FW - 1) + 1), "alpha into region")
    }
    let row = items.iter().find(|x| x.0 == Kind::Opened).unwrap().1.len();
    for empty in [first(Kind::Chal) + DF, first(Kind::Opened) + row, t.clear + s.konsts[0][0].0 + FW] {
        [0, 1].into_iter().for_each(|upper| refused(None, Some(2 * empty + upper), "alpha into region"))
    }
    refused(None, Some(2 * (t.ehat + TW * t.nkeys)), "alpha into region");
    refused(None, Some(2 * (t.clear + t.nclear)), "alpha into region");
    // A row that reads itself is free, and a check row with no cell checks nothing.
    let reader = t.gamma.iter().position(|c| *c as usize == slot / 16).unwrap() / 32;
    refused(Some(reader), None, "reads itself");
    refused(None, Some(2 * TW * reader), "reads itself");
    for row in t.ck.0..t.ck.0 + 4 {
        let [mut alpha, mut beta, mut gamma] = [&t.alpha, &t.beta, &t.gamma].map(|v| v.to_vec());
        for c in gamma[32 * row..][..32].iter_mut().filter(|c| **c != NONE) {
            let cell = 16 * core::mem::replace(c, NONE) as usize;
            [&mut alpha, &mut beta].into_iter().for_each(|v| v[cell..cell + 16].fill(NONE))
        }
        let emptied = XTab { alpha: alpha.into(), beta: beta.into(), gamma: gamma.into(), ..t.clone() };
        assert!(s.check_wirings(&emptied).is_err_and(|e| e.contains("3 check rows")))
    }
}
/// The line of R0 in aggregate-inner-proof.md, section 11.
#[test]
fn the_error_of_r0() {
    let r0 = |nu: usize| {
        let lines = super::errors::lines(&InnerSystem::registered(nu));
        (100.0 * lines.iter().find(|x| x.0.starts_with("R0")).unwrap().1).floor()
    };
    assert_eq!([8, 12].map(r0), [21_899.0; 2])
}
#[test]
fn wirings_of_registered_keys() {
    [8, 10, 12].iter().for_each(|n| free_words_are_refused(&InnerSystem::registered(*n)))
}
#[cfg(not(feature = "module"))]
#[test]
fn wirings_of_unregistered_keys() {
    [6, 8, 10].iter().for_each(|n| free_words_are_refused(&InnerSystem::any(*n)))
}
