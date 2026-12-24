//! Held keys, statements and the sums over signers.
#![cfg(not(feature = "gf192"))]
include!("kit/name.rs");
mod parts;

use flat_verify::Check;
use flat_verify::Held;
use flat_verify::Messages;
use flat_verify::Refused;
#[cfg(feature = "threads")]
use flat_verify::Runner;
use flat_verify::Serial;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::matrix::Matrix;
use flat_verify::mldsa;
use flat_verify::object::bitmap_bytes;
use flat_verify::pins::PINS;
use flat_verify::pins::Rounding;
use flat_verify::pins::pin;
use flat_verify::primes::Sides;
use flat_verify::statement::formatted;
use flat_verify::statement::signers_for;
use parts::*;
use std::array::from_fn;

#[cfg(feature = "threads")]
struct Stop;
#[cfg(feature = "threads")]
impl Runner for Stop {
    fn map<T: Send>(&self, _: usize, _: impl Fn(usize) -> T + Sync) -> Vec<T> {
        std::panic::resume_unwind(Box::new("the runner was reached"))
    }
}
#[cfg(feature = "threads")]
#[test]
fn hold_takes_1_to_1024_keys() {
    let zeros = vec![[0u8; 1952]; 1025];
    let hold = |n: usize| std::panic::catch_unwind(|| Held::hold(&zeros[..n], &Stop).err()).ok();
    let refused = Some(Some(Refused::Unsupported));
    assert_eq!([hold(0), hold(1), hold(1024), hold(1025)], [refused, None, None, refused]);
    let list = vec![&zeros[0][..]; 1025];
    assert_eq!(Held::hold_bytes(&list, &Serial).err(), Some(Refused::Unsupported))
}
#[test]
fn hold_bytes_reads_every_length() {
    let key = [0u8; 1952];
    for index in 0..3 {
        let mut list = [&key[..]; 3];
        list[index] = &key[1..];
        let refused = Held::hold_bytes(&list, &Serial).err();
        assert_eq!(refused, Some(Refused::KeyLength(index)))
    }
}
#[test]
fn a_shared_address_is_found_at_any_distance() {
    let keys = keys(6);
    for (first, second) in (0..6).flat_map(|a| (a + 1..6).map(move |b| (a, b))) {
        let mut list = keys.clone();
        list[second] = list[first];
        let held = Held::hold(&list, &Serial).unwrap();
        let refused = |indices: &[usize]| signers_for(&PINS[0], &held, indices, Messages::One(b"m")).err();
        assert_eq!(refused(&[0, 1, 2, 3, 4, 5]), Some(Refused::Address));
        let others: Vec<usize> = (0..6).filter(|i| *i != second).collect();
        assert_eq!(refused(&others), None)
    }
}
#[test]
fn packed_keys_give_back_their_values() {
    let list = keys(9);
    let held = Held::hold(&list, &Serial).unwrap();
    for (key, pk) in held.keys().iter().zip(&list) {
        let (a, t) = mldsa::expand_key(pk).unwrap();
        assert!(
            (0..6).all(|k| key.rows()[k][..5] == a[k] && key.row(k, 5) == t[k] && key.row(k, 2) == a[k][2])
        );
        assert_eq!(key.tr[..], shake256(pk, 64));
        let m = Matrix::of(key.address()).unwrap();
        assert!(key.matrix_half(0) == m.a && key.matrix_half(1) == m.b);
        assert!((0..4096).all(|t| [key.matrix_value(0, t), key.matrix_value(1, t)] == [m.a[t], m.b[t]]))
    }
}
#[cfg(feature = "threads")]
#[test]
fn a_runner_out_of_order_changes_nothing() {
    struct Backwards;
    impl Runner for Backwards {
        fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
            (0..jobs).rev().map(f).collect()
        }
    }
    let trs = |held: Held| held.keys().iter().map(|k| k.tr).collect::<Vec<_>>();
    assert_eq!(trs(Held::hold(&keys(20), &Backwards).unwrap()), trs(Held::hold(&keys(20), &Serial).unwrap()))
}
#[test]
fn the_sums_meet_in_every_coordinate() {
    let mut r = Random(6);
    let (ring, digest, matrix) = (r.f(), r.fp(), r.fp());
    let sides = |ring_want: F, digest_claim: Fp| Sides {
        ring_weights: vec![],
        digit_weights: vec![],
        ring_want,
        side: matrix,
        digest_claim,
    };
    let refused = |s: Sides| s.require(ring, digest).err().map(|e| e.0);
    assert_eq!(refused(sides(ring, matrix * digest)), None);
    for t in 0..fq::DEGREE {
        let moved = sides(ring + F::power_of_x(t), matrix * digest);
        assert_eq!(refused(moved), Some(Check::RowsOverF))
    }
    for t in 0..fp::DEGREE {
        let moved = sides(ring, matrix * digest + Fp(from_fn(|i| (i == t).into())));
        assert_eq!(refused(moved), Some(Check::RowsOverFp))
    }
}
#[test]
fn formats_follow_their_lengths() {
    assert_eq!([1, 64, 65, 128, 129].map(bitmap_bytes), [8, 8, 16, 16, 24]);
    assert_eq!(formatted(b"ab", b"c"), Some(b"\0\x02abc".to_vec()));
    assert_eq!(formatted(&[9; 255], b"").map(|m| (m[1], m.len())), Some((255, 257)));
    assert_eq!(formatted(&[9; 256], b""), None);
}
#[test]
fn each_class_has_its_system_byte() {
    let mut bytes: Vec<u8> = PINS.iter().map(|p| p.byte).collect();
    bytes.sort_unstable();
    #[cfg(feature = "gf128")]
    assert_eq!(bytes, [198, 199, 200, 201, 202, 203, 218, 219, 230, 231, 232, 233, 234, 235]);
    #[cfg(not(feature = "gf128"))]
    assert_eq!(bytes, [134, 136, 138, 150, 152, 154, 170, 186]);
    let class = |s| pin(PINS[0].kind(), s).map(|p| (p.n, p.digest == Rounding::Rounded));
    let rounded = [(1, 6), (54, 6), (55, 8), (246, 8), (247, 10), (1014, 10)];
    assert!(rounded.iter().all(|(s, n)| class(*s) == Some((*n, true))));
    assert_eq!([0, 1015, 1024, 1025].map(class), [None, Some((10, false)), Some((10, false)), None])
}
#[cfg(feature = "vector")]
mod on_lanes {
    use super::*;
    use flat_verify::fp::P;
    use flat_verify::fq::Q;
    use flat_verify::keys::Key;
    use flat_verify::primes::ct_bytes;
    use flat_verify::sides;
    use flat_verify::statement::Hashed;
    use flat_verify::statement::Statement;
    use flat_verify::weights;
    use flat_verify::words::Best;
    use flat_verify::words::Plain;
    use flat_verify::words::Words;

    struct Cut(usize);
    impl Runner for Cut {
        fn threads(&self) -> usize {
            self.0
        }
    }
    /// The key side and the matrix side give one value for each form of words, each cut into jobs, and the largest weights.
    #[test]
    fn the_sides_agree_in_every_form_and_cut() {
        fn sums<W: Words>(keys: &[&Key], w: &[F], v: &[Fp], threads: usize) -> (([F; 6], F), Fp) {
            let mut r = Random(7);
            let (rho, xu, y, at) = (from_fn(|_| r.f()), from_fn(|_| r.f()), from_fn(|_| r.fp()), r.fp());
            (
                sides::key_side_on::<W>(keys, w, &rho, &xu, &Cut(threads)),
                sides::matrix_side_on::<W>(keys, v, &y, at, &Cut(threads)),
            )
        }
        let held = Held::hold(&keys(11), &Serial).unwrap();
        let list: Vec<&Key> = held.keys().iter().map(|k| &**k).collect();
        let (w, v) = (Random(1).fs(16), Random(2).fps(16));
        let want = sums::<Plain>(&list, &w, &v, 1);
        assert!([0, 1, 2, 3, 8, 33, usize::MAX].iter().all(|t| sums::<Best>(&list, &w, &v, *t) == want));
        assert!(sums::<Best>(&list[..10], &w, &v, 1) != want);
        let n = sides::MAX_SIGNERS;
        let (most, w, v) =
            (vec![list[0]; n + 1], vec![F([Q - 1; fq::DEGREE]); n + 1], vec![Fp([P - 1; fp::DEGREE]); n + 1]);
        let (one, all) = (sums::<Best>(&most[..1], &w, &v, 1), sums::<Best>(&most[..n], &w, &v, 1));
        assert!(all.0.0 == one.0.0.map(|x| x.scale(n as u32)) && all.1 == one.1.scale(n as u64));
        assert!(all == sums::<Plain>(&most[..n], &w, &v, 1) && panics(|| sums::<Best>(&most, &w, &v, 1)))
    }
    /// The plain sums equal those on lanes, for few signers and for the most, at random and at the largest weights.
    #[test]
    fn the_plain_sides_equal_the_quick_ones() {
        let mut r = Random(9);
        let held = Held::hold(&keys(sides::MAX_SIGNERS), &Threads).unwrap();
        for s in [1, 11, sides::MAX_SIGNERS] {
            let pin = &pin(PINS[0].kind(), s).unwrap();
            let (indices, ct): (Vec<usize>, _) = ((0..s).collect(), vec![0; ct_bytes(pin)]);
            let hashed = Hashed::new(&Serial, pin, &held, &indices, Messages::One(b"m"), &[], &ct).unwrap();
            let st = Statement::new(pin, &held, &[], &indices, &[], &ct, &hashed);
            let (rho, xu, y, at) = (r.fs(8), r.fs(8), r.fps(12), r.fp());
            let largest = (vec![F([Q - 1; fq::DEGREE]); s], vec![Fp([P - 1; fp::DEGREE]); s]);
            for (w, v) in [(r.fs(s), r.fps(s)), largest] {
                let keys = sides::plain::key_side(st, &w, &rho, &xu, &Threads);
                assert_eq!(keys, sides::quick::key_side(st, &w, &rho, &xu, &Serial));
                let matrices = sides::plain::matrix_side(st, &v, &y, at, &Threads);
                assert_eq!(matrices, sides::quick::matrix_side(st, &v, &y, at, &Serial))
            }
            let (xs, ys, slots) = (r.fs(pin.n), r.fps(pin.n), st.slots());
            assert_eq!(
                sides::plain::ring_slots(&xs, slots)[..slots],
                sides::quick::ring_slots(&xs, slots)[..slots]
            );
            assert_eq!(
                sides::plain::digest_slots(&ys, slots)[..slots],
                sides::quick::digest_slots(&ys, slots)[..slots]
            )
        }
    }
    #[test]
    fn the_plain_weights_equal_the_quick_ones() {
        let mut r = Random(10);
        let (rho, xu) = (from_fn(|_| r.f()), from_fn(|_| r.f()));
        let lanes = weights::transform_weights::<Best>(&rho, &xu);
        let lanes: Vec<_> = lanes.iter().map(|x| x.reduced().elements()).collect();
        let table = weights::plain::transform_table(&rho, &xu);
        assert!((0..256).all(|i| table[i] == lanes[i % 32][i / 32]));
        let ct: Vec<u8> = (0..83_968).map(|_| r.word() as u8).collect();
        for (kept, i) in [([22, 8], 0), ([24, 11], 0), ([22, 9], 1), ([41, 41], 0), ([41, 41], 1)] {
            for ct in [&ct[..], &ct[..ct.len() - 3], &vec![255; ct.len()]] {
                let at = r.fp();
                assert_eq!(
                    weights::plain::fields_at(ct, kept, i, at),
                    weights::quick::fields_at(ct, kept, i, at)
                )
            }
        }
    }
}
