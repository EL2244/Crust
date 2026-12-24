//! Tests of the native helpers, of link 3 and of the inner keys.
use super::common::*;
use crate::lattice::inner::system::InnerSystem;

#[test]
fn a_path_has_one_sibling_for_each_level() {
    let (salt, class) = ([64; 7], Class { lc: 14, ln: 12 });
    let top = |shard: usize, path: &[[u64; 7]]| climb(&salt, class, [1; 7], shard, path);
    let path = [[2; 7], [3; 7], [4; 7]];
    assert!(top(3, &path[..2]).is_some() && top(3, &path[..2]) != top(2, &path[..2]));
    assert_eq!([top(3, &path[..1]), top(3, &path), top(4, &path[..2])], [None; 3]);
    assert_eq!(climb(&salt, Class { lc: 8, ln: 8 }, [1; 7], 0, &[]), Some([1; 7]))
}
#[test]
fn a_commitment_of_another_length_is_refused_unhashed() {
    let s = InnerSystem::registered(8);
    let check = |len: usize| {
        let inner = InnerWitness { com: vec![0; len], ..Default::default() };
        check_inner(&s, &[0; 7], &[0; LANES], &inner)
    };
    assert_ne!(check(com_words(&s)), Err("statement length"));
    assert_eq!([check(0), check(1 << 24)], [Err("statement length"); 2])
}
/// The first words of the keys in aggregate-inner-proof.md, section 12, and aggregate-pinned-values.md. A key
/// hashes the slot circuit, the openings and the wirings.
#[test]
fn the_inner_keys_are_the_pinned_ones() {
    let key = |s: InnerSystem| s.setup.vk[0];
    let registered = |version: u64, nu: usize| key(InnerSystem::registered(nu).for_version(version));
    if cfg!(feature = "module") {
        let want = [0x17b26cfd5798ae11, 0x1fdd4c8d4c8b5603, 0xe7ee83c3d685b470];
        assert_eq!([8, 10, 12].map(|nu| registered(0x7d, nu)), want)
    } else {
        let want = [0xa8bf7225bf62b14e, 0x6731129ed2ceebc9, 0x16bbb0e1c05cfaf4];
        assert_eq!([0x77, 0x6b, 0x6f].map(|version| registered(version, 8)), want)
    }
    #[cfg(not(feature = "module"))]
    assert_eq!(key(InnerSystem::any(6)), 0x7efdd2aa4c7d2c3b)
}
/// The first bytes of the SHA-256 digests of the three small files in aggregate-inner-proof.md, section 12.
#[test]
#[cfg(feature = "module")]
fn the_constants_are_the_pinned_ones() {
    use sha2::{Digest, Sha256};
    let first = |words: Vec<u64>| {
        let bytes: Vec<u8> = words.into_iter().flat_map(u64::to_le_bytes).collect();
        u64::from_be_bytes(Sha256::digest(bytes)[..8].try_into().unwrap())
    };
    for (nu, want) in [
        (8, [0xd36beb3036a28209, 0xcbf3e9e9af665390, 0xca47803393b11c21]),
        (10, [0xcc390f65e156bb78, 0xa9f69169e84579ba, 0xf3570c26f9f7e03c]),
        (12, [0xe51c31db0bc4fe90, 0xbfc3645480e1681a, 0xe6c3e470e6416081]),
    ] {
        let s = InnerSystem::registered(nu);
        let kw = |h: usize| first(s.konsts[h].iter().flat_map(|x| [x.0 as u64, x.1]).collect());
        assert_eq!([kw(0), kw(1), first(s.clear_at.iter().map(|&x| x as u64).collect())], want)
    }
}
#[cfg(not(feature = "module"))]
mod unregistered {
    use crate::boolean::field::{E, K, eq_table};
    use crate::boolean::wide::*;
    use crate::forms::boolean_half::e;
    use crate::forms::inner::key_links::weight;
    use crate::outer::context::Native;
    use mldsa::Set::MlDsa65;

    /// The record of the known answer in unregistered-keys.md: the key from 32 zero bytes on M' = 0000.
    fn record() -> Row {
        let (mut pk, mut sk) = ([0; 1952], vec![0; MlDsa65.sk_len()]);
        assert!(mldsa::sign::keygen(MlDsa65, &[0; 32], &mut pk, &mut sk));
        row(&pk, &mldsa::hash::mu_internal(&mldsa::hash::tr(&pk), &[0, 0]))
    }
    #[test]
    fn the_record_table_has_its_known_value() {
        let (cs, cw) = point(E([2, 3, 4, 5]), 6);
        assert_eq!(record()[4], 0x363af06772565371);
        assert_eq!(value(&[record()], 16, &cs, &cw).0[0], 0xfe3842ece6c287bc)
    }
    #[test]
    #[should_panic(expected = "more records than slots")]
    fn records_past_the_last_slot_have_no_value() {
        let (cs, cw) = point(E([2, 3, 4, 5]), 6);
        value(&[record(); 48], 16, &cs, &cw);
        value(&[record(); 49], 16, &cs, &cw);
    }
    /// Link 3 weighs each public place, copy and source once, and its closed form is the extension of its table.
    #[test]
    fn link_3_reads_each_place_once() {
        let mut seen = vec![0; 1 << ADDR];
        public().chain(copies().flat_map(|(a, src)| [a, src])).for_each(|a| seen[a] += 1);
        assert!(seen.iter().all(|x| *x <= 1));
        let held: Vec<usize> = public().collect();
        assert!(
            (0..ROW).flat_map(places).chain((0..POLYS).map(|b| (b << BL) + D_AT)).all(|a| held.contains(&a))
        );
        let (cw, (ps, pj)) = (point(E([7, 1, 9, 4]), 0).1, point(E([3, 8, 2, 6]), 6));
        let words: E = word_weights(&cw).into_iter().zip(eq_table(&pj)).map(|(w, x)| w * x).sum();
        let bits: E = eq_table(&ps).into_iter().enumerate().map(|(b, x)| x * K(1 << b)).sum();
        let up = |x: &[E]| x.iter().map(|y| e(*y)).collect::<Vec<_>>();
        assert_eq!(weight(&mut Native::new(), &up(&cw), &up(&ps), &up(&pj)), e(words * bits))
    }
}
#[test]
fn the_two_forms_of_the_field_agree() {
    use super::boolean_half::{b, e};
    use crate::boolean::field::BASES;
    use crate::outer::field::{CheckRng, cantor_basis, gf8_embedding, phi8};
    let mut rng = CheckRng::new(9);
    for _ in 0..8 {
        let (x, y) = (rng.e(), rng.e());
        assert_eq!((e(b(x) * b(y)), e(b(x).inv())), (x * y, x.inv()))
    }
    assert_eq!(BASES.cantor.map(|k| k.0), cantor_basis());
    assert!((0..=255).all(|v| BASES.f8[usize::from(v)].0 == phi8(&gf8_embedding(), v)))
}
#[test]
fn prover_and_verifier_weigh_the_columns_of_o3_alike() {
    use super::boolean_half::{b, e};
    use crate::outer::{context::Native, field::CheckRng};
    let (mut rng, mut c) = (CheckRng::new(10), Native::new());
    let (ours, theirs) =
        (super::inner::arithmetic::Lay::new(5, 3), crate::lattice::inner::arithmetic::TableLayout::new(5, 3));
    let down = |v: &[_]| v.iter().map(|x| b(*x)).collect::<Vec<_>>();
    let up = |(x, y): (Vec<_>, Vec<_>)| (x.into_iter().map(e).collect(), y.into_iter().map(e).collect());
    let (p, ww, pt) = (rng.es(5), rng.es(8), rng.es(10));
    (0..4).for_each(|g| {
        assert_eq!(ours.weights(&mut c, g, &p, &ww), up(theirs.weights(g, &down(&p), &down(&ww))))
    });
    assert_eq!(ours.at_point(&mut c, &pt), up(theirs.at_point(&down(&pt))))
}
