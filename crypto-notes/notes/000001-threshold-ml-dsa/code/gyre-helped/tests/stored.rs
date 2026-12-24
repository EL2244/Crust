//! The stored form of keys. A string loads whole or not at all, under the role, number and kid that it names, so the
//! overwritten parts that give the key in tests/false_share.rs do not load, and neither do the keys of a build with
//! another image, which give it in tests/other_build.rs and tests/other_helpers.rs.
#[path = "support/builds.rs"]
mod builds;
mod common;

use common::{Dealt, Shape, attempt, deal, hand_off, prepare, request, senders};
use gyre_helped::field::Q;
use gyre_helped::hash::short;
use gyre_helped::image::image;
use gyre_helped::key::{HelperKey, HolderKey, N1, N2, Public, V_LEN};
use gyre_helped::sign::{Signer, formatted};
use gyre_helped::store::{helper_len, holder_len};

const SHAPE: Shape = Shape { t: 2, n: 3, m: 4, h: 1, k: 1, same: false };
const GUARD: [u8; 32] = [77; 32];
/// Bytes of version, role, number, kid, shape, rho and t.
const HEAD: [usize; 7] = [1, 1, 4, 64, 24, 32, 3 * N2];

/// The lengths of all parts of a holder's and of a helper's string.
fn parts() -> [Vec<usize>; 2] {
    let (n, m) = (SHAPE.n, SHAPE.m);
    let holder = [vec![3 * N1], vec![33 * 256; n], vec![33 * V_LEN], vec![32; n + m + 2]].concat();
    let helper = [vec![33 * V_LEN; n], vec![32; n + m + 2]].concat();
    [holder, helper].map(|rest| [HEAD.to_vec(), rest].concat())
}

fn strings(dealt: &Dealt) -> [Vec<u8>; 2] {
    let public = &dealt.public;
    [
        dealt.holder(1).store(public, &GUARD).unwrap().to_vec(),
        dealt.helper(2).store(public, &GUARD).unwrap().to_vec(),
    ]
}

/// Whether the string loads as holder 1 (role 0) or helper 2 (role 1).
fn loads(dealt: &Dealt, role: usize, bytes: &[u8]) -> bool {
    let kid = dealt.public.kid();
    if role == 0 {
        HolderKey::load(&GUARD, &kid, 1, bytes).is_some()
    } else {
        HelperKey::load(&GUARD, &kid, 2, bytes).is_some()
    }
}

/// The string with the hash of an image after its body, and a new MAC.
fn sealed_on(image: &[u8], mut body: Vec<u8>) -> Vec<u8> {
    body.extend(short(b"gyre-helped/image", &[image]));
    let seal = short(b"gyre-helped/stored", &[&GUARD, &body]);
    body.extend(seal);
    body
}

/// The same on the image of the rho and t that the body holds. Values of q or more count modulo q, and a short body
/// is filled with zeros, so that the hash is the one that a load with a test left out would form.
fn sealed(body: Vec<u8>) -> Vec<u8> {
    let mut head = body.clone();
    head.resize(HEAD.iter().sum(), 0);
    let value = |c: &[u8]| u32::from_le_bytes([c[0], c[1], c[2], 0]) % Q;
    let t: Vec<u32> = head[126..].chunks(3).map(value).collect();
    let public = Public::new(head[94..126].try_into().unwrap(), &t, &[0; 64], [3, 2, 4, 1, 1, 1]).unwrap();
    sealed_on(&image(&public), body)
}

#[test]
fn loaded_keys_are_the_stored_ones_and_sign() {
    let dealt = deal(SHAPE, "stored");
    let (public, [holder, helper]) = (&dealt.public, strings(&dealt));
    assert_eq!((holder.len(), helper.len()), (holder_len(public), helper_len(public)));
    assert_eq!(parts().map(|p| p.iter().sum::<usize>()), [holder.len(), helper.len()]);
    let (own, (data, key)) = (dealt.holder(1), HolderKey::load(&GUARD, &public.kid(), 1, &holder).unwrap());
    assert!(data.pk() == public.pk() && data.t() == public.t() && data.shape() == public.shape());
    assert!(key.me() == 1 && key.s1() == own.s1() && key.sigma() == own.sigma() && key.k() == own.k());
    assert!(key.holders() == own.holders() && key.helpers() == own.helpers() && key.serves(public));
    let (own, (data, other)) = (dealt.helper(2), HelperKey::load(&GUARD, &public.kid(), 2, &helper).unwrap());
    assert!(data.kid() == public.kid() && other.me() == 2 && other.k() == own.k() && other.serves(public));
    assert!(other.holders() == own.holders() && other.peers() == own.peers());
    let (mut batch, mut signers) = (prepare(&dealt, "stored", 40), dealt.signers());
    signers[1] = Signer::new(key);
    let groups: Vec<u32> = (0..40).collect();
    let req = request(&dealt, &mut signers, &groups, &[0, 1], &[0, 1, 2, 3], "stored", 0);
    let mut sending = senders(&dealt, &mut batch);
    let handed = hand_off(&dealt, &batch, &mut sending, &mut signers, &req).unwrap().0;
    let m = formatted(b"", b"after a load").unwrap();
    assert!((0..40).any(|g| attempt(&dealt, &handed, &mut signers, g, 0, &m).is_ok()));
}

// Six unlike counts, with a level above the lanes, come back in their places.
#[test]
fn each_count_of_the_shape_keeps_its_place() {
    let (dealt, shape) =
        (deal(Shape { t: 4, n: 5, m: 9, h: 2, k: 1, same: false }, "counts"), [5, 4, 9, 2, 1, 3]);
    let public = Public::new(dealt.public.rho(), dealt.public.t(), &dealt.public.kid(), shape).unwrap();
    let own = dealt.helper(8);
    let (k, holders, peers) = (own.k().to_vec(), own.holders().to_vec(), own.peers().to_vec());
    let string =
        HelperKey::from_parts(&public, 8, k, holders, peers).unwrap().store(&public, &GUARD).unwrap();
    let written: Vec<usize> = string[70..94].chunks(4).map(|c| c[0] as usize).collect();
    let (data, key) = HelperKey::load(&GUARD, &public.kid(), 8, &string).unwrap();
    assert!(written == shape && data.shape() == shape && key.serves(&public) && !key.serves(&dealt.public));
}

#[test]
fn a_part_that_changed_at_rest_does_not_load() {
    let dealt = deal(SHAPE, "at rest");
    for (role, (string, parts)) in strings(&dealt).into_iter().zip(parts()).enumerate() {
        assert!(loads(&dealt, role, &string), "the twin");
        let mut at = 0;
        for len in parts {
            let mut zeros = string.clone();
            zeros[at..at + len].fill(0);
            assert!(!loads(&dealt, role, &zeros), "role {role}, zeros at {at}");
            for place in [at, at + len / 2, at + len - 1] {
                let mut flipped = string.clone();
                flipped[place] ^= 1;
                assert!(!loads(&dealt, role, &flipped), "role {role}, a bit at {place}");
            }
            // A torn write: the string up to this part, then zeros.
            let mut torn = string.clone();
            torn[at..].fill(0);
            assert!(!loads(&dealt, role, &torn), "role {role}, torn at {at}");
            at += len;
        }
        for len in [0, 31, 32, HEAD.iter().sum(), string.len() - 1] {
            assert!(!loads(&dealt, role, &string[..len]), "role {role}, cut to {len}");
        }
    }
}

#[test]
fn a_string_loads_under_its_guard_role_number_and_kid() {
    let (dealt, other) = (deal(SHAPE, "names"), deal(SHAPE, "another key"));
    let (kid, [holder, helper]) = (dealt.public.kid(), strings(&dealt));
    assert!(
        HolderKey::load(&GUARD, &kid, 0, &holder).is_none()
            && HolderKey::load(&GUARD, &kid, 257, &holder).is_none()
    );
    assert!(HelperKey::load(&GUARD, &kid, 1, &helper).is_none());
    assert!(
        HelperKey::load(&GUARD, &kid, 1, &holder).is_none()
            && HolderKey::load(&GUARD, &kid, 2, &helper).is_none()
    );
    for at in [0, 31, 63] {
        let mut near = kid;
        near[at] ^= 1;
        assert!(
            HolderKey::load(&GUARD, &near, 1, &holder).is_none()
                && HelperKey::load(&GUARD, &near, 2, &helper).is_none()
        );
    }
    assert!((0..2).all(|role| !loads(&dealt, role, &strings(&other)[role])));
    for at in [0, 15, 31] {
        let mut near = GUARD;
        near[at] ^= 1;
        assert!(HolderKey::load(&near, &kid, 1, &holder).is_none());
        assert!(HelperKey::load(&near, &kid, 2, &helper).is_none());
    }
}

// Under a true MAC the form is still tested: version, role, length, shape and ranges.
#[test]
fn a_closed_string_of_another_form_does_not_load() {
    let dealt = deal(SHAPE, "form");
    let head: usize = HEAD.iter().sum();
    for (role, string) in strings(&dealt).into_iter().enumerate() {
        let body = string[..string.len() - 64].to_vec();
        let with = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut other = body.clone();
            change(&mut other);
            loads(&dealt, role, &sealed(other))
        };
        assert!(with(&|_| ()), "the twin");
        assert!(!with(&|b| b[0] = 2), "version");
        assert!(!with(&|b| b[1] ^= 3), "role");
        assert!(!with(&|b| b.push(0)) && !with(&|b| b.truncate(b.len() - 1)), "length");
        assert!(!with(&|b| b.truncate(head - 1)) && !with(&|b| b.truncate(head)), "a head alone");
        assert!([0, 1, 50, head - 40].iter().all(|&len| !with(&|b| b.truncate(len))), "a part of a head");
        assert!(!with(&|b| b[70] = 2) && !with(&|b| b[73] = 1), "another count of holders");
        let q = Q.to_le_bytes();
        for at in [head - 3, head, body.len() - 32 * (SHAPE.n + SHAPE.m) - 3] {
            assert!(!with(&|b| b[at..at + 3].copy_from_slice(&q[..3])), "the value q at {at}");
            assert!(
                with(&|b| b[at..at + 3].copy_from_slice(&(Q - 1).to_le_bytes()[..3])),
                "the twin at {at}"
            );
        }
    }
}

// The image is the specification's, and each other build forms another one.
#[test]
fn the_image_reads_the_matrix_and_the_order_of_slots() {
    let dealt = deal(SHAPE, "image");
    assert_eq!(image(&dealt.public), builds::image(&builds::SAME, &dealt.public));
    for build in builds::MATRICES.iter().chain(&builds::ORDERS) {
        assert_ne!(image(&dealt.public), builds::image(build, &dealt.public), "{}", build.name);
    }
}

// A build that expands rho to another matrix stores its keys by the crate's own call, and this build loads neither.
// The twin stores them on the matrix of this build.
#[test]
fn a_key_that_a_build_with_another_matrix_stored_does_not_load() {
    let dealt = deal(SHAPE, "another matrix");
    let p = &dealt.public;
    for (build, same) in [(&builds::SAME, true), (&builds::MATRICES[0], false), (&builds::MATRICES[1], false)]
    {
        let there = Public::new(p.rho(), p.t(), &p.kid(), p.shape()).unwrap().on_matrix(&(build.matrix)(p));
        let holder = dealt.holder(1).store(&there, &GUARD).unwrap();
        let helper = dealt.helper(2).store(&there, &GUARD).unwrap();
        assert_eq!([loads(&dealt, 0, &holder), loads(&dealt, 1, &helper)], [same; 2], "{}", build.name);
    }
}

// The same for a build with another order or form of slots, whose hash and MAC the test forms. The twin forms them for
// this build. A hash that differs in its first or last byte alone is refused under a true MAC.
#[test]
fn a_key_that_a_build_with_another_order_stored_does_not_load() {
    let dealt = deal(SHAPE, "another order");
    for (role, string) in strings(&dealt).into_iter().enumerate() {
        let by =
            |build| sealed_on(&builds::image(build, &dealt.public), string[..string.len() - 64].to_vec());
        assert!(by(&builds::SAME) == string && loads(&dealt, role, &string));
        for build in &builds::ORDERS {
            assert!(!loads(&dealt, role, &by(build)), "role {role}, {}", build.name);
        }
        for at in [64, 33] {
            let mut near = string[..string.len() - 32].to_vec();
            near[string.len() - at] ^= 1;
            let seal = short(b"gyre-helped/stored", &[&GUARD, &near]);
            assert!(!loads(&dealt, role, &[near, seal.to_vec()].concat()), "role {role}, {at} from the end");
        }
    }
}
