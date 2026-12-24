//! Making an identity or the keys of a session leaves no part of a signing key on the stack, and the check of a field
//! leaves nothing that its keys give. The wipes are sized for optimized builds and for builds with debug assertions,
//! where the copies lie deepest with no optimization: cargo test --config profile.dev.opt-level=0 -p varve --test stack
#![cfg(target_os = "linux")]
mod common;
#[path = "../../common/ct/tests/support/left.rs"]
mod left;
use mldsa::{Set, encode::sk_decode, ring::vector_ntt};
use std::{collections::HashSet, fs::File, hint::black_box, os::unix::fs::FileExt};
use varve::session::{phase_seed, process_seed};
use varve::setup::set_of;
use varve::table::{KEY, pair};
use varve::{HashedHead, Identity, Member, hash};

static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";
static SECRET: [u8; 64] = *b"and these 64 bytes stand for the secret of a party's own values.";

/// Calls f below some room, so that its first frames are read and the read does not overwrite them.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// The number of these secrets whose first 16 bytes stay below the caller of f.
fn stay(secrets: &[Vec<u8>], mut f: impl FnMut() + Send) -> usize {
    let mut found = 0;
    left::left(|| {
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 2 << 20]);
        below(&mut f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (2 << 20)).unwrap();
        let seen: HashSet<_> = stack.windows(16).collect();
        found = secrets.iter().filter(|secret| seen.contains(&secret[..16])).count();
    });
    found
}

/// The public key, and the seed, K and the polynomials of s1, s2 and t0, as an expanded key holds them.
fn key(set: Set, seed: &[u8; 32]) -> (Vec<u8>, Vec<Vec<u8>>) {
    let (mut pk, mut sk, p) = (vec![0; set.pk_len()], vec![0; set.sk_len()], set.params());
    assert!(mldsa::keygen(set, seed, &mut pk, &mut sk));
    let mut parts = sk_decode(set, &sk);
    vector_ntt(&mut parts.s1, p.l);
    vector_ntt(&mut parts.s2, p.k);
    vector_ntt(&mut parts.t0, p.k);
    let polys = parts.s1[..p.l].iter().chain(&parts.s2[..p.k]).chain(&parts.t0[..p.k]);
    let polys = polys.map(|poly| poly.iter().flat_map(|v| v.to_le_bytes()).collect());
    (pk, polys.chain([seed.to_vec(), parts.key.to_vec()]).collect())
}

#[test]
fn making_an_identity_wipes_its_frames() {
    let mut secrets = key(Set::MlDsa65, &SEED).1;
    secrets.extend([&SECRET[..], &hash::own(&SECRET), &hash::kem_seed(&SECRET)].map(<[u8]>::to_vec));
    let mut kept = Vec::with_capacity(2);
    assert_eq!(stay(&secrets, || kept.push(Identity::new(&SEED, &SECRET))), 0);
    let left = left::left(|| kept.push(Identity::new(&SEED, &SECRET)));
    // An optimized build leaves no copy so deep, so a release build tests the depth of the wipe.
    assert!(left.wiped() && left.bytes < 1024 && left.depth > 512 << 10, "{left:?}");
    // The control: a copy in a dead frame is seen.
    assert_eq!(stay(&secrets, || _ = black_box(&{ SECRET })), 1);
}

#[test]
fn joining_wipes_its_frames() {
    let world = common::small(4);
    let (setup, me) = (&world.setup, world.of(1));
    let seed = process_seed(me, 1, &world.fresh[0], &setup.sid);
    let keys =
        [seed.key(6, 0), phase_seed(&seed, 1, &setup.sid).key(6, 0)].map(|seed| key(Set::MlDsa87, &seed));
    let (mut member, mut join) = (Member::at(setup, me, 1, &world.fresh[0]).unwrap(), Vec::new());
    let secrets = [&keys[0].1[..], &keys[1].1].concat();
    assert_eq!(stay(&secrets, || join = member.round(setup, me, &[]).unwrap()), 0);
    // The control: these are the keys that the member posts.
    assert!(keys.iter().all(|(pk, _)| join.windows(pk.len()).any(|bytes| bytes == pk)));
    let mut member = Member::at(setup, me, 1, &world.fresh[0]).unwrap();
    let left = left::left(|| join = member.round(setup, me, &[]).unwrap());
    assert!(left.depth > 512 << 10, "{left:?}");
}

#[test]
fn checking_a_field_wipes_its_frames() {
    // Party 4 is late, so that its field holds the keys of two helpers. Row 2 is keyed.
    let world = common::small(4);
    let table = common::run(&world, &[4], &mut common::Calm).swap_remove(0).unwrap().table;
    let (setup, head, hashed) = (&world.setup, &table.head, HashedHead::new(table.head.clone()));
    let bytes = |values: &[u16], width: usize| -> Vec<u8> {
        values.iter().flat_map(|&v| (v as u32).to_le_bytes()[..width].to_vec()).collect()
    };
    for (u, j) in [(1, 1), (1, 4), (2, 1), (2, 4)] {
        let (row, view, m) = (&table.rows[u - 1], u as u64, setup.plan.pad_len(u));
        let field = common::field_of(&world, &table, j, u).unwrap();
        let places = if j == 4 { set_of(&field, 0, setup.n).unwrap() } else { vec![0] };
        let point = row.check(setup, head, view, j, &field).unwrap();
        let mut secrets = vec![bytes(&point, 2), bytes(&point, 4)];
        for (h, key) in places.into_iter().zip(field.rchunks(KEY).rev().skip(usize::from(j == 4))) {
            let both = pair(&head.run, u, j, h, m, key.try_into().unwrap());
            secrets.extend([key.to_vec(), key[16..].to_vec(), bytes(&both, 2), bytes(&both[m..], 2)]);
        }
        let mut spoiled = field.clone();
        spoiled[field.len() - KEY] ^= 1;
        for field in [&field, &spoiled] {
            let mut points = [None, None];
            assert_eq!(stay(&secrets, || points[0] = row.check(setup, head, view, j, field)), 0, "{u} {j}");
            assert_eq!(stay(&secrets, || points[1] = row.check_hashed(setup, &hashed, view, j, field)), 0);
            for left in [
                left::left(|| points[0] = row.check(setup, head, view, j, field)),
                left::left(|| points[1] = row.check_hashed(setup, &hashed, view, j, field)),
            ] {
                assert!(left.bytes < 64 && left.depth < 24 << 10, "{u} {j} {left:?}");
            }
        }
        // The control: a copy of a key in a dead frame is seen.
        let key: [u8; KEY] = field[field.len() - KEY..].try_into().unwrap();
        assert!(stay(&secrets, || _ = black_box(&{ key })) > 0);
    }
}
