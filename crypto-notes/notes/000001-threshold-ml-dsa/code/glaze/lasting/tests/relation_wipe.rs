//! No block up to 1 MB that the calls on a merged block free holds kappa, its bits, a mask, a share, or a part of a
//! dropped trial or of a first part that never opens. Calls that open nothing free the same words on other secrets.
#[path = "cases/alike.rs"]
mod alike;
#[allow(dead_code)]
#[path = "common/keep.rs"]
mod keep;
#[allow(dead_code)]
#[path = "cases/world.rs"]
mod world;

use alike::alike;
use glaze::draw::Draw;
use glaze_joined::form::{NARROW, Params};
use glaze_lasting::argument::{Sum, Writer};
use glaze_lasting::relation::{self, Block, PLAIN, Pre, TOSSED, at, tossed};
use glaze_lasting::{argument, short};
use glaze_proof::hash::{Transcript, sample_fps};
use glaze_proof::pack::Reader;
use keep::{freed, left, raw, watched};
use std::mem::offset_of;
use zeroize::Zeroizing;

#[test]
fn the_watch_finds_a_secret_at_each_place_of_a_freed_block() {
    let blocks: [&[u8]; 5] = [&[1, 2, 3, 9], &[9, 1, 2, 3, 9], &[9, 1, 2, 3], &[9, 1, 2], &[1, 2, 4, 2, 3]];
    blocks.iter().for_each(|x| watched(|| drop(std::hint::black_box(x.to_vec()))));
    assert_eq!(left(&[vec![1, 2, 5], vec![1, 2, 3]]), 3);
}

/// What leaves, digests, roots and refused calls free does not depend on seed, kappa or the values of a leaf.
#[test]
fn calls_with_no_open_value_free_public_values_alone() {
    let w = world::world(5);
    let (st, gamma, caps) =
        (w.statement(), w.gamma(0), [relation::commit(&w.block()).1, tossed::root(&w.block()).1]);
    let run = |n| {
        let x = world::world(n);
        let (block, pre) = (Block { context: w.context, seed: x.seed, kappa: x.kappa }, [x.pre]);
        let leaves = |p| freed(|| Zeroizing::new(relation::leaves(&p, &block, 0, &pre)));
        let root = freed(|| Zeroizing::new(tossed::root(&block).1));
        let plain =
            freed(|| relation::prove(&st, &block, &caps[0], &pre[0], -1, &[7; 32]).expect_err("a refusal"));
        let fixed = freed(|| tossed::fix(&st, &block, &caps[1], &gamma, &pre[0], -1, &[7; 32]).is_err());
        let digest = freed(|| tossed::digest(&block, &[3; 64], &gamma));
        [leaves(PLAIN), leaves(TOSSED), root, plain, fixed, digest]
    };
    let both = [run(5), run(9)];
    assert!(both[0].iter().zip(&both[1]).all(|(a, b)| alike(a, b)));
}

/// The same for the argument up to its points, on work that runs out, and for a combination.
#[test]
fn the_argument_frees_public_values_alone() {
    let (w, su) = (world::world(5), relation::setup(&Params { work: [31; 2], ..TOSSED }));
    let (n, gamma, cap) = (TOSSED.rows * TOSSED.width, w.gamma(0), vec![1; TOSSED.cap_bytes()]);
    let sum = |k| Sum { lin: vec![k; n], quad: vec![k; su.pairs.len() * TOSSED.width], target: k };
    let sums = Vec::from_iter(gamma[0][..TOSSED.combinations].iter().map(|&k| sum(k)));
    let run = |seed| {
        let (mut coins, mut t) =
            (argument::coins(&w.context, &[seed; 32]), Transcript::new(b"glaze-lasting/test"));
        let (values, offsets) = (sample_fps(&mut coins, n), sample_fps(&mut coins, n));
        freed(|| {
            let c =
                argument::reopen_under(&su, &w.context, &values, &mut coins, &cap, &gamma).expect("a block");
            assert!(!argument::front(&su, &c, &offsets, &sums, &mut t, &mut Writer::new(tossed::FIRST)));
            std::hint::black_box(Box::new(Sum { lin: values.clone(), quad: Vec::new(), target: values[0] }))
        })
    };
    let both = [run(1), run(2)];
    assert!(alike(&both[0], &both[1]));
}

#[test]
fn calls_on_a_block_leave_no_secret() {
    let w = world::world(5);
    let (truth, st, gamma) = (w.witness(), w.statement(), w.gamma(0));
    let mut coins = argument::coins(&w.context, &w.seed);
    coins.squeeze(&mut [0; 27]);
    let masks = sample_fps(&mut coins, at::BITS - at::PAD);
    let mut secrets = vec![raw(&w.seed, 32), raw(&w.kappa, 32), raw(&w.pre.a, 32), raw(&w.pre.mu, 32)];
    for entry in [at::KAPPA, at::PAD, at::PHI, at::LAST, at::E, at::A] {
        secrets.extend([raw(&truth[entry..], 24), raw(&masks[entry.max(at::PAD) - at::PAD..], 24)]);
    }
    secrets.extend([
        raw(&truth[at::HELD..], 256),
        raw(&truth[at::HELD + 600..], 256),
        raw(&truth[at::BITS + 80..], 256),
    ]);
    let mut d = Draw::new("glaze-lasting/trials", &[&w.context, &w.attempt.to_le_bytes(), &w.seed, &[7; 32]]);
    let mut y = vec![0; NARROW.test.rows];
    short::mask(&NARROW.test, &mut d, &glaze::normal::Rounder::new(), &mut y);
    secrets.push(raw(&y, 32));
    // Control: the watch finds a copy.
    watched(|| drop(std::hint::black_box(truth[at::HELD..].to_vec())));
    assert_eq!(left(&secrets), 1);
    watched(|| relation::in_range(&w.kappa));
    watched(|| drop(std::hint::black_box(Box::new(w.block()))));
    let (digest, cap) = watched(|| relation::commit(&w.block()));
    // The first trial, which is dropped: y less its masks, the matrix and z.
    let proof = relation::prove(&st, &w.block(), &cap, &w.pre, w.radius, &[7; 32]).expect("a proof");
    let (mut r, mut z) = (Reader::new(&proof[48..]), vec![0; y.len()]);
    let (_, leaf, salt, sent) = (r.fps(952), r.fps(264), r.bytes(32), r.fps(y.len()));
    let masked = Vec::from_iter((0..y.len()).map(|j| world::f(y[j]) - masks[at::Y - at::PAD + j]));
    let mut t = w.opening(&digest, &leaf, &salt);
    t.absorb_fps(b"masked y", &masked);
    let g = short::matrix(&NARROW.test, &mut t.stream(b"matrix"));
    short::respond(&g, &w.pre.a, &y, &mut z);
    assert!(masked != sent);
    secrets.extend([raw(&masked, 32), raw(&g, 64), raw(&z, 32)]);
    watched(|| [PLAIN, TOSSED].map(|p| relation::leaves(&p, &w.block(), 0, std::slice::from_ref(&w.pre))));
    assert_eq!(left(&secrets), 0);
    for radius in [w.radius, -1] {
        let made = watched(|| relation::prove(&st, &w.block(), &cap, &w.pre, radius, &[7; 32]));
        assert_eq!((made.is_ok(), left(&secrets)), (radius > 0, 0));
    }
    let (root, cap) = watched(|| tossed::root(&w.block()));
    watched(|| tossed::digest(&w.block(), &root, &gamma));
    assert_eq!(left(&secrets), 0);
    // A first part that never opens leaves no copy of itself.
    let fix =
        || tossed::fix(&st, &w.block(), &cap, &gamma, &w.pre, w.radius, &[7; 32]).expect("a first part");
    let parts = watched(|| fix().open(&world::places(0)));
    assert_eq!(left(&secrets), 0);
    let mut r = Reader::new(&parts);
    let (leaf, _, masked) = (r.fps(264), r.bytes(32), r.fps(y.len()));
    let z = Vec::from_iter(y.iter().map(|_| r.bits(26) as i64 - (1 << 25)));
    let (later, flips) = (r.fps(133), Vec::from_iter((0..215).map(|_| r.bits(1) as u8)));
    let (p, _, _) = (TOSSED, r.fps(TOSSED.combinations * TOSSED.degree()), r.bits(32));
    let (values, moved) = (r.fps(p.points * (p.columns() - p.combinations)), r.fps(3));
    secrets.extend([raw(&values, 16), raw(&moved, 24)]);
    secrets.extend([
        parts[100..132].to_vec(),
        raw(&leaf, 24),
        raw(&masked, 24),
        raw(&z, 24),
        raw(&later, 24),
        raw(&flips, 64),
    ]);
    secrets.push(raw(&Vec::from_iter(z.into_iter().map(world::f)), 24));
    watched(|| drop(fix()));
    assert_eq!(left(&secrets), 0);
}

#[test]
fn the_values_of_a_leaf_are_zero_when_they_are_dropped() {
    let pre = Box::new(world::world(5).pre);
    // Padding between the fields may hold other bytes.
    let at = [offset_of!(Pre, a), offset_of!(Pre, j), offset_of!(Pre, e), offset_of!(Pre, mu)];
    let sizes = [size_of_val(&pre.a), size_of_val(&pre.j), size_of_val(&pre.e), size_of_val(&pre.mu)];
    assert!(pre.j != [0; 2]);
    let freed = freed(|| std::hint::black_box(pre));
    assert!(freed.iter().all(|x| (0..4).all(|k| x[at[k]..at[k] + sizes[k]].iter().all(|&b| b == 0))));
}
