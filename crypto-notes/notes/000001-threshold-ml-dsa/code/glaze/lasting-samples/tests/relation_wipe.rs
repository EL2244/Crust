//! No block up to 1 MB that the calls on a proof free holds a listed secret. The list has the first values of seeds,
//! witness, digits, tags, keys, draws, rests and dithered numbers, of the own secret and of a dropped trial.
#[path = "../../lasting/tests/cases/alike.rs"]
mod alike;
#[allow(dead_code)]
#[path = "../../lasting/tests/common/keep.rs"]
mod keep;
#[allow(dead_code)]
#[path = "cases/world.rs"]
mod world;

use alike::alike;
use glaze::draw::Draw;
use glaze_joined::wire::digest;
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::field::K;
use glaze_lasting_samples::inner::{Label, Part, Use, Vectors, inner};
use glaze_lasting_samples::params::{DITHER, ERROR};
use glaze_lasting_samples::relation::values::{ROWS, TESTED, at, residue};
use glaze_lasting_samples::relation::weigh::{Maps, Weights, rule};
use glaze_lasting_samples::relation::{self, Block, Places, Pre, lab, signed};
use glaze_lasting_samples::samples::{self, On, Toward};
use glaze_lasting_samples::short;
use glaze_lasting_samples::wide::{Modulus, reduce};
use keep::{freed, frees, left, raw, watched};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use std::mem::offset_of;
use zeroize::Zeroizing;

/// What the check and the hidden matrix free does not depend on values, tags, keys or the stream.
#[test]
fn the_check_frees_public_values_alone() {
    let w = world::world(5);
    let (st, n) = (w.statement(), w.witness().0.values.len());
    let values = |seed: u64, n| {
        let value = |x: u64| K(core::array::from_fn(|c| Fp::reduce(x * x * (c as u64 + 3))));
        Vec::from_iter((1..=n as u64).map(|i| value(seed * 977 + i)))
    };
    let (split, chi) = (lab::parts(&st), values(9, n - at::LIMBS + rule::END));
    let weights = Weights::new(&st, chi, &vec![3; ROWS * TESTED], &[5; ROWS]);
    let run = |seed| {
        let (x, tags, m, mut g) =
            (values(seed, n), values(seed + 5, n), values(seed, 3), vec![0; ROWS * TESTED]);
        let (images, m) = (Maps::new(&st, &split, &x, 1), [m[0], m[1], m[2]]);
        let mut s = Xof::labelled(b"glaze-samples/test").with(&[seed as u8]).finish();
        [
            freed(|| Maps::new(&st, &split, &x, 5)),
            freed(|| weights.prove(&st, &split, &x, &images, &tags, &[m, m])),
            freed(|| weights.solve(&st, &split, &tags, x[0], &m, &m)),
            freed(|| signed::hidden_matrix(&mut s, &mut g)),
        ]
    };
    assert!(run(1) == run(2));
}

/// The same for inner products, rounding, leaves and a refused call.
#[test]
fn calls_with_no_open_value_free_public_values_alone() {
    let (w, places) =
        (world::world(5), Places { setup: [1; 64], run: [2; 64], prover: 0, block: 0, rank: 1 });
    let label = Label { setup: places.setup, prover: 0, run: places.run, using: Use::Block(0) };
    let (st, vectors) = (w.statement(), Vectors::new(&label, 1, 0, 40));
    let run = |n| {
        let (x, own) = (world::world(n), Vec::from_iter((0..256).map(|i| i * i * n as i32 % 41 - 20)));
        let (block, draws) = (
            Block { context: w.context, seed: x.seed, kappa: x.kappa },
            Draws::new(&[n as u8; 64], &places.run),
        );
        let long = Vec::from_iter((0..20 * 256).map(|i| i * n as i32 % 4099));
        let (mut numbers, mut counted) = (inner(&vectors, &[vectors.all()], &long), None);
        let (rests, pre) = (draws.chain("leaf", 0, ERROR, 40), [x.pre]);
        [
            freed(|| inner(&vectors, &[vectors.all()], &long)),
            freed(|| samples::dithered(&long, &vectors, &[vectors.all()], &draws, "dither", 1)),
            // The counters are sent.
            freed(|| counted = Some(samples::rounded::<Fp>(&mut numbers, &rests))),
            freed(|| Zeroizing::new(relation::leaves(&places, &own, &block, 0, &pre))),
            freed(|| {
                relation::prove(&st, &places, &own, &block, &pre[0], -1, &[], &[7; 32], &[], &[]).is_err()
            }),
        ]
    };
    let both = [run(5), run(9)];
    assert!(both[0].iter().zip(&both[1]).all(|(a, b)| alike(a, b)));
}

#[test]
fn calls_on_a_proof_leave_no_secret() {
    let w = world::world(5);
    let (truth, places) =
        (w.witness().0, Places { setup: [1; 64], run: [2; 64], prover: 0, block: 0, rank: 1 });
    let own = Vec::from_iter((0..256).map(|x| x * x % 41 - 20));
    let long = Vec::from_iter((0..20 * 256).map(|x: i64| (x * x % 4_000_037 - 2_000_000) as i32));
    let digits = Vec::from_iter((0..20).map(|c| 107 * c - 1024));
    let keys = Vec::from_iter(long.iter().enumerate().map(|(x, t)| digits[x / 256] * own[x % 256] - t));
    let mut secrets = vec![raw(&w.seed, 32), raw(&w.kappa, 32), raw(&w.pre.a, 32), raw(&w.pre.mu, 32)];
    secrets.extend([raw(&own, 32), raw(&long, 32), raw(&digits, 32), raw(&keys, 32), raw(&w.k, 32)]);
    let wide = Vec::from_iter(truth.values.iter().map(|&x| K::of(x)));
    for place in [at::A, at::KAPPA, at::E, at::ROOTS] {
        secrets.extend([raw(&truth.values[place..], 24), raw(&wide[place..], 48)]);
    }
    secrets.extend([raw(&truth.values[at::LIMBS..], 256), raw(&w.kappa.map(|x| x as i64), 32)]);
    let toward = [Toward { long: Secret::new(long), joined: Secret::new(Vec::new()) }];
    let on = On { digits: Secret::new(digits), long: Secret::new(keys), joined: Secret::new(Vec::new()) };
    // Control: the watch finds a copy.
    watched(|| drop(std::hint::black_box(wide.to_vec())));
    assert_eq!(left(&secrets), 1);
    watched(|| drop(std::hint::black_box(Box::new(w.block()))));
    watched(|| relation::leaves(&places, &own, &w.block(), w.attempt, std::slice::from_ref(&w.pre)));
    assert_eq!(left(&secrets), 0);
    let (st, to) = (w.statement(), [[1, 0]; 6]);
    let bare =
        |r, seed: &[u8]| relation::prove(&st, &places, &own, &w.block(), &w.pre, r, &[], seed, &to, &toward);
    assert!(watched(|| bare(-1, &[7; 32])).is_err() && left(&secrets) == 0);
    let label = Label { setup: places.setup, prover: 0, run: places.run, using: Use::Block(0) };
    let key = |label, seed: &[u8]| {
        let (secret, mut key) = (digest(label, &[&w.context, seed]), vec![0; 64]);
        Draw::new("glaze-lasting/draw-key", &[&secret, &places.run]).fill(&mut key);
        (Draws::new(&secret, &places.run), key)
    };
    let (block, n) = (key("glaze-samples/block-draws", &w.seed), truth.values.len());
    let vectors = Vectors::new(&label, 1, 0, 557 + 20 * 6);
    let parts = [Part { first: 0, count: n }, Part { first: 557 + 20 * 5, count: 20 }];
    let held = inner(&vectors, &parts, &own);
    secrets.extend([raw(&block.0.chain("leaf", w.attempt as usize, ERROR, 2), 48), block.1]);
    secrets.extend([raw(&held, 48), raw(&held[at::Y..], 48), raw(&held[n..], 48)]);
    let (noise, mut leaf) = (block.0.chain("leaf", w.attempt as usize, ERROR, at::Y), Vec::new());
    samples::pack::<Fp>(&samples::commit(&held[..at::Y], &truth.values[..at::Y], &noise).samples, &mut leaf);
    // Lists of sums of the column test, with U_0 and packed.
    let sums = |x: &[u8]| [800, 840, 630].contains(&x.len()) && x.iter().filter(|&&b| b != 0).count() > 500;
    // One call keeps its first trial, and one drops it.
    for dropped in [false, true] {
        let calls = (1..).map(|x: u8| core::array::from_fn::<u8, 32, _>(|i| x ^ (37 * i) as u8));
        let mut calls = calls.map(|seed| (seed, bare(w.radius, &seed).expect("a proof")));
        let (seed, proof) = calls.find(|x| (x.1.seen.0 > 0) == dropped).expect("a call");
        let ((call, bytes), seen) = (key("glaze-samples/call-draws", &seed), &proof.seen.1);
        let (mut d, mut y) = (Draw::new("glaze-samples/trial", &[&w.context, &seed]), [0; ROWS]);
        short::mask(&signed::TEST, &mut d, &glaze::normal::Rounder::new(), &mut y);
        // The first trial: its values, samples and matrix, G x and z.
        let (sign, mut values) = (1 - 2 * (d.u64() & 1) as i64, truth.values[at::Y..at::TOP].to_vec());
        values[..ROWS].copy_from_slice(&y.map(residue));
        values[at::SIGN - at::Y] = residue(sign);
        let er = call.chain("first", 0, ERROR, values.len());
        let (first, mut packed) = (samples::commit(&held[at::Y..at::TOP], &values, &er), Vec::new());
        samples::pack::<Fp>(&first.samples, &mut packed);
        let (mut x, mut g, mut v) =
            (Xof::labelled(b"glaze-samples/matrix"), vec![0; ROWS * TESTED], [0; ROWS]);
        [&w.binding[..], &leaf, &packed].iter().for_each(|part| x.absorb_string(part));
        signed::hidden_matrix(&mut x.finish(), &mut g);
        signed::times(&g, &truth.x, &mut v);
        let z = Vec::from_iter((0..ROWS).map(|j| y[j] + sign * v[j]));
        let mut own = vec![seed.to_vec(), bytes, raw(&y, 24), raw(&values, 24), raw(&er, 48), raw(&v, 24)];
        own.extend([raw(&y.map(residue).map(K::of), 48), raw(&first.rests, 48)]);
        own.extend([raw(&seen[0][0], 48), raw(&seen[5][1], 48)]);
        if dropped {
            own.extend([raw(&first.samples, 48), packed[..32].to_vec(), raw(&g, 64), raw(&z, 24)]);
        }
        let noises = [call.chain("second", 0, ERROR, 2), call.chain("masks", 5, ERROR, 2)];
        own.extend(noises.map(|x| raw(&x, 48)).into_iter().chain([raw(&call.uniform_p("mask", 5, 3), 24)]));
        // Rounding writes the rest of each number in its place, so the numbers are formed again.
        let (plain, dithers) =
            (inner(&vectors, &parts, &toward[0].long), call.chain("dither", 20, DITHER, 2));
        let numbers = [0, 1].map(|v| plain[v].add(dithers[v]));
        assert!((0..2).all(|v| Fp::split(reduce(numbers[v])).1 == seen[5][1][v]));
        let mut all = samples::dithered(&toward[0].long, &vectors, &parts, &call, "dither", 1);
        let tags = samples::rounded::<Fp>(&mut all, &seen[5][0]).1;
        let keyed = [0, 1, 2].map(|v| tags.data[v] + Fp::small(on.digits[0] as i64) * truth.values[v]);
        own.extend([raw(&numbers, 48), raw(&plain, 48), raw(&dithers, 48), raw(&tags.data, 24)]);
        own.extend([raw(&samples::join_k(&tags), 40), raw(&keyed, 24)]);
        own.push(raw(&inner(&vectors, &parts, &on.long), 48));
        own.push(raw(&[samples::join_k(&tags)[0] + samples::digit_k(&on.digits) * wide[0]], 40));
        let all = [&secrets[..], &own].concat();
        assert!(!frees(|| drop(bare(w.radius, &seed).expect("a proof").seen), sums) && left(&all) == 0);
        let read = relation::read(w.statement(), places.clone(), 0, &proof.listed, &proof.handed[5]);
        let read = read.expect("a proof");
        assert!(!frees(|| assert_eq!(relation::test(&read, 1, 5, &on), 0), sums) && left(&all) == 0);
    }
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

/// On a vector that is too long all trials are dropped, and the last matrix is wiped too.
#[test]
fn a_call_that_drops_all_trials_leaves_no_matrix() {
    let mut w = world::world(5).witness().0;
    w.x.iter_mut().for_each(|x| *x *= 30);
    let call = || assert_eq!(lab::count_trials(&mut w, b"long"), Err(relation::Fail::Tries));
    assert!(!frees(call, |x| x.len() == 2 * ROWS * TESTED));
}
