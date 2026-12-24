//! The laws that the ties take of the provers, played on the crate (lean/LAWS.md). mutants-laws.tsv lists a fault for each test.
#[allow(dead_code)]
mod common;

use common::{Rng, World};
use glaze_proof::relation::{NA, NK};
use glaze_proof::{Fp, Params, Pre, Statement, block_commit, leaf, prove, verify};

const SETS: [Params; 2] = [Params::level192(), Params::level228()];
const EDGES: [i32; 13] = [0, 1, -1, 364, -365, 3280, -3280, 3281, -3281, 29_524, -29_525, i32::MAX, i32::MIN];

fn context(r: &mut Rng) -> Vec<u8> {
    (0..36).map(|_| r.next() as u8).collect()
}

/// An entry: small, at an edge of a range, or any word.
fn entry(r: &mut Rng, small: i64, wild: u64) -> i32 {
    match r.below(1000) < wild {
        false => r.range(-small, small) as i32,
        true if r.below(2) == 0 => EDGES[r.below(13) as usize],
        true => r.next() as i32,
    }
}

fn pre(r: &mut Rng, wild: u64) -> Pre {
    Pre {
        a: core::array::from_fn(|_| entry(r, 3280, wild)),
        kappa: core::array::from_fn(|_| entry(r, 121, wild)),
        index: r.next() as u8,
        index_top: r.next() as u8,
        e: r.fp(),
        mu: [r.fp(), r.fp(), r.fp(), r.fp()],
    }
}

/// Both sets, and parameters of neither set.
fn params() -> Vec<Params> {
    let mut odd = Params::level192();
    odd.queries += 1;
    vec![SETS[0], SETS[1], odd]
}

/// Refine.Glaze.Computes and Refine.Glaze.Proves, blockCommit: on a context of 36 bytes and any
/// seed and kappa the call returns, twice the same value, whatever ran between.
#[test]
fn law_computes_block_commit() {
    let (mut r, mut made) = (Rng(1), 0);
    for p in params() {
        for wild in [0, 0, 8, 8, 1000] {
            let (c, s) = (context(&mut r), r.seed());
            let kappa: [i32; NK] = core::array::from_fn(|_| entry(&mut r, 121, wild));
            let first = block_commit(&p, &c, &s, &kappa);
            let _ = block_commit(&p, &context(&mut r), &s, &[1; NK]);
            assert_eq!(first, block_commit(&p, &c.clone(), &s, &kappa));
            made += first.is_ok() as u32;
        }
        for edge in EDGES {
            for at in [0, 1, NK - 1] {
                let mut kappa = [0; NK];
                kappa[at] = edge;
                if edge.unsigned_abs() > 364 {
                    let _ = block_commit(&p, &context(&mut r), &r.seed(), &kappa);
                }
            }
        }
    }
    assert!(made >= 4);
}

/// Refine.Glaze.Computes and Refine.Glaze.Proves, leaf and lengths; Shaped.leaf: on a context of 36 bytes and any witness
/// the call returns, twice the same value, and a leaf has 1,035 words below P.
#[test]
fn law_computes_leaf() {
    let (mut r, mut made, mut refused) = (Rng(2), 0, 0);
    for p in params() {
        for i in 0..300 {
            let (c, s, x) = (context(&mut r), r.seed(), pre(&mut r, [0, 2, 8, 1000][i % 4]));
            let first = leaf(&p, &c, &s, &x);
            let _ = leaf(&p, &context(&mut r), &s, &pre(&mut r, 0));
            assert_eq!(first, leaf(&p, &c.clone(), &s, &x.clone()));
            match first {
                Ok(y) => {
                    assert_eq!(y.len(), 1035);
                    assert!(y.iter().all(|&w| Fp::from_canonical(w.to_u64()) == Some(w)));
                    made += 1;
                }
                Err(_) => refused += 1,
            }
        }
    }
    assert!(made > 150 && refused > 300);
}

/// Refine.Glaze.Play.Keyed.fits: a leaf comes only for a direction with no entry above 3,280 in size. Each place takes
/// each edge, and one place all values up to 2^16 in size.
#[test]
fn law_keyed_fits() {
    let (mut r, p) = (Rng(3), SETS[0]);
    let (c, s, mut x) = (context(&mut r), r.seed(), pre(&mut r, 0));
    for t in 0..NA {
        for edge in EDGES {
            let old = core::mem::replace(&mut x.a[t], edge);
            let fits = if t % 16 == 0 { leaf(&p, &c, &s, &x).is_ok() } else { x.entries().is_ok() };
            assert_eq!(fits, edge.unsigned_abs() <= 3280, "{t} {edge}");
            x.a[t] = old;
        }
    }
    for v in -(1 << 16)..1 << 16 {
        x.a[NA - 1] = v;
        assert_eq!(x.entries().is_ok(), v.abs() <= 3280, "{v}");
    }
}

/// A world with the block, the leaf and the links made anew, so that a changed witness passes the first tests of prove.
fn resealed(mut w: World) -> World {
    w.block = block_commit(&w.p, &w.context, &w.block_seed, &w.pre.kappa).unwrap_or(w.block);
    w.opened = leaf(&w.p, &w.context, &w.block_seed, &w.pre).unwrap_or(w.opened);
    w.links = core::array::from_fn(|j| w.pre.mu[j] + w.link_challenge[j] * w.pre.e);
    w
}

/// One change of the statement or the witness, to an edge of its type or of a range that the prover tests.
fn changed(mut w: World, kind: u64, r: &mut Rng) -> World {
    let word = |r: &mut Rng| {
        [0, 1, (1 << 16) - 1, 1 << 16, (1 << 20) - 1, 1 << 20, 1 << 62, u64::MAX][r.below(8) as usize]
    };
    match kind {
        0 => w.rotation.fill(i16::MIN),
        1 => w.rotation.iter_mut().for_each(|x| *x = r.next() as i16),
        2 => w.rotation.truncate(r.below(66_049) as usize),
        3 => w.challenge = core::array::from_fn(|_| r.range(-1, 1) as i8),
        4 => w.challenge[r.below(256) as usize] = i8::MIN,
        5 => (w.low, w.high) = ([u32::MAX; 63], [0; 63]),
        6 => (w.low, w.high, w.radius) = ([u32::MAX; 63], [u32::MAX; 63], u32::MAX),
        7 => (w.low, w.high, w.radius) = ([0; 63], [u32::MAX; 63], r.next() as u32),
        8 => w.shifts = [r.next() as u8, r.next() as u8],
        9 => w.b_scaled = word(r),
        10 => w.multiplier = word(r),
        11 => (w.sent, w.half_b2) = (r.fp(), r.fp()),
        12 => w.context = (0..r.below(300)).map(|_| r.next() as u8).collect(),
        13 => w.pre = pre(r, 0),
        14 => w.pre = pre(r, 4),
        15 => (w.pre.index, w.pre.index_top) = (r.next() as u8, r.next() as u8),
        16 => w.pre.a = [if r.below(2) == 0 { 3280 } else { -3280 }; NA],
        17 => (w.pre.kappa, w.challenge, w.b_scaled) = ([121; NK], [1; 256], (1 << 16) - 1),
        18 => {
            (w.pre.a, w.pre.kappa, w.b_scaled) = ([255; NA], [0; NK], (1 << 16) - 1);
            w.rotation.fill(i16::MIN);
        }
        19 => (w.pre.a, w.pre.kappa, w.b_scaled) = ([0; NA], [0; NK], 0),
        _ => {}
    }
    let mut w = resealed(w);
    match kind {
        20 => w.opened.truncate(r.below(1035) as usize),
        21 => w.opened.push(r.fp()),
        22 => w.block[r.below(48) as usize] ^= 1,
        23 => w.links[r.below(4) as usize] += Fp::ONE,
        _ => {}
    }
    w
}

/// Refine.Glaze.Computes and Refine.Glaze.Proves, prove: on any statement and witness with words below P the call
/// returns, twice the same value.
#[test]
fn law_computes_prove() {
    let (mut r, mut made) = (Rng(4), 0);
    for kind in 0..26 {
        let w = changed(World::exact(SETS[kind as usize % 2], 100 + kind), kind, &mut r);
        let first = prove(&w.p, &w.statement(), &w.pre, w.radius, &w.block_seed, &w.seed);
        assert_eq!(
            first,
            prove(&w.p, &w.statement(), &w.pre.clone(), w.radius, &w.block_seed, &w.seed),
            "{kind}"
        );
        made += first.is_ok() as u32;
    }
    let w = World::exact(SETS[0], 99);
    assert!(prove(&params()[2], &w.statement(), &w.pre, w.radius, &w.block_seed, &w.seed).is_err());
    assert!(made >= 3);
}

/// A world whose sent score fits again after a change, if its other ranges hold: the slack is then the given one.
fn rescored(mut w: World, slack: i64) -> World {
    let kc = glaze_proof::relation::kappa_c(&w.challenge);
    let mut k: Vec<i128> =
        kc.iter().map(|row| (0..NK).map(|j| row[j] as i128 * w.pre.kappa[j] as i128).sum()).collect();
    let room = (w.b_scaled as i128).pow(2) - k.iter().map(|x| x * x).sum::<i128>();
    k.push(room.max(0).isqrt());
    let image = |t: usize| (0..NA).map(|i| w.rotation[t * NA + i] as i128 * w.pre.a[i] as i128).sum::<i128>();
    let cut = ((0..NA).map(|t| image(t) * k[t]).sum::<i128>() + 265_720).div_euclid(531_441) as i64;
    w.sent = w.pre.e - w.half_b2 - Fp::new(w.multiplier) * Fp::new(w.radius as u64) * Fp::from_i64(cut)
        + Fp::from_i64(slack);
    w
}

/// Worlds in which prove gives a proof, up to the edges of the relation's ranges, each with its proof.
fn proofs(seed: u64) -> Vec<(World, Vec<u8>)> {
    let (mut r, mut out) = (Rng(seed), Vec::new());
    for (i, kind) in [24, 24, 3, 6, 9, 10, 10, 12, 12, 19, 19, 11, 11].into_iter().enumerate() {
        let slack = [0, 2_141_450_960, -2_141_450_960][i % 3];
        let w = rescored(changed(World::new(SETS[i % 2], seed + i as u64), kind, &mut r), slack);
        if let Ok(proof) = prove(&w.p, &w.statement(), &w.pre, w.radius, &w.block_seed, &w.seed) {
            out.push((w, proof));
        }
    }
    assert!(out.len() >= 9, "{}", out.len());
    out
}

/// Refine.Glaze.Session.Prepared.complete: verify takes each proof that prove gives on true links.
#[test]
fn law_prepared_complete() {
    for (w, proof) in proofs(500) {
        let long = vec![7; 1 << 12];
        assert_eq!(verify(&w.p, &w.statement(), &proof), Ok(()));
        let st = Statement { party: &long, content: &[], attempt: u64::MAX, ..w.statement() };
        let proof = prove(&w.p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).expect("a proof");
        assert_eq!(verify(&w.p, &st, &proof), Ok(()));
    }
}

/// Refine.Glaze.Session.Prepared.complete, at the ends of the relation's ranges: both ends of the first and last shells
/// under J and J', entries of a and kappa at their ends, sparse and dense challenges, and the least and largest B.
#[test]
fn law_prepared_complete_ends() {
    let mut r = Rng(5);
    for (i, shell) in [0, 0, 30, 30, 31, 31, 62, 62, 45, 7, 31, 62].into_iter().enumerate() {
        let (mut w, sign) = (World::new(SETS[i / 2 % 2], 700 + i as u64), if i % 2 == 0 { 1 } else { -1 });
        let (t, u) = if shell < 31 { (shell, r.below(32) as usize) } else { (31, shell - 31) };
        w.pre.index = ((t + 32 - w.shifts[0] as usize) % 32) as u8;
        w.pre.index_top = ((u + 32 - w.shifts[1] as usize) % 32) as u8;
        w.radius = if sign == 1 { w.low[shell] } else { w.high[shell] };
        match i % 4 {
            0 => {
                w.pre.a = [0; NA];
                (w.pre.a[0], w.pre.a[NA - 1]) = (3280, -2461);
            }
            1 => {
                w.pre.a = [0; NA];
                (w.pre.a[NA - 1], w.pre.a[1]) = (-3280, 2461);
                w.pre.kappa[1..].iter_mut().for_each(|x| *x = if r.below(2) == 0 { 364 } else { -364 });
            }
            2 => {
                (w.challenge, w.pre.kappa[0]) = ([0; 256], if i % 8 == 2 { 29_524 } else { -29_524 });
                (w.challenge[0], w.challenge[255]) = (1, -1);
            }
            _ => w.challenge = core::array::from_fn(|_| if r.below(2) == 0 { 1 } else { -1 }),
        }
        let kc = glaze_proof::relation::kappa_c(&w.challenge);
        let entry = |row: &[i64; NK]| (0..NK).map(|j| row[j] * w.pre.kappa[j] as i64).sum::<i64>();
        let least = (kc.iter().map(|row| entry(row).pow(2)).sum::<i64>() - 1).isqrt() as u64 + 1;
        w.b_scaled = if i % 3 == 0 { (1 << 16) - 1 } else { least };
        let w = rescored(resealed(w), sign * 2_141_450_960);
        let proof = prove(&w.p, &w.statement(), &w.pre, w.radius, &w.block_seed, &w.seed).expect("a proof");
        assert_eq!(verify(&w.p, &w.statement(), &proof), Ok(()), "{i}");
    }
}

/// Refine.Glaze.Play.Crated.short, Proves.lengths and Shaped.prove: a proof has fewer than 2^24 bytes. Proofs at one set
/// differ by whole digests, and stay below 2^17 bytes with all the queries times log_n nodes that a proof can hold added.
#[test]
fn law_crated_short() {
    let mut rest = [None; 2];
    for (w, proof) in proofs(600) {
        let (size, most) = (w.p.hash_bytes, w.p.queries * w.p.log_n as usize);
        let own = proof.len() % size;
        assert_eq!(*rest[(w.p == SETS[1]) as usize].get_or_insert(own), own);
        assert!(proof.len() + most * size < 1 << 17);
    }
    assert!(rest.iter().all(|x| x.is_some()));
}
