use moulin_core::gauss::sample;
use moulin_core::params::{FIPS_SMALL, PART_1, POLYNOMIALS};

use super::*;
use crate::batch::lifting::{attempt, hide_commitment, loaded};
use crate::batch::program::BatchProgram;
use crate::load::{key_claims, opened_share};
use crate::placement::Placement;
use crate::testing::{World, share, sum, tape};

const PARTIES: usize = 2;

/// A key of FIPS 204 with additive shares of the key vector and its MACs mod P, and of s1 mod q.
fn key() -> (PublicKey, Vec<Vec<Fp>>, Vec<Vec<Fq>>) {
    let (mut stream, matrix) = (tape("key"), Matrix::expand(&[5; 32]));
    let s: Vec<i64> = (0..LEN_L + LEN_K).map(|_| stream.draw::<1>(9, 4) as i64 - 4).collect();
    let at = |b: usize, j: usize| {
        (0..256)
            .map(|i| s[256 * b + i] * s[256 * b + (i + j) % 256] * if i + j < 256 { 1 } else { -1 })
            .sum::<i64>()
    };
    let gram =
        (0..GRAM).map(|j| (0..POLYNOMIALS).map(|b| if b < PART_1 { at(b, j) } else { 16 * at(b, j) }).sum());
    let mut k: Vec<Fp> = s.iter().copied().chain(gram).chain([0, 0]).map(Fp::from_i64).collect();
    let chi = F3([stream.value(), stream.value(), stream.value()]);
    let macs: Vec<Fp> = (0..k.len() / 3).flat_map(|b| (chi * element(&k, b)).0).collect();
    k.extend(chi.0.into_iter().chain(macs));
    let s: Vec<Fq> = s.into_iter().map(Fq::from_i64).collect();
    let t = matrix.times(&s[..LEN_L]).iter().zip(&s[LEN_L..]).map(|(&a, &b)| a + b).collect();
    let mask: Vec<Fq> = (0..LEN_L).map(|_| stream.value()).collect();
    let rest = s.iter().zip(&mask).map(|(&a, &b)| a - b).collect();
    (PublicKey::new(matrix, t), share(&k, PARTIES, &mut stream), vec![rest, mask])
}

/// A batch of four: for each attempt its copies at the parties and, last, at the coordinator.
fn batch(
    name: &str,
    key: &PublicKey,
    shares: &[Vec<Fp>],
    change: impl Fn(&mut [Fp]),
) -> Option<(Loaded, Vec<Vec<Attempt>>)> {
    let (placement, params) = (Placement::batch(4), FIPS_SMALL);
    let mut world = World::new(placement.layout(), PARTIES, name);
    let mut stages = world.each(|program| BatchProgram::new(program, &placement, &params).unwrap());
    while world.programs.iter_mut().zip(&mut stages).all(|(program, own)| own.stage(program).unwrap()) {
        world.open();
    }
    assert!(world.openings_hold());
    let kept: Vec<_> =
        stages.into_iter().zip(&world.programs).map(|(own, program)| own.keep(program)).collect();
    let mut d = sum(&(0..PARTIES)
        .map(|i| opened_share(Fp::ONE, &shares[i], &kept[i].loaded).to_vec())
        .collect::<Vec<_>>());
    change(&mut d);
    let (mut checks, mut rows) = (F3::ZERO, Vec::new());
    for own in kept {
        checks = checks + key_claims(own.loaded, &d).check_zero();
        rows.push(own.attempts.into_iter());
    }
    let mut attempts = Vec::new();
    while let Some(own) = rows.iter_mut().map(Iterator::next).collect::<Option<Vec<_>>>() {
        let pad = |i: usize, a: usize| {
            share(&[Fp::ZERO; LEN_L + LEN_K], PARTIES, &mut tape(&format!("{name} {a}"))).swap_remove(i)
        };
        let dither = |i: usize, a: usize, part: usize, count| {
            sample(
                [0, 1, 2, 3].map(|j| tape(&format!("{name} {i} {a} {part} {j}"))),
                params.dithers[part],
                count,
            )
        };
        let hide = |(i, (a, rows)): (usize, &(usize, AttemptRows))| {
            hide_commitment(
                &params,
                key.matrix(),
                rows,
                &pad(i, *a),
                &dither(i, *a, 0, LEN_L),
                &dither(i, *a, 1, LEN_K),
            )
        };
        let mut hidden: Vec<_> = own[..PARTIES].iter().enumerate().map(hide).collect();
        let sums = sum(&hidden.iter().map(|h| h.1.to_vec()).collect::<Vec<_>>());
        hidden.push(Default::default());
        attempts.push(
            own.into_iter().zip(hidden).map(|((_, rows), (y, _))| attempt(&params, rows, y, &sums)).collect(),
        );
    }
    (checks == F3::ZERO).then(|| (loaded(key, &params, &d), attempts))
}

/// One attempt, with a lie of the coordinator in one round. It gives the sums of the last round and the signature.
fn sign(
    loaded: &Loaded,
    copies: Vec<Attempt>,
    shares: &[Vec<Fq>],
    message: &[u8],
    lie: usize,
) -> (Vec<Fp>, Option<Vec<u8>>) {
    let bent = |round: usize, mut sums: Vec<Fp>| {
        // A change of bit 40 leaves the rounded w as it is, so only the MAC can tell.
        sums[0] = sums[0] + Fp::reduce(((round == lie) as u64) << if round == 1 { 40 } else { 0 });
        sums
    };
    let mu = loaded.key.mu(&[&[0, 0], message].concat());
    let (first, w): (Vec<_>, Vec<_>) = copies.into_iter().map(open_w).map(|(a, w)| (a, w.to_vec())).unzip();
    let w = bent(1, sum(&w));
    let (second, v): (Vec<_>, Vec<_>) = first
        .into_iter()
        .map(|a| open_v(a, loaded, &mu, w[..].try_into().unwrap()).unwrap())
        .map(|(a, v)| (a, [v]))
        .unzip();
    let v = bent(2, sum(&v))[0];
    let (mut third, check): (Vec<_>, Vec<_>) =
        second.into_iter().map(|a| open_check(a, &loaded.params, v)).map(|(a, c)| (a, *c)).unzip();
    let check = bent(3, sum(&check));
    let public = third.pop().unwrap();
    let z: Vec<_> = third
        .into_iter()
        .zip(shares)
        .map(|(a, s)| respond(a, &[check[0], check[1], check[2]], s[..].try_into().unwrap()).to_vec())
        .collect();
    let sums = sum(&z);
    let signature = assemble(&public, &loaded.key, &mu, sums[..].try_into().unwrap());
    (sums, signature)
}

/// Whether the sums of the last round are sums of two residues mod q, as they are when the cover cancels.
fn uncovered(sums: &[Fp]) -> bool {
    sums.iter().all(|x| x.value() < 2 * Q as u64)
}

/// Whether the sums look uniform mod P: about half lie in each half, and none is small.
fn covered(sums: &[Fp]) -> bool {
    let low = sums.iter().filter(|x| x.value() < moulin_core::field::P / 2).count();
    (550..730).contains(&low) && sums.iter().all(|x| x.value() >= 2 * Q as u64)
}

#[test]
fn honest_attempts_sign_or_stay_covered_and_each_lie_leaves_the_cover() {
    let (key, shares, shares_q) = key();
    let (mut signed, mut passing) = (0, None);
    for b in 0..3 {
        let (loaded, attempts) = batch(&format!("batch {b}"), &key, &shares, |_| ()).unwrap();
        for (a, copies) in attempts.into_iter().enumerate() {
            let (sums, signature) = sign(&loaded, copies, &shares_q, b"message", 0);
            assert!(uncovered(&sums) || covered(&sums) && signature.is_none());
            if let Some(signature) = signature {
                harness::stock::assert_verifies(key.bytes(), &[], b"message", &signature);
                (signed, passing) = (signed + 1, Some((b, a)));
            }
        }
    }
    assert!(signed >= 3, "{signed} of 12 attempts signed");
    // The same attempt, which signs when all sums are true, under a false sum in each round.
    let (b, a) = passing.unwrap();
    for lie in 1..4 {
        let (loaded, mut attempts) = batch(&format!("batch {b}"), &key, &shares, |_| ()).unwrap();
        let (sums, signature) = sign(&loaded, attempts.swap_remove(a), &shares_q, b"message", lie);
        assert!(covered(&sums) && signature.is_none(), "round {lie}");
    }
}

#[test]
fn loading_refuses_a_false_sum_and_a_false_share() {
    let (key, mut shares, _) = key();
    for at in [0, 2_900, 2_946, 5_000] {
        assert!(batch("load", &key, &shares, |d| d[at] = d[at] + Fp::ONE).is_none());
    }
    assert!(batch("load", &key, &shares, |_| ()).is_some());
    shares[1][7] = shares[1][7] + Fp::ONE;
    assert!(batch("load", &key, &shares, |_| ()).is_none());
}

#[test]
fn the_extension_passes_through_its_three_values() {
    let [o, i] = [Fp::ZERO, Fp::ONE];
    assert!([1, 2, 3].map(extension) == [[i, o, o], [o, i, o], [o, o, i]]);
    assert!(extension(4) == [1, -3, 3].map(Fp::from_i64));
}
