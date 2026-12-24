//! Lagrange weights modulo q on shares and masks modulo p' (proofs/glaze-groups.md, section 7, "One modulus"), on row
//! 141 at 17 of 25. Sixteen cheaters know how the build under variants/groups-weights-modulo-q.toml forms a weight. Then
//! the responses of two honest signers add up to their nonces, known values and g c s_1, where g is a residue that
//! depends on the set. The coordinator calls sets with rising g: each stage leaves an error so small that the next g
//! times it does not wrap. Blocks hold one attempt, a dealer draws coins that pass, and the check runs only on the
//! rests that Keys forms.
#![cfg(feature = "groups")]
use attacks_glaze::groups::{World, bare, keys_with, known, less, set_of};
use attacks_glaze::joined::{Int, P, Q, centred, power};
use attacks_glaze::report;
use attacks_glaze::roots::{C, at_roots, from_roots, ints_at_roots};

const HONEST: [usize; 9] = [0, 1, 3, 5, 7, 8, 9, 11, 12];

/// The weight of party i in a set, as a residue in [0, q).
fn modulo_q(set: &[usize], i: usize) -> i64 {
    let step = |w: i64, &k: &usize| w * (k as i64 + 1) % Q * power(k as i64 - i as i64, Q - 2, Q) % Q;
    set.iter().filter(|&&k| k != i).fold(1, step)
}

#[test]
#[ignore = "a minute; tools/variants.py runs it"]
fn rising_multiples_of_the_key() {
    let (w, cheaters) = (
        World::deal(141, 5, 6, false).expect("a deal"),
        Vec::from_iter((0..25).filter(|i| !HONEST.contains(i))),
    );
    let (tables, held) = (w.tables(), w.read(&cheaters));
    let fixed: Vec<(Vec<Int>, i64)> = (0..13).map(|j| known(&held, j)).collect();
    let mut sets = Vec::new();
    for (j, l, u) in
        (0..81 * 16).map(|x| (HONEST[x / 144], HONEST[x / 16 % 9], cheaters[x % 16])).filter(|x| x.0 < x.1)
    {
        let set = set_of(&[j, l], &cheaters, &[u]);
        let g = centred([j, l].iter().map(|&i| modulo_q(&set, i) % P * fixed[i].1).sum(), P);
        sets.push((g, [j, l], set));
    }
    // The variances of an entry of the key and of two nonces.
    let (prior, noise) = (25.0 * 8.64, 2.0 * 1e10 / 17.0);
    let (mut seen, mut estimate, mut signed) = (Vec::new(), vec![[0.0; 256]; 7], 0);
    for (aim, count) in [(1_200, 4), (6_000, 3), (25_000, 3), (90_000, 2)] {
        let (g, pair, set) = sets.iter().min_by_key(|s| (s.0.abs() - aim).abs()).expect("a set");
        for r in w.releases(w.keys(&tables, set), count, &format!("weights {aim}")) {
            let mut z = vec![[0; 256]; 7];
            for &i in pair {
                let one = bare(&r, set, i, &keys_with(&held, i));
                (0..1792).for_each(|x| z[x / 256][x % 256] += one[x / 256][x % 256]);
                less(&mut z, &r.c, modulo_q(set, i), &fixed[i].0);
            }
            signed += usize::from(r.signed);
            seen.push((*g as f64, ints_at_roots(&r.c), z));
        }
        // Each pass unwraps all values around the last estimate and weighs them root by root.
        for (_, j) in (0..3).flat_map(|pass| (0..7).map(move |j| (pass, j))) {
            let (last, mut sum, mut weight) =
                (at_roots(&estimate[j]), [C::default(); 128], [1.0 / prior; 128]);
            for (g, c, z) in &seen {
                let near = from_roots(&std::array::from_fn(|x| (c[x] * last[x]).scale(*g)))
                    .map(|x| x.round() as i64);
                let value = ints_at_roots(&std::array::from_fn(|i| near[i] + centred(z[j][i] - near[i], P)));
                for x in 0..128 {
                    sum[x] = sum[x] + (c[x].conj() * value[x]).scale(g / noise);
                    weight[x] += c[x].norm2() * g * g / noise;
                }
            }
            estimate[j] = from_roots(&std::array::from_fn(|x| sum[x].scale(1.0 / weight[x])));
        }
    }
    let s1: Vec<Int> = estimate.iter().map(|p| p.map(|x| x.round() as i64)).collect();
    let outcome = format!("{signed} of {} sign; {}", seen.len(), w.judged(Some(s1)));
    report("twelve releases on four sets", &outcome, "12 of 12 sign; no forgery");
}
