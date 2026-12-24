//! The soft veto of limit 1 of proofs/glaze-keygen.md. One cheater adds a vector under the bound to its part of u_0,
//! which widens the key. In signing, cheaters take narrow nonces, which no step tests. The plays on blocks run the
//! crates under all rules. Those on formats are a model: normal draws for the key, and the crate's sampler, steering and
//! format test.
mod keygen_common;
use glaze::draw::Draw;
use glaze::nonce::Samplers;
use glaze::params::{Derived, Row};
use glaze::session::Signer;
use keygen_common::*;
use std::sync::Arc;

/// The samplers of a cheater: deviations 1,000 and 300.
fn narrow(row: &Row) -> Samplers {
    let thin =
        Derived { var1: (1_000_000, 1), var2: (90_000, 1), var0: (90_000, 1), ..glaze::params::derive(row) };
    Samplers::new(&thin)
}

/// A vector with one large value in each polynomial of the first part, and values of a fixed size at all other places.
/// The plays take sizes at which an honest set passes the format about once in a hundred tries, and at which the
/// large values stay four deviations of u_0 or more under its bound.
fn wide(row: &Row, large: i64, sizes: [i64; 2]) -> Vec<Int> {
    let (l, mut stream) = (row.format.l(), hk("a wide vector", &[]));
    let mut value = |j: usize| if stream.byte() & 1 == 1 { sizes[j / l] } else { -sizes[j / l] };
    let mut out: Vec<Int> =
        (0..l + row.format.k()).map(|j| std::array::from_fn(|_| value(j.min(l)))).collect();
    (0..l).for_each(|j| out[j][17 * j] = large);
    out
}

/// Key generation, in which the last party adds this vector, and 30 blocks of the row's size on dealt coins for each
/// set, with all tests and proofs. Each set comes with the members that take narrow nonces.
fn blocks(g: &Rig, number: u8, by: &[Int], sets: &[(&[usize], &[usize])]) -> Vec<[usize; 3]> {
    let (p, mut ring, last) = (&g.plan, g.ring(1), g.plan.n() - 1);
    let (record, cert) = committed(g, &mut ring, &[last], |_, op| shift(op, 0, &residues(by))).unwrap();
    ring.truly(4, &[last]).unwrap();
    let (row, own) = (
        glaze::list::row(number).unwrap(),
        p.restring(&ring.end(last).string, &record, &g.held(&[last], 1, &ring)),
    );
    let plain = group(p, &record, &cert, number, row.per_block);
    let mut thin = Arc::into_inner(group(p, &record, &cert, number, row.per_block)).unwrap();
    *thin.parts().samplers = narrow(&row);
    let thin = Arc::new(thin);
    let count = |(set, cheaters): &(&[usize], &[usize])| {
        let signer = |&i: &usize| {
            let string = if i == last { &own } else { &ring.end(i).string };
            let mut key = keys(&p.load(&record, i, string, &cert).unwrap(), number, set).unwrap();
            if !cheaters.contains(&i) {
                return Signer::new(plain.clone(), key);
            }
            // With these two at zero the nonce is the narrow draw alone, and the proved score reads neither.
            (key.tested.inverse, key.tested.phi) = ([0; 256], [0; 256]);
            Signer::new(thin.clone(), key)
        };
        let made =
            releases(&plain, set.iter().map(signer).collect(), 30, false, b"approved", g.seeds).unwrap();
        [made.iter().filter(|r| r.signs(&plain, b"approved")).count(), made.len(), cheaters.len()]
    };
    sets.iter().map(count).collect()
}

/// The words for counts of passes, of tries and of narrow nonces.
fn words(counts: &[[usize; 3]]) -> String {
    let one = |x: &[usize; 3]| format!("{} of {} with {} narrow nonces", x[0], x[1], x[2]);
    counts.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// At 5 of 7, recentred by the module lab of glaze-keygen.
#[test]
#[ignore = "2 minutes"]
fn soft_veto_at_5_of_7() {
    let (g, row) = (Rig::new(&[], true), glaze::list::row(101).unwrap());
    let (honest, mixed) = (&[0, 1, 2, 3, 4][..], &[0, 1, 2, 5, 6][..]);
    let sets = [(honest, &[][..]), (mixed, &[5, 6]), (mixed, &[])];
    let made = blocks(&g, 101, &wide(&row, 260_000, [5000, 2200]), &sets);
    let expected = words(&[[0, 19, 0], [11, 21, 2], [0, 21, 0]]);
    report("releases that sign in 30 blocks on the widened key, row 101", &words(&made), &expected);
    let made = blocks(&g, 101, &wide(&row, 0, [0, 0]), &sets[..1]);
    report("the same on the true key", &words(&made), &words(&[[19, 20, 0]]));
}

/// At 13 of 19 on ML-DSA-87.
#[test]
#[ignore = "6 minutes"]
fn soft_veto_at_13_of_19() {
    let seeds = Seeds::Fixed("attacks-glaze/keygen-large");
    let machines = machines(19, seeds);
    let g = Rig { plan: Plan::new(&[25, 118], &[0x1fff, 0x7ffc0], false, &machines), machines, seeds };
    let (row, honest, mixed) = (glaze::list::row(118).unwrap(), members(0x1fff), members(0x7ffc0));
    let sets = [(&honest[..], &[][..]), (&mixed, &mixed[7..])];
    let made = blocks(&g, 118, &wide(&row, 258_000, [0, 1735]), &sets);
    let expected = words(&[[0, 20, 0], [12, 18, 6]]);
    report("releases that sign in 30 blocks on the widened key, row 118", &words(&made), &expected);
    let made = blocks(&g, 118, &wide(&row, 0, [0, 0]), &sets[..1]);
    report("the same on the true key", &words(&made), &words(&[[16, 17, 0]]));
}

/// The share of steered attempts whose format passes, with no joint test, for each count of narrow nonces. The key is
/// one draw for the sum of all noises, less the vector.
fn formats(row: &Row, by: &[Int], counts: &[usize]) -> Vec<[usize; 3]> {
    let (d, l, k) = (glaze::params::derive(row), row.format.l(), row.format.k());
    let noise = row.widths.map(|w| (100 * row.n as i64 * w * w, (row.n - row.t + 1) as i64 * 1_000_000));
    let mut key = Samplers::with_variances(noise, l, k).draw(&mut Draw::new("key", &[&[row.number]]));
    add(&mut key, -1, by);
    let public = glaze::fips::Public::of_key(row.format, [row.number; 32], &key);
    let table = glaze::steer::Table::new(&public, row.dev2, d.cell);
    let (wide, thin) = (Samplers::new(&d), narrow(row));
    let attempt = |f: usize, a: usize| {
        let mut stream = Draw::new("nonces", &[&[row.number, f as u8], &a.to_le_bytes()]);
        let (mut cells, mut sum) = (vec![[0u16; 256]; k], vec![[0; 256]; l]);
        for i in 0..row.signers {
            let y = if i < f { &thin } else { &wide }.draw(&mut stream);
            let w = public.image(&y);
            let cell = |x: u32| (i64::from(x.min(mldsa::Q - 2)) / d.cell) as u16;
            let all = cells.as_flattened_mut().iter_mut().zip(w.as_flattened());
            all.for_each(|(c, &x)| *c = (*c + cell(x)) % (1 << row.cell_bits));
            add(&mut sum, 1, &y[..l]);
        }
        let pick = glaze::steer::steer(&table, &glaze::fips::mu(&public, b"approved"), &cells, row.signers)?;
        add(&mut sum, 1, &glaze::steer::offset(row.format, &pick));
        add(&mut sum, 1, &times(&pick.c, &key[..l]));
        Some(public.finish(&pick.c_tilde, &sum, &pick.w1).is_some())
    };
    let share = |&f: &usize| {
        let part = |w: usize| (50 * w..50 * (w + 1)).filter_map(|a| attempt(f, a)).collect::<Vec<_>>();
        let made = side_by_side((0..8).collect(), part).concat();
        [made.iter().filter(|x| **x).count(), made.len(), f]
    };
    counts.iter().map(share).collect()
}

/// On three rows: the true key, a key that one party widens under the bound, and keys that N - T parties widen by twice
/// a sum of pieces that they hold. This turns the sign of the sum in u_0, and so leaves u_0 at its size.
#[test]
fn formats_on_three_rows() {
    let rows = [
        (107, 240_000, [0, 2190], 10.17, [50_388.0, 1716.0], [289, 3, 6, 202, 71, 343, 276, 396]),
        (118, 258_000, [0, 1735], 10.17, [50_388.0, 1716.0], [357, 3, 14, 286, 340, 396, 359, 400]),
        (120, 240_000, [0, 2000], 13.63, [2_042_975.0, 24_310.0], [316, 3, 3, 254, 0, 0, 33, 195]),
    ];
    for (number, large, sizes, alpha, [all, unheld], passes) in rows {
        let row = glaze::list::row(number).unwrap();
        let (f, l, k) = (row.n - row.t, row.format.l(), row.format.k());
        let pieces = |count: f64, name: &str| {
            let variances = row.widths.map(|w| ((alpha * count * (w * w) as f64) as i64, 1_000_000));
            Samplers::with_variances(variances, l, k).draw(&mut Draw::new(name, &[]))
        };
        let turned =
            |share: f64| pieces(share * (all - unheld), "turned").iter().map(|p| p.map(|x| -2 * x)).collect();
        let plays: [(_, Vec<Int>, _, _); 4] = [
            ("true key", wide(&row, 0, [0, 0]), 0.0, vec![0]),
            ("widened under the bound", wide(&row, large, sizes), 0.0, vec![0, 1, f]),
            ("the signs of all held pieces turned", turned(1.0), 1.0, vec![0, f]),
            ("the signs of an eighth of them turned", turned(0.125), 0.125, vec![0, f]),
        ];
        let mut passes = passes.iter();
        for (name, by, share, counts) in plays {
            // u_0 without its noises, which are small beside the pieces, lies under the bound, or under six deviations
            // of its first part.
            let mut u0 = pieces(all - share * (all - unheld), "others");
            add(&mut u0, 1, &by);
            if share > 0.0 {
                add(&mut u0, 1, &pieces(share * (all - unheld), "turned"));
            }
            let bound = if share > 0.0 {
                6.0 * (alpha * all).sqrt() * row.widths[0] as f64 / 1000.0
            } else {
                BOUND.into()
            };
            assert!(u0.as_flattened().iter().all(|x| (x.abs() as f64) < bound));
            let expected: Vec<_> = counts.iter().map(|&f| [*passes.next().unwrap(), 400, f]).collect();
            let name =
                format!("formats that pass in the model of row {number}, {} of {}, {name}", row.t, row.n);
            report(&name, &words(&formats(&row, &by, &counts)), &words(&expected));
        }
    }
}
