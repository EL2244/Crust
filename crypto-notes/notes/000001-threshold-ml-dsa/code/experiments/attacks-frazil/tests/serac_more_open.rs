//! Serac with no slots: Open of the check shows a nonce, and masked numbers on five such nonces give the key. A copy is a
//! new process on the stored forms and the old bytes of its salt. Holders 0 to f form the panel of Open and of the number
//! that moves a mask into bits. All plays take the second kind and one stage.
mod serac_record;

use attacks_frazil::{forges, outcome, solve};
use mldsa::{Poly, ring};
use seed_engine::prime::{self, P};
use seed_engine::program::members;
use seed_engine::{Set, gr, wire};
use serac::coordinator::Want;
use serac::kits;
use serac_record::common::{World, hand};
use serac_record::open::{self, even_root, resume};
use serac_record::*;

/// For the judge: the places of the newest free nonce that agree with these. The shares sum to 480 x modulo 2^17.
fn right(w: &World, found: &[i64]) -> usize {
    let name = *w.coordinator.free(0).0.last().unwrap();
    let sum =
        |i: usize| w.signers.iter().map(|&j| w.parties[j].nonce(&name).unwrap().share[i] as i64).sum::<i64>();
    (0..1280).filter(|&i| (sum(i) - 480 * found[i]) % (1 << 17) == 0).count()
}

fn nonce(cell: Cell) -> Vec<String> {
    let (mut w, panel) = (generated(&row(cell, 1), "open"), (1 << (cell.2 + 1)) - 1);
    let x = record(&mut w, (Want::Nonces, 1), 0, &|_, _| {}).unwrap();
    let shown = |again: Set, counts: &[usize]| {
        let views = open::views(&w, &x, again, *counts.last().unwrap());
        let one = |&k: &usize| match open::places(&w, &x, &views[..=k]) {
            Ok(found) => format!("{} of 1280 places after {k} resumptions", right(&w, &found)),
            Err(why) => format!("{why} after {k}"),
        };
        counts.iter().map(one).collect::<Vec<_>>().join(", ")
    };
    vec![
        format!("{}, cheaters and copies fill the panel of Open: {}", name(cell), shown(panel, &[9, 10, 11])),
        format!("{}, one good holder in the panel: {}", name(cell), shown(panel - 1, &[11])),
    ]
}

#[test]
fn open_shows_the_nonce() {
    outcome("serac-open", &nonce((3, 3, 1)));
}

#[test]
#[ignore = "about a minute of processor time"]
fn open_shows_the_nonce_among_five() {
    outcome("serac-open-more", &nonce((5, 5, 2)));
}

fn odd_inverse(a: u64) -> u64 {
    (0..6).fold(a, |x, _| x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))))
}

/// The masks of a pool modulo P / 4. The members of again run once more, on false squares, up to the place e.
fn masks(w: &World, x: &Record, count: usize, again: Set) -> Vec<u64> {
    let p = w.parties[0].group().profile;
    let (layout, plan) =
        kits::Layout::new(&p, &w.terms, hand::set(&w.signers), x.request.preparers, count).unwrap();
    let (l, public) = (&layout.slots[0], |y, bits| {
        let at = plan.place_of_public(y);
        wire::take_wide(&x.replies[plan.round(at)][0][plan.reply_at(at, 0)], count, bits).unwrap()
    });
    let roots = |i: usize| public(l.lifted[i].1, 41 - i).into_iter().map(|y| even_root(y, 41 - i)).collect();
    let (roots, place): (Vec<Vec<u64>>, _) =
        ((0..41).map(roots).collect(), plan.place_of_public(l.covered.1));
    let bent = |i: usize, v: u64| (v + 2).wrapping_mul(v + 3) & gr::mask(41 - i);
    let mut second = vec![0; count];
    for j in members((1 << (w.terms.f + 1)) - 1) {
        let mut reply = x.replies[1][j].clone();
        for i in 0..41 {
            let mut b = Vec::new();
            wire::put_wide(&mut b, &roots[i].iter().map(|&v| bent(i, v)).collect::<Vec<_>>(), 41 - i);
            reply[plan.reply_at(plan.place_of_public(l.lifted[i].1), j)].copy_from_slice(&b);
        }
        let sent = if again >> j & 1 == 1 {
            resume(w, x, j, &[x.replies[0][j].clone(), reply])
        } else {
            x.sent[2][j].clone()
        };
        wire::add_wide(&mut second, &sent[plan.sent_at(place, j)], 41, true);
    }
    let first = public(l.covered.1, 41);
    let one = |y: usize| {
        // The two values differ by the sum of 2^i times the lift of bit i at the false root, less this bit.
        let lift = |i: usize, bit: u64| {
            let (root, other) = (roots[i][y], even_root(bent(i, roots[i][y]), 41 - i));
            let drawn = if bit == 0 { root } else { !root };
            drawn
                .wrapping_sub(other)
                .wrapping_mul(odd_inverse((2 * other + 1).wrapping_neg()))
                .wrapping_sub(bit)
                << i
        };
        let mut rest = (0..41).fold(first[y].wrapping_sub(second[y]), |s, i| s.wrapping_sub(lift(i, 0)));
        let mut number = first[y];
        for i in 0..39 {
            if rest >> (i + 2) & 1 == 1 {
                (rest, number) =
                    (rest.wrapping_sub(lift(i, 1).wrapping_sub(lift(i, 0))), number.wrapping_add(1 << i));
            }
        }
        (((number & gr::mask(39)) as u128 * P as u128) >> 41) as u64
    };
    (0..count).map(one).collect()
}

/// Least squares, for few unknowns.
fn fit(rows: &[Vec<f64>], side: &[f64]) -> Vec<f64> {
    let n = rows[0].len();
    let entry =
        |i: usize, k: usize| rows.iter().zip(side).map(|(r, y)| r[i] * if k < n { r[k] } else { *y }).sum();
    let mut m: Vec<Vec<f64>> = (0..n).map(|i| (0..=n).map(|k| entry(i, k)).collect()).collect();
    for c in 0..n {
        let pivot: Vec<_> = m[c].iter().map(|x| x / m[c][c]).collect();
        m.iter_mut().for_each(|r| {
            let by = r[c];
            (c..=n).for_each(|k| r[k] -= by * pivot[k]);
        });
        m[c] = pivot;
    }
    m.iter().map(|r| r[n]).collect()
}

/// A masked number less the guess of its mask is <c, u> plus a term in Gamma near 6.8, modulo 2^15. The fractional parts
/// fix this term up to one whole number, and 256 values then give u for each nonce.
fn key(w: &World, nonces: &[Vec<i64>], values: &[Vec<(Poly, [i64; 128], f64)>]) -> bool {
    let all: Vec<_> = values.concat();
    let rows: Vec<Vec<f64>> = all.iter().map(|v| v.1.iter().map(|x| *x as f64).collect()).collect();
    let g = w.parties[0].group();
    let turn = all.iter().fold((0.0, 0.0), |s, v| {
        let (y, x) = (v.2 * core::f64::consts::TAU).sin_cos();
        (s.0 + y, s.1 + x)
    });
    let mut term = vec![f64::atan2(turn.0, turn.1) / core::f64::consts::TAU; all.len()];
    for _ in 0..12 {
        let near: Vec<_> = all.iter().zip(&term).map(|(v, t)| v.2 - (v.2 - t).round()).collect();
        let gamma = fit(&rows, &near);
        term = rows.iter().map(|r| r.iter().zip(&gamma).map(|(a, b)| a * b).sum()).collect();
    }
    (5..10).any(|whole| {
        let product = |k: usize| {
            let rows = values[k].iter().map(|v| v.0.to_vec()).collect();
            let side = (0..256).map(|i| (values[k][i].2 - term[256 * k + i]).round() as i64 - whole);
            let u = solve(rows, side.map(ring::reduce_signed).collect()).unwrap();
            u.into_iter().map(|x| ring::centre(x) as i64).collect::<Vec<_>>()
        };
        let s = from_products(&nonces.concat(), &(0..5).flat_map(product).collect::<Vec<_>>());
        s.is_some_and(|s| forges(g.pk(), g.t(), &s))
    })
}

/// Each attempt stops after Mask, so its nonce stays untested and serves again.
#[test]
#[ignore = "some minutes of processor time"]
fn masked_numbers_on_five_nonces_give_the_key() {
    let (mut w, mut nonces, mut names) = (generated(&row((3, 3, 1), 1), "values"), Vec::new(), Vec::new());
    for _ in 0..5 {
        let x = record(&mut w, (Want::Nonces, 1), 0, &|_, _| {}).unwrap();
        names.push(*w.coordinator.free(0).0.last().unwrap());
        nonces.push(open::places(&w, &x, &open::views(&w, &x, 3, 11)).unwrap());
    }
    let (mut known, mut values, mut pools) = (Vec::new(), [(); 2].map(|_| vec![Vec::new(); 5]), 0);
    while values[0].iter().any(|v| v.len() < 256) {
        let mut fill = |w: &mut World, want: Want| {
            let count = if want == Want::Kits { 1024 } else { 5 };
            let x = record(w, (want, count), w.batches.iter().sum(), &|_, _| {}).unwrap();
            if want == Want::Kits {
                (known, pools) = (vec![masks(w, &x, count, 3), masks(w, &x, count, 1)], pools + 1);
            }
        };
        let entries = until(&mut w, b"m", 1, Some(&mut fill));
        let (x, end) = (w.coordinator.current().unwrap(), entries[0].len());
        let (c, square, k) = (x.3.c, x.3.square, names.iter().position(|y| *y == x.4[0]).unwrap());
        let kit = entries[0][end - 2] as usize + 256 * entries[0][end - 1] as usize;
        let sent = answers(&mut w, b"m", &entries);
        let d = sent.iter().fold(0, |s, m| prime::add(s, prime::take(&m[m.len() - 7..], 1).unwrap()[0]));
        let value = |mask: u64| {
            (prime::sub(d, mask) as f64 * 131072.0 / P as f64 + 16384.0).rem_euclid(32768.0) - 16384.0
        };
        if values[0][k].len() < 256 {
            (0..2).for_each(|i| values[i][k].push((c, square, value(known[i][kit]))));
        }
    }
    let lines = [
        format!(
            "3 of 3, one cheater and one copy: 11 resumptions show each of five nonces, and one shows the masks of each of {pools} pools"
        ),
        format!(
            "1280 masked numbers from {} attempts, {} releases: {}",
            w.parties[2].used().0,
            w.parties[2].used().1,
            gain(key(&w, &nonces, &values[0]))
        ),
        format!("with no copy in the pools: {}", gain(key(&w, &nonces, &values[1]))),
    ];
    outcome("serac-open-key", &lines);
}
