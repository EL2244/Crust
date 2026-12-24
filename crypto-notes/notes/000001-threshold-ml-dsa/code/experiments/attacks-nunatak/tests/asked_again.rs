//! The form of the dealer's proof with no oracle, which is not built: the dealer keeps no state and answers each
//! level on the coins that a signer shows. The play takes the crate's prover on the tables of a real batch. A corrupt
//! E2 asks for level 5 again and again on other coins. The pads repeat, so each reply is a linear equation in the
//! folded factors of E1 and in these pads. In the control the dealer takes only the five coins of seed C, as tags on
//! them would make it, so all replies are equal.
use attacks_nunatak::dealing::{self, Coins, Dealer, basis, dot, elements, point};
use attacks_nunatak::group::{ROLES, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::report;
use harness::seed::{Seeds, fixed};
use nunatak::adder::Proof;
use nunatak::engine::Plan;
use nunatak::field::{Field, Gf256};
use nunatak::hash;
use nunatak::proof::{self, Coin};
use rayon::prelude::*;

/// The solution of n equations in n unknowns, each row with its right side last.
fn solve(mut m: Vec<Vec<Gf256>>) -> Vec<Gf256> {
    for col in 0..m.len() {
        let pivot = (col..m.len()).find(|&r| !m[r][col].is_zero()).unwrap();
        m.swap(col, pivot);
        let inverse = m[col][col].inv();
        let row: Vec<Gf256> = m[col].iter().map(|x| x.mul(inverse)).collect();
        for other in &mut m {
            let k = other[col];
            other.iter_mut().zip(&row).for_each(|(x, y)| *x = x.sub(k.mul(*y)));
        }
        m[col] = row;
    }
    m.iter().map(|row| row[m.len()]).collect()
}

/// A vector in l blocks, folded at z.
fn fold(v: &[Gf256], l: usize, z: Gf256) -> Vec<Gf256> {
    let (size, at) = (v.len().div_ceil(l), basis(1, l as u32, z));
    let column = |e: usize| v.iter().skip(e).step_by(size).copied().collect::<Vec<Gf256>>();
    (0..size).map(|e| dot(&column(e), &at)).collect()
}

#[test]
fn a_signer_that_changes_the_coins() {
    let shares = generated(Seeds::Fixed("attacks-nunatak/asked"));
    let (d, sid) = (Insider::new(&shares[2]), fixed("attacks-nunatak/asked/batch", 0));
    let plan = Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] };
    let deal = Dealer::new([d.pair[ROLES.a()], d.pair[ROLES.b()]], &d.public.a, sid, &plan);
    let (shape, u, v) = (dealing::shape(Proof::Dealer, &plan), deal.view(true).0, deal.view(false).0);
    let (slots, [l2, l3, l4, l5]) =
        (shape.slots(), <[usize; 4]>::try_from(proof::plan(shape.slots())).unwrap());
    let true_coins = dealing::hidden(&shares[1].keys()[ROLES.c()], &sid, true);
    let seed = |coins: &Coins| if let Coin::Weights(seed) = coins[0] { seed } else { panic!("a seed") };
    let same = |coins: &Coins| {
        seed(coins) == seed(&true_coins) && (1..5).all(|i| point(coins[i]) == point(true_coins[i]))
    };
    let dealer = |coins: &Coins, tags: bool| {
        let streams = [deal.stream(true), deal.stream(false)];
        (!tags || same(coins)).then(|| elements(&dealing::levels(&shape, &u, &v, coins, streams)[4]))
    };

    // E2 holds v and the pad pv. Each setting fixes the coins up to the third point, and asks on l4 + 1 fourth points.
    let pv = Gf256::draw(&mut hash::stream(&shares[1].keys()[ROLES.b()], &sid, b"nunatak/proof-dealer", 0));
    let setting = |number: u64| {
        let mut coins = dealing::hidden(&fixed("attacks-nunatak/asked/coins", number), &sid, true);
        let lanes = basis(1, 16, point(coins[1]));
        let at = |s: usize| (0..16).fold(Gf256::zero(), |sum, x| sum.add(lanes[x].scale(v[x * slots + s])));
        let folded = fold(
            &fold(&(0..slots).map(at).collect::<Vec<Gf256>>(), l2, point(coins[2])),
            l3,
            point(coins[3]),
        );
        let mut asks = Vec::new();
        for ask in 0..=l4 {
            let z = Gf256::coin(&mut hash::stream(&[ask as u8; 32], &sid, b"point", number as u32));
            coins[4] = Coin::Point(z);
            asks.push((basis(1, l4 as u32, z), fold(&folded, l4, z), dealer(&coins, false)?));
        }
        // At node e below l5 a reply is U_e V_e less a pad. Node l5 is not sent. The next two nodes give U_l5,
        // once the pad of U at node 0 is taken out between them.
        let mut columns: Vec<Vec<Gf256>> = Vec::new();
        for e in 1..l5 {
            let row = |(at, v, reply): &(Vec<Gf256>, Vec<Gf256>, Vec<Gf256>)| {
                at.iter().map(|a| a.mul(v[e - 1])).chain([Gf256::one(), reply[e]]).collect()
            };
            columns.push(solve(asks.iter().map(row).collect()));
        }
        let past = [1, 2].map(|n| basis(0, l5 as u32, Gf256::node(l5 as u32 + n)));
        let [one, two] = [0, 1].map(|n| {
            let row = |(at, v, reply): &(Vec<Gf256>, Vec<Gf256>, Vec<Gf256>)| {
                let whole = past[n][0].mul(pv).add(dot(v, &past[n][1..]));
                let known: Vec<Gf256> = columns.iter().map(|column| dot(at, column)).collect();
                let right = reply[l5 + n].sub(whole.mul(dot(&known, &past[n][1..])));
                at.iter().map(|a| a.mul(whole)).chain([Gf256::one(), right]).collect()
            };
            solve(asks.iter().map(row).collect())
        });
        let scale = past[0][l5].mul(past[1][0]).sub(past[1][l5].mul(past[0][0])).inv();
        let last = (0..l4).map(|k| one[k].mul(past[1][0]).sub(two[k].mul(past[0][0])).mul(scale)).collect();
        columns.push(last);
        Some((coins, columns))
    };

    let settings: Vec<_> = (0..8).into_par_iter().map(|number| setting(number).unwrap()).collect();
    let factors: Vec<[Vec<Gf256>; 4]> = settings
        .iter()
        .map(|(coins, _)| {
            let at = |l: usize, i: usize| basis(1, l as u32, point(coins[i]));
            [Gf256::weights(&seed(coins), shape.relations()), at(16, 1), at(l2, 2), at(l3, 3)]
        })
        .collect();
    // Entry i of the vector of level 4 is a sum over the lanes x and the blocks j and k of levels 2 and 3.
    let (size2, size3) = (slots.div_ceil(l2), slots.div_ceil(l2).div_ceil(l3));
    let entry = |i: usize| {
        let blocks = (0..l2).flat_map(|j| (0..l3).map(move |k| (j, k, j * size2 + k * size3 + i)));
        let blocks = blocks.filter(|&(_, k, s)| k * size3 + i < size2 && s < slots);
        let places: Vec<_> = blocks.flat_map(|b| (0..16).map(move |x| (x, b))).collect();
        let column = |&(x, (j, k, s)): &(usize, (usize, usize, usize))| {
            let one = |f: &[Vec<Gf256>; 4]| f[0][s / 2].mul(f[1][x]).mul(f[2][j]).mul(f[3][k]).0;
            factors.iter().flat_map(one).collect::<Vec<u64>>()
        };
        let target: Vec<u64> = settings.iter().flat_map(|s| s.1[i % l5][i / l5].0).collect();
        let bits = dealing::subset(&places.iter().map(column).collect::<Vec<Vec<u64>>>(), &target).unwrap().0;
        places.iter().zip(bits).filter(|&(&(x, (_, _, s)), bit)| (u[x * slots + s] == 1) == bit).count()
    };
    let right: usize = (0..size3).into_par_iter().map(entry).sum();
    let outcome = format!("{} asks give {right} of {} factors of E1", 8 * (l4 + 1), u.len());
    report("form with no oracle, no tags on coins", &outcome, "88 asks give 187904 of 187904 factors of E1");

    let other = dealing::hidden(&[1; 32], &sid, true);
    let changed = |i: usize| {
        let mut coins = true_coins.clone();
        coins[i] = other[i];
        dealer(&coins, true)
    };
    let refused = (0..5).filter(|&i| changed(i).is_none()).count();
    let answered = dealer(&true_coins, true).is_some();
    let outcome =
        format!("{refused} of 5 asks with one other coin refused; the true coins answered: {answered}");
    let expected = "5 of 5 asks with one other coin refused; the true coins answered: true";
    report("form with no oracle, tags on coins", &outcome, expected);
}
