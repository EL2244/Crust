//! Refusals of lists, entries and rests at their edges, the dealer of coins, and the drop of a block.
#[allow(dead_code)]
mod common;

use common::keys::Listed;
use common::pool::split;
use glaze::key::{KeyCheck, Rest};
use glaze_joined::form::Form;
use glaze_joined::gates::comb;
use glaze_joined::keys::{self, List, Load};
use glaze_joined::relation::Block;
use glaze_joined::rows::{self, Row};
use glaze_joined::{pool, toss};
use glaze_proof::Fp;
use std::mem::ManuallyDrop;

#[test]
fn a_list_names_each_set_once() {
    assert!(List::new(&[201], &[127, 254]).is_some());
    assert!(List::new(&[201], &[127, 127]).is_none());
}

#[test]
fn a_set_that_names_party_n_is_unlisted() {
    let key = Listed::passing(&[207], 2, 1);
    let mut e = key.entries(207).unwrap().swap_remove(1);
    e.set[4] = 5;
    assert_eq!(keys::checked(&[1; 64], &List::new(&[207], &[]).unwrap(), e).err(), Some(Load::Unlisted));
}

/// Each part holds as many ones as its squared length.
#[test]
fn a_rest_is_thin_under_half_of_the_mean() {
    let row = rows::row(207).unwrap();
    let counts = [row.core.format.l(), row.core.format.k()];
    let half = [0, 1].map(|p| {
        256 * counts[p] as i64 * row.core.widths[p].pow(2) * rows::rest_variance(&row) / 1_000_000_000 / 2
    });
    let thin = |less: [i64; 2]| {
        let part = |p: usize| {
            let ones = (half[p] - less[p]) as usize;
            (0..counts[p]).map(move |j| std::array::from_fn(|i| i64::from(256 * j + i < ones)))
        };
        keys::thin(&row, &Rest { x: part(0).chain(part(1)).collect(), scale: 1 })
    };
    assert_eq!([[0, 0], [1, 0], [0, 1]].map(thin), [false, true, true]);
}

/// A rest with one entry gives a kappa with one entry, and tau is 49. The widths are zero, so that no rest is thin.
#[test]
fn a_rest_on_the_grid_passes_at_the_bound_of_the_pad() {
    let late = rows::formed(211, Form { kind: 3, level: 192 }).unwrap();
    let core = glaze::params::Row { widths: [0; 2], ..late.core };
    let b = |row: &Row| rows::follows(row).check.b;
    let row = (late.b5..).map(|b5| Row { core, b5, d0: 0, ..late }).find(|row| b(row) % 7 == 0).unwrap();
    let design = |entry: i64| {
        let mut x = vec![[0; 256]; 11];
        x[0][0] = entry;
        keys::design(&row, &Rest { x, scale: 64 })
    };
    let (mut low, mut high) = (0, 1 << 20);
    while high - low > 1 {
        let middle = (low + high) / 2;
        *(if design(middle).is_ok() { &mut low } else { &mut high }) = middle;
    }
    let kappa = design(low).unwrap();
    assert!(7 * kappa[0] as i64 == b(&row) && kappa[1..] == [0; 127], "{} {}", kappa[0], b(&row));
    assert_eq!(design(high), Err(KeyCheck::Pad));
}

/// About half of the values have K = 0.
#[test]
fn the_dealer_of_coins_draws_values_of_both_forms() {
    let (group, keys) = common::run::small(5, 6, 1);
    let (chain, seen) = (group.row.core.chain, std::cell::Cell::new([0; 2]));
    let count = |e: &mut [Fp]| {
        let k = |x: &Fp| split(x.to_u64(), chain, group.follows.far, comb(7)).expect("a value of E").0;
        seen.set([e.len(), e.iter().filter(|x| k(x) == 0).count()]);
    };
    pool::dealt(&group, &keys, 4, &[1; 32], &count).expect("a pool");
    let [all, none] = seen.get();
    assert!(all >= 24 && all < 4 * none && 4 * none < 3 * all, "{all} {none}");
}

#[test]
#[allow(unsafe_code)]
fn a_dropped_block_holds_no_secret() {
    let (layout, context) =
        (rows::follows(&rows::row(207).unwrap()).numbers.layout, toss::context(&[1; 64], 0, u32::MAX));
    let mut block =
        ManuallyDrop::new(Block { layout, context, seed: [2; 32], kappa: [3; 128], nu: [Fp::ONE; 4] });
    // SAFETY: the block is dropped once, and the fields that are read afterwards are plain numbers.
    unsafe { ManuallyDrop::drop(&mut block) };
    assert!(block.seed == [0; 32] && block.kappa == [0; 128] && block.nu == [Fp::ZERO; 4]);
}
