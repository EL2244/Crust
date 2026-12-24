//! Premises of the tie to Lean, played against the crate. The private modules are read from src.
use rime_wider::{Digest, Key, Parties, Party};
use src::{family, labels, lists, params, posterior, sets, tables, wipe};

#[allow(dead_code)]
#[path = "../src"]
mod src {
    pub(crate) mod family;
    pub(crate) mod labels;
    pub(crate) mod lists;
    pub(crate) mod params;
    pub(crate) mod posterior;
    pub(crate) mod sets;
    pub(crate) mod tables;
    pub(crate) mod wipe;
}

/// The row of group estimates for T of N, without the mark of bound sessions and with it.
fn rows(t: u16, n: u16) -> [params::Row; 2] {
    let plain = params::Row::find_form(2, t, n, 0, false).unwrap();
    let mut marked = plain.clone();
    marked.form |= 128;
    [plain, marked]
}

/// The sets of the list that hold party i, as `Row.held` and `Row.own` pick them.
fn holding(list: &[Parties], i: Party) -> Vec<Parties> {
    list.iter().copied().filter(|s| s >> (i - 1) & 1 == 1).collect()
}

/// The clause at each party of the row, on ten threads.
fn weights_at_all_parties(t: u16, n: u16) {
    let [plain, marked] = &rows(t, n);
    let (holders, groups) = (&family::holders(plain), &family::groups(plain));
    let party = |i| {
        let (held, own) = (holding(holders, i), holding(groups, i));
        let weights = posterior::of(plain, &held, &own, 24);
        assert_eq!(weights.len(), held.len() * own.len());
        assert!(weights == posterior::of(marked, &held, &own, 24), "party {i}");
    };
    std::thread::scope(|s| {
        (1..11).for_each(|a| drop(s.spawn(move || (a..n + 1).step_by(10).for_each(party))))
    });
}

/// `Refine.RimeWider.Computes.weights`: on the held sets and the groups of a party, posterior::of returns one weight for each pair
/// of them, the same with the mark and without. The model leaves the values free. All parties of the two smaller rows.
#[test]
fn law_computes_weights() {
    weights_at_all_parties(3, 10);
    weights_at_all_parties(3, 25);
}

/// The same at 3 of 64: cargo test -p rime-wider --test laws -- --ignored
#[test]
#[ignore = "minutes on ten cores"]
fn law_computes_weights_three_of_sixty_four() {
    weights_at_all_parties(3, 64);
}

/// The same clause on all four rows and all parties, with the held sets cut to the first 36: the call returns, and neither it nor
/// the ratios, through which it reads the row, depend on the mark.
#[test]
fn law_computes_weights_mark() {
    for (t, n) in [(3, 10), (3, 25), (3, 64), (5, 25)] {
        let [plain, marked] = &rows(t, n);
        let (holders, groups) = (family::holders(plain), family::groups(plain));
        for i in 1..n + 1 {
            let (held, own) = (&holding(&holders, i)[..36], holding(&groups, i));
            assert_eq!(posterior::ratios(plain, &own), posterior::ratios(marked, &own));
            let weights = posterior::of(plain, held, &own, 24);
            assert_eq!(weights.len(), held.len() * own.len());
            assert!(weights == posterior::of(marked, held, &own, 24));
        }
    }
}
