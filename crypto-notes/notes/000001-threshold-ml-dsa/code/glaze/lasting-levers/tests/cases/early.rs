//! The test on early erasures. The root of a test gives the keys.
use crate::common::host::Host;
use crate::common::play::Play;
use crate::{erased, live};
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::pool::Levers;

/// The first, middle and last shares of products stand up to the last reply of the chain, and go with it.
fn products_go(ahead: bool) {
    let mut p = Play::new(5, 1, 3, 1);
    p.under(Levers { class: Class::A, tree: true, ahead });
    p.upto(6);
    let [_, products] = p.hosts[4].signer.seen().0;
    let places = [0, products.len() / 2, products.len() - 3];
    let shares = places.map(|at| [0, 1, 2].map(|i| products[at + i].value().to_ne_bytes()));
    drop(products);
    let held = || shares.map(|x| live::holding(x.as_flattened()));
    while !p.hub.over() {
        let replies = p.worded(true);
        assert_eq!(held(), [1; 3]);
        assert_eq!(p.deliver(&replies), [None; 5]);
    }
    assert_eq!(held(), [0; 3]);
    let zero = |h: &mut Host| h.signer.seen().0[1].iter().all(|x| x.value() == 0);
    assert!(p.hosts.iter_mut().all(zero));
}

// One test, since the list of live blocks is read while no other thread runs.
#[test]
fn secrets_go_in_time() {
    erased::in_time(Play::new(5, 1, 1, 1), "glaze-samples/pool-coins", 5, |p| p.hosts[0].signer.seen().2);
    products_go(false);
    products_go(true);
}
