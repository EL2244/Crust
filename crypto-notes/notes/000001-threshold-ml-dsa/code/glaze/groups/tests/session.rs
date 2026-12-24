//! Signatures for stock verifiers, by sets that the key never saw together.
#[allow(dead_code)]
mod common;

use common::run::{self, Counts, Fail};
use glaze::draw::Draw;
use glaze_groups::deal::Deal;
use glaze_groups::store::{Record, Store};
use glaze_joined::form::Form;
use glaze_joined::keys::Key;
use glaze_joined::pool::{Family, Pool, Request};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use std::sync::Arc;

/// A signature on dealt coins that pass, on blocks of two attempts.
fn sign(stores: &[Store], row: u8, keys: Vec<Key>) -> Result<Vec<u8>, Fail> {
    let mut group = common::group(stores[0].record(), row);
    group.row.core.per_block = 2;
    let group = Arc::new(group);
    let made = glaze_joined::pool::dealt(&group, &keys, 3, &[row; 32], &run::into_window(&group));
    let (ready, pool) = made.expect("a pool");
    let (mut signers, seeds) = (common::seated(&group, keys, ready), Seeds::Fixed("glaze-groups/session"));
    let mut meter = Meter::new(stores.len());
    let sig =
        run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", seeds, &mut Counts::default())?;
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
    Ok(sig)
}

fn stores(rows: &[u8]) -> Vec<Store> {
    let class = common::class(rows, &[]);
    common::unchecked(Deal::under(&class, &[5; 64], &[6; 64], [1; 32]).expect("a deal"))
}

#[test]
fn any_seven_of_ten_sign_and_a_share_for_another_set_does_not() {
    let (stores, set) = (stores(&[common::SMALL]), [0, 2, 3, 5, 6, 8, 9]);
    sign(&stores, common::SMALL, common::keys(&stores, common::SMALL, &set)).expect("signed");
    let mut keys = common::keys(&stores, common::SMALL, &set);
    keys[0].share = common::keys(&stores, common::SMALL, &[0, 1, 2, 3, 4, 5, 6])[0].share.clone();
    assert!(matches!(sign(&stores, common::SMALL, keys), Err(Fail::Exhausted)));
}

#[test]
fn thirteen_of_nineteen_sign_on_pairs_and_on_triples() {
    for row in [146, 147] {
        let stores = stores(&[row]);
        sign(&stores, row, common::keys(&stores, row, &(6..19).collect::<Vec<_>>())).expect("signed");
    }
}

#[test]
fn one_key_signs_with_17_and_with_25() {
    let stores = stores(&[141, 144]);
    let set: Vec<usize> = (0..25).filter(|i| i % 3 != 1).collect();
    sign(&stores, 141, common::keys(&stores, 141, &set)).expect("signed");
    sign(&stores, 144, common::keys(&stores, 144, &(0..25).collect::<Vec<_>>())).expect("signed");
}

#[test]
fn a_whole_run_on_the_lattice_engine() {
    let stores = common::dealt(&common::class(&[common::SMALL], &[]), Seeds::Fixed("glaze-groups/whole"));
    let group = Arc::new(common::group(stores[0].record(), common::SMALL));
    let keys = common::keys(&stores, common::SMALL, &[0, 1, 2, 3, 4, 5, 6]);
    run::whole::<Lattice>(&mut Meter::new(7), &group, keys, 3, Seeds::Fixed("glaze-groups/ring"))
        .expect("signed");
}

/// A key names its form in cd. Equal bytes give another key in each form, a record comes back in its own form, and a
/// key of one form serves no group and no pool of the other.
#[test]
fn a_key_signs_in_the_form_that_its_class_names() {
    let (row, set) = (common::SMALL, [0, 2, 3, 5, 6, 8, 9]);
    let deal = |form| {
        let deal = Deal::under(&common::class_in(form, &[row], &[]), &[5; 64], &[6; 64], [1; 32]);
        common::unchecked(deal.expect("a deal"))
    };
    let (plain, tossed) = (deal(Form::PLAIN), deal(Form::TOSSED));
    assert!(plain[0].group() != tossed[0].group());
    for (stores, form) in [(&plain, Form::PLAIN), (&tossed, Form::TOSSED)] {
        let record = stores[0].record();
        let read = Record::read(record.bytes(), &[5; 64], &record.kid()).expect("a record");
        assert!(read.class().list().form() == form && common::keys(stores, row, &set)[0].form == form);
        sign(stores, row, common::keys(stores, row, &set)).expect("signed");
    }
    // The plain record under the digest of the tossed class keeps neither its name nor its stores.
    let mut moved = plain[0].record().bytes().to_vec();
    moved[6..70].copy_from_slice(&tossed[0].record().bytes()[6..70]);
    assert!(Record::read(&moved, &[5; 64], &plain[0].record().kid()).is_none());
    let (mut group, key) = (common::group(plain[0].record(), row), common::keys(&plain, row, &set).remove(0));
    assert!(key.serves(&group));
    group.row.form = Form::TOSSED;
    let (request, mut crs) = (Request::of(&group, &set, 1, Family::Squares), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
    assert!(!key.serves(&group) && Pool::<Plain>::party(&crs, &key, &request, &task, 0, &[1; 64]).is_err());
}

/// All three together: a key on groups, a pool of squares and the tossed proof, on the lattice engine.
#[test]
fn a_tossed_run_on_a_pool_of_squares() {
    let (row, set, seeds) = (common::SMALL, [0, 1, 2, 3, 4, 5, 6], Seeds::Fixed("glaze-groups/joins"));
    let stores = common::dealt(&common::class_in(Form::TOSSED, &[row], &[127]), seeds);
    let (group, keys) = (Arc::new(common::group(stores[0].record(), row)), common::keys(&stores, row, &set));
    let (request, mut crs, mut meter) =
        (Request::of(&group, &set, 8, Family::Tree), Crs::new(), Meter::new(7));
    request.expand(&mut crs).expect("within the caps");
    meter.begin(Phase::Offline);
    let made = common::pool::session::<Lattice>(&mut meter, &crs, &keys, &request, seeds, 0);
    let (ready, pool) = made.expect("a pool");
    let mut signers = run::signers(&group, keys, ready);
    let sig = run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", seeds, &mut Counts::default());
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig.expect("signed"));
}

/// The program for the nonce in glaze-joined gives that of glaze on rests of these keys too.
#[test]
fn the_nonce_is_glazes() {
    let rounder = glaze_joined::nonce::Rounder::new();
    for (row, t) in [(common::SMALL, 7), (149, 17)] {
        let stores = stores(&[row]);
        let (group, set) = (common::group(stores[0].record(), row), (0..t).collect::<Vec<_>>());
        let key = stores[0].drawn().expect("a table").key(row, &set).expect("a key");
        let (s, p, cell) = (&group.samplers, &group.public, group.follows.score.cell);
        let (mut d, mut e) = (Draw::new("glaze/test", &[&[row]]), Draw::new("glaze/test", &[&[row]]));
        for n in 0..12 {
            let mut g = glaze::normal::vector_wide(&mut d, 256);
            assert!(g == glaze::normal::vector_wide(&mut e, 256));
            let ours = glaze_joined::nonce::build(&mut d, s, &rounder, p, cell, &key.tested, &g);
            g[0] += (n as i128 / 11) << 80;
            let theirs = glaze::nonce::build(&mut e, s, p, &key.tested, &g);
            assert_eq!(ours.y == theirs.y && ours.cells == theirs.cells, n < 11, "{row} {n}");
        }
    }
}
