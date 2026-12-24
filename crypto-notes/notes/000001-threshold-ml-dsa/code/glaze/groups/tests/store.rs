//! Deals, records and stores: what is refused, each beside a call that passes.
#[path = "cases/stores.rs"]
mod cases;
#[allow(dead_code)]
mod common;

use common::SMALL;
use glaze::centred::Passed;
use glaze_groups::class::Class;
use glaze_groups::copies::Source;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Fail, Table};
use glaze_groups::shamir;
use glaze_groups::store::{Body, Refused, Store};
use glaze_joined::keys;
use glaze_joined::wire::prime;
use harness::seed::Seeds;

const SET: [usize; 7] = [0, 2, 3, 5, 6, 8, 9];

fn stores() -> Vec<Store> {
    cases::dealt(SMALL).0
}

#[test]
fn the_scaled_shares_of_any_set_give_the_key() {
    let stores = common::dealt(&common::class(&[SMALL], &[]), Seeds::Fixed("glaze-groups/shares"));
    let total = |keys: &[keys::Key]| -> Vec<u32> {
        let sum = |c: usize| keys.iter().map(|k| k.share[c / 256][c % 256]).sum();
        (0..256 * 7).map(|c| prime::mul(prime::reduce_signed(sum(c)), prime::inverse(12))).collect()
    };
    let (first, other) =
        (common::keys(&stores, SMALL, &[0, 1, 2, 3, 4, 5, 6]), common::keys(&stores, SMALL, &SET));
    assert!(total(&first) == total(&other) && total(&first).iter().all(|&x| (x + 200) % 1_048_573 < 400));
    assert!(first[0].share != other[0].share && first[0].kappa() != other[0].kappa());
    // Control: six shares give values of any size.
    assert!(total(&first[1..]).iter().filter(|&&x| (x + 200) % 1_048_573 < 400).count() < 20);
    // Six shares on their own six points give no short value either, so the degree is six.
    let mut stores = stores;
    let six = |c: usize, s: &mut [Store]| -> u64 {
        let term =
            |x: usize| prime::mul(s[x].body().share[0][c], shamir::weight(&[0, 1, 2, 3, 4, 5], x, 0)) as u64;
        (0..6).map(term).sum::<u64>()
    };
    assert!((0..256).filter(|&c| (six(c, &mut stores) + 200) % 1_048_573 < 400).count() < 5);
    assert!(first[0].pairs[0] == other[0].pairs[0] && first[0].pairs[0] != first[1].pairs[1]);
    assert!(first[0].pairs[2] == first[2].pairs[0] && first[0].share[7..].iter().flatten().all(|&x| x == 0));
}

#[test]
fn a_deal_needs_bytes_and_all_counts() {
    let class = common::class(&[SMALL], &[]);
    let deal = |did: u8, fresh: u8| Deal::new(&class, &[did; 64], &[fresh; 64]);
    assert!(deal(1, 0).is_none());
    let kid = |d: Option<Deal>| d.unwrap().record().kid();
    assert!(
        kid(deal(1, 1)) == kid(deal(1, 1))
            && kid(deal(1, 1)) != kid(deal(2, 1))
            && kid(deal(1, 1)) != kid(deal(1, 2))
    );
    let listed = common::class(&[SMALL], &[127]);
    let public = |c| Deal::new(c, &[1; 64], &[1; 64]).unwrap().record().public().pk;
    assert!(public(&class) != public(&listed));
    let passes = |d: &Deal, depth| -> Vec<rests::Pass> {
        (0..10).flat_map(|i| common::check(&class, &d.table(i).unwrap(), i, depth, 1, 4).unwrap()).collect()
    };
    let (all, deeper) = (passes(&deal(1, 1).unwrap(), 1), passes(&deal(1, 1).unwrap(), 2));
    let finish = |did, p: &[rests::Pass]| deal(did, 1).unwrap().finish(p).is_some();
    assert!(
        finish(1, &all)
            && finish(1, &deeper)
            && !finish(2, &all)
            && !finish(1, &all[1..])
            && !finish(1, &all[..all.len() - 1])
    );
    // A piece twice in place of another of the same count, and a deeper piece in place of one that it does not hold.
    let single: Vec<usize> = (0..28).filter(|&x| deeper[x].count() == 1).collect();
    let mut twice = deeper.clone();
    twice[single[0]] = twice[single[1]];
    let last = (0..7).find(|&x| all[x].count() == 1).unwrap();
    let mixed = |x: usize| [&all[..last], &all[last + 1..], &deeper[x..x + 1]].concat();
    assert!(!finish(1, &twice) && single.iter().all(|&x| !finish(1, &mixed(x))));
    // Passes from a table on other seeds under the names of the deal.
    let bytes = deal(1, 1).unwrap().record().bytes().to_vec();
    let source =
        Source::new(&class, bytes[134..198].try_into().unwrap(), bytes[198..262].try_into().unwrap());
    let seeds =
        glaze_groups::copies::Seeds { own: Box::new([1; 32]), shared: (0..36).map(|x| [x; 32]).collect() };
    let foreign = common::check(&class, &Table::new(&source, 0, &seeds).unwrap(), 0, 1, 1, 4).unwrap();
    let one = |f: &dyn Fn(&mut glaze_groups::copies::Seeds)| {
        let mut s = glaze_groups::copies::Seeds { own: seeds.own.clone(), shared: seeds.shared.clone() };
        f(&mut s);
        rests::covers(&source, 0, &s, &foreign)
    };
    assert!(!one(&|s| s.own[0] = 2) && !one(&|s| s.shared[35][0] = 2));
    let named = |c, a, b| rests::covers(&Source::new(c, &[a; 64], &[b; 64]), 0, &seeds, &foreign);
    let again = Source::new(&class, &[1; 64], &[2; 64]);
    let fresh = common::check(&class, &Table::new(&again, 0, &seeds).unwrap(), 0, 1, 1, 4).unwrap();
    let named2 = |c, a, b| rests::covers(&Source::new(c, &[a; 64], &[b; 64]), 0, &seeds, &fresh);
    let near = class.widened(999);
    assert!(!named(&class, 1, 2) && named2(&class, 1, 2) && !named2(&class, 3, 2) && !named2(&class, 1, 3));
    assert!(!named2(&near, 1, 2));
    assert!(rests::covers(&source, 0, &seeds, &foreign) && !finish(1, &[&foreign, &all[7..]].concat()));
    assert!(deal(1, 1).unwrap().table(10).err() == Some(Fail::Form));
    let one = Deal::new(&listed, &[1; 64], &[1; 64]).unwrap();
    let check = |job| one.table(0).unwrap().check(job);
    assert!(check(rests::Job::Set(127)).is_ok() && check(rests::Job::Set(0b1011_1111)) == Err(Fail::Form));
    assert_eq!(check(rests::Job::From(1 << 7)), Err(Fail::Form));
    assert!((0..10).all(|i| rests::count(&listed, i) == (i < 7) as u64));
    assert_eq!(rests::count(&common::class(&[141, 144], &[]), 0), 735_472);
}

#[test]
fn the_check_refuses_long_and_short_rests() {
    let verdicts = |scale: i64| {
        let (stores, row) = (stores(), glaze_joined::rows::row(SMALL).unwrap());
        let mut rest = common::keys(&stores, SMALL, &SET).remove(0).tested.rest.x.clone();
        rest.iter_mut().flatten().for_each(|x| *x = *x * scale / 10);
        keys::tested(&row, glaze::key::Rest { x: rest, scale: 12 }).is_ok()
    };
    assert!(verdicts(10) && !verdicts(12) && !verdicts(6));
    let fails = |factor: u64| {
        let class = common::class(&[SMALL], &[]).widened(factor);
        let deal = Deal::new(&class, &[1; 64], &[9; 64]).unwrap();
        let table = deal.table(0).unwrap();
        rests::jobs(&class, 0, 3).into_iter().filter(|&j| table.check(j) == Err(Fail::Check)).count()
    };
    assert_eq!([fails(1000), fails(600), fails(1400), fails(400)], [0, 0, 84, 84]);
    let cd = common::class(&[SMALL], &[]).digest();
    assert!(Class::named(&[SMALL], &[], &cd).is_some() && Class::named(&[SMALL], &[], &[0; 64]).is_none());
    let both = rests::jobs(&common::class(&[141, 144], &[]), 3, 1);
    assert!(both.len() == 18 && both[0] == rests::Job::Set((1 << 25) - 1));
    let listed = Deal::new(&common::class(&[141, 144], &[(1 << 17) - 1]), &[1; 64], &[9; 64]).unwrap();
    let table = listed.table(0).unwrap();
    assert!(table.check(rests::Job::Set((1 << 17) - 1)).is_ok());
    assert_eq!(table.check(rests::Job::Set((1 << 25) - 1)), Err(Fail::Form));
}

#[test]
fn records_and_stores_refuse_changed_bytes() {
    cases::changed_bytes(SMALL);
}

#[test]
fn a_store_under_a_true_tag_is_tested_again() {
    cases::true_tag(SMALL, 1);
}

#[test]
fn values_left_at_zero_give_no_store() {
    cases::zeros(SMALL);
}

/// No test but that on zeros sees an own seed that was never set: the check, the digest of the draws and Keys pass on it.
#[test]
fn a_seed_of_zeros_passes_all_other_tests() {
    let mut store = stores().swap_remove(2);
    let bytes = store.record().bytes().to_vec();
    let names = |at: usize| bytes[at..at + 64].try_into().unwrap();
    let source = Source::new(store.record().class(), names(134), names(198));
    let (b, mut drawn) = (store.body(), [0; 64]);
    *b.seeds.own = [0; 32];
    let table = Table::new(&source, 2, &b.seeds).unwrap();
    assert!(common::check(source.class(), &table, 2, 1, 1, 4).is_some() && table.drawn(&mut drawn).is_ok());
    drop(table);
    *b.drawn = drawn;
    store.retag();
    assert!(store.drawn().unwrap().key(SMALL, &SET).is_ok());
    assert!(Store::read(store.record(), 2, &store.write()).err() == Some(Refused::Faulty));
}

#[test]
fn a_record_of_a_run_takes_the_rows_of_its_class() {
    cases::record_of_a_run(SMALL);
}

#[test]
fn a_change_in_memory_is_seen() {
    cases::change_in_memory(SMALL);
}

#[test]
fn keys_serve_listed_rows_and_sets_that_hold_the_party() {
    let stores = stores();
    let drawn = stores[2].drawn().unwrap();
    assert!(drawn.key(SMALL, &SET).is_ok());
    for (row, set) in [
        (201, &SET[..]),
        (147, &SET[..]),
        (SMALL, &SET[..6]),
        (SMALL, &[0, 1, 2, 3, 4, 5, 6, 7]),
        (SMALL, &[0, 1, 3, 4, 5, 6, 7]),
        (SMALL, &[0, 1, 2, 3, 4, 6, 5]),
        (SMALL, &[0, 1, 2, 2, 4, 5, 6]),
        (SMALL, &[0, 1, 2, 3, 4, 5, 10]),
    ] {
        assert!(drawn.key(row, set).err() == Some(Refused::Form), "{row} {set:?}");
    }
    let class = common::class(&[SMALL], &[127]);
    let listed = common::unchecked(Deal::new(&class, &[5; 64], &[6; 64]).unwrap());
    let drawn = listed[2].drawn().unwrap();
    assert!(
        drawn.key(SMALL, &[0, 1, 2, 3, 4, 5, 6]).is_ok()
            && drawn.key(SMALL, &SET).err() == Some(Refused::Form)
    );
}

/// The joined form deals no key for these rows, takes no u_0 there, and does not have them in the bound form.
#[test]
fn the_joined_form_keeps_these_rows_apart() {
    let key = common::keys::Listed::passing(&[223], 3, 4);
    let list = keys::List::new(&[SMALL], &[]).unwrap();
    assert!(keys::entries(&key.list, 223, &key.public(), None, &key.members[0]).is_ok());
    let row = glaze_joined::rows::row(SMALL).unwrap();
    let passes =
        |m: &glaze::dealer::Member| keys::tested(&row, glaze::key::Rest { x: m.rest.clone(), scale: 12 });
    assert!(key.members[0].iter().all(|m| passes(m).is_ok()));
    let mut entry = keys::entries(&key.list, 223, &key.public(), None, &key.members[0]).unwrap().remove(0);
    entry.row = SMALL;
    let name = glaze::session::key_name(&key.public());
    assert!(keys::load(&name, &list, entry).err() == Some(keys::Load::Unlisted));
    assert!(keys::entries(&list, SMALL, &key.public(), None, &key.members[0]).is_err());
    let class = common::class(&[147], &[]);
    let public = || Deal::under(&class, &[5; 64], &[6; 64], [1; 32]).unwrap().record().public();
    let group = |u| {
        let passed = Passed { row: 147, bd: glaze::centred::digest(&[1; 32], common::REDUCED), pd: [0; 64] };
        let tables =
            glaze_joined::install::install(&public(), class.list(), 147, common::REDUCED, Some(passed));
        keys::group(public(), u, tables.unwrap()).is_ok()
    };
    assert!(group(None) && !group(Some(vec![[0; 256]; 15])));
    let bound = glaze_joined::form::Form { kind: glaze_joined::form::BOUND, level: 192 };
    assert!(
        glaze_joined::rows::formed(223, bound).is_some()
            && glaze_joined::rows::formed(SMALL, bound).is_none()
    );
}

#[test]
fn lengths_sizes_and_a_late_failure_of_the_check() {
    let class = common::class(&[SMALL], &[]);
    let deal = Deal::new(&class, &[5; 64], &[6; 64]).unwrap();
    assert_eq!(deal.table(0).unwrap().check(rests::Job::Set(1023)), Err(Fail::Form));
    assert!(
        deal.table(0).unwrap().check(rests::Job::Set(127)) == Err(Fail::Form)
            && rests::count(&class, 10) == 0
    );
    let source = Source::new(&class, &[1; 64], &[2; 64]);
    let seeds = |n| glaze_groups::copies::Seeds { own: Box::new([1; 32]), shared: vec![[2; 32]; n] };
    assert!(Table::new(&source, 0, &seeds(36)).is_ok() && Table::new(&source, 0, &seeds(35)).is_err());
    assert!(Table::new(&source, 10, &seeds(36)).is_err() && rests::jobs(&class, 10, 1).is_empty());
    let store = |i, pairs, shared, share| {
        let (pairs, share) = (vec![[3; 32]; pairs], vec![[1_048_572 + (i == 8) as u32 * 9; 256]; share]);
        let body = Body { pairs, seeds: seeds(shared), share, drawn: Box::new([0; 64]) };
        Store::new(i, deal.record().clone(), body).is_some()
    };
    assert!(store(9, 10, 36, 7) && !store(8, 10, 36, 7) && !store(10, 10, 36, 7) && !store(9, 9, 36, 7));
    assert!(!store(9, 10, 37, 7) && !store(9, 10, 36, 8));
    let root = |group| std::panic::catch_unwind(|| source.root(0, &seeds(36), group, &mut [0; 64])).is_ok();
    assert!(root(0b111) && !root(0b110) && !root(0b1111) && !root(1 << 10 | 1));
    let calls = |z, window, j, n| {
        let mut x = vec![[0; 256]; 15];
        let mut run = || source.copy(0, &seeds(n), z, window, &mut x) && source.sum(0, &seeds(n), j, &mut x);
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(&mut run)).is_ok()
    };
    assert!(
        calls(15, 7, 9, 36) && !calls(1 << 10 | 7, 7, 9, 36) && !calls(31, 7, 9, 36) && !calls(3, 7, 9, 36)
    );
    assert!(!calls(15, 7, 10, 36) && !calls(15, 7, 9, 37));
    let wide = common::class(&[SMALL], &[0b11_0110_1101]).widened(1400);
    let stores = common::unchecked(Deal::new(&wide, &[5; 64], &[6; 64]).unwrap());
    let drawn = stores[2].drawn().unwrap();
    assert!(drawn.key(SMALL, &SET).err() == Some(Refused::Check));
    // The list is tested before a rest is formed.
    assert!(drawn.key(SMALL, &[0, 1, 2, 3, 4, 5, 6]).err() == Some(Refused::Form));
    assert!(drawn.key(140, &SET).err() == Some(Refused::Form));
}
