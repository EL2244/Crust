//! Edges that no test of a whole run shows.
mod common;
use common::*;
use varve::decode::agree;
use varve::open::{Points, columns, spread};
use varve::{Head, Setup, Table, field, hash, tree};

#[test]
fn a_tree_is_filled_to_the_least_power_of_two() {
    let leaves: Vec<_> = (1..=9).map(|i| [i; 48]).collect();
    for count in 1..=9usize {
        let nodes = tree::build(&leaves[..count]);
        assert_eq!(nodes.len(), 2 * count.next_power_of_two());
        assert_eq!(1 << tree::path(&nodes, 0).len(), count.next_power_of_two());
    }
    assert_eq!(tree::build(&leaves[..1])[1], leaves[0]);
    assert_eq!(tree::build(&leaves[..2])[1], hash::node(&leaves[0], &leaves[1]));
    assert_eq!(tree::climb(2, 1, leaves[1], &leaves[..1]), Some(hash::node(&leaves[0], &leaves[1])));
}

#[test]
fn an_opened_list_has_its_own_length() {
    let xs = vec![1, 2, 3, 4];
    for len in [5, 6] {
        let (list, width) = (Rng(len as u64).values(len), columns(1, len));
        let rows = spread(4, 1, &xs, &list).iter().map(|part| field::unpack(part, width).unwrap()).collect();
        assert_eq!(Points { xs: xs.clone(), rows, len: width }.list(1, len), Some(list));
    }
}

#[test]
fn decoding_refuses_a_repeated_point() {
    let decode = |xs: &[u16]| agree(1, 3, xs, &vec![vec![0]; xs.len()], 1);
    assert_eq!(decode(&[1, 2, 3]), Some(vec![0, 1, 2]));
    for xs in [[1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 1, 1]] {
        assert_eq!(decode(&xs), None, "{xs:?}");
    }
}

#[test]
fn decoding_refuses_rows_of_another_form() {
    let (xs, p) = ([1, 2, 3], field::P as u16);
    let rows = |values: [&[u16]; 3]| values.map(<[u16]>::to_vec);
    let whole = rows([&[5, 0], &[5, 0], &[5, 0]]);
    assert!(agree(1, 3, &xs, &whole, 2).is_some() && agree(1, 3, &xs, &whole, 1).is_some());
    assert!(agree(1, 3, &xs, &whole, 3).is_none());
    assert!(agree(1, 2, &xs, &whole[..2], 2).is_none() && agree(1, 2, &xs[..2], &whole, 2).is_none());
    for at in 0..3 {
        let mut short = whole.clone();
        short[at].pop();
        assert!(agree(1, 2, &xs, &short, 2).is_none(), "a short row at {at}");
        let mut large = whole.clone();
        large[at][1] = p;
        assert!(agree(1, 2, &xs, &large, 2).is_none(), "a large value at {at}");
        large[at][1] = p - 1;
        assert!(agree(1, 2, &xs[..2], &large[..2], 2).is_some(), "the largest value at {at}");
        for (point, fits) in [(p - 1, true), (p, false), (u16::MAX, false)] {
            let mut far = xs;
            far[at] = point;
            assert_eq!(agree(1, 3, &far, &whole, 2).is_some(), fits, "the point {point} at {at}");
        }
    }
    let points = Points { xs: xs.to_vec(), rows: vec![vec![5, 0], vec![5, 0], vec![5]], len: 2 };
    assert!(points.open(1, 3).is_none() && points.show(1, &[4]).is_none() && points.list(1, 4).is_none());
}

/// A sum of more than 387 products can wrap.
#[test]
fn decoding_takes_degrees_below_387() {
    let xs: Vec<u16> = (1..=388).collect();
    let rows = vec![vec![0]; 388];
    assert!(agree(386, 387, &xs, &rows, 1).is_some() && agree(387, 388, &xs, &rows, 1).is_none());
    let points = Points { xs: (1..=775).collect(), rows: vec![vec![0]; 775], len: 1 };
    assert!(points.show(386, &[0]).is_some() && points.list(386, 1).is_some());
    for f in [387, 3329, usize::MAX / 2, usize::MAX] {
        assert!(points.show(f, &[0]).is_none() && points.list(f, 1).is_none(), "{f}");
    }
}

#[test]
fn vectors_of_two_lengths_are_not_equal() {
    let values = [1, 2, 3];
    assert!(field::equal(&values, &values) && field::equal(&[], &[]));
    assert!(!field::equal(&values[..2], &values) && !field::equal(&[], &values));
    assert!(!field::equal(&values, &values[..2]));
}

#[test]
fn two_differences_do_not_cancel() {
    assert!(!field::equal(&[1, 2, 3], &[0, 3, 3]) && !field::equal(&[1, 2, 3], &[5, 2, 7]));
}

#[test]
fn a_ring_holds_each_party_that_is_named() {
    let keys = &small(4).setup.keys;
    assert!(keys.holds(&[1, 4]) && keys.holds(&[]) && !keys.holds(&[5, 4]) && !keys.holds(&[1, 5]));
}

#[test]
fn a_place_with_no_encapsulation_key_is_not_listed() {
    let world = small(4);
    let keys: Vec<_> = world.listings.iter().map(|listing| listing.encapsulation.clone()).collect();
    let listed = |count: usize| world.of(3).listed(&world.setup.keys, &keys[..count], 3);
    assert!(listed(3) && !listed(2));
}

#[test]
fn a_head_has_one_length() {
    let world = small(4);
    let bytes = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table.head.to_bytes();
    let read = |bytes: &[u8]| Head::from_bytes(&world.setup, bytes).is_some();
    assert!(read(&bytes) && !read(&[&bytes[..], &[0]].concat()));
    assert!((0..bytes.len()).all(|len| !read(&bytes[..len])));
}

#[test]
fn the_shortest_context_of_the_protocols_is_refused() {
    let world = small(4);
    let signs = |context: &[u8]| world.of(1).sign(context, b"", &[0; 32]).is_some();
    assert!(!signs(b"varve-") && signs(b"varve") && signs(b"varve."));
}

#[test]
fn a_committee_has_up_to_128_parties() {
    let world = small(4);
    let listings: Vec<_> = world.listings.iter().cycle().take(129).cloned().collect();
    let parties = |n: usize| Setup::new(&[0; 32], SMALL, &listings[..n]).map(|setup| setup.n);
    assert_eq!((parties(128), parties(129)), (Some(128), None));
}

#[test]
fn a_row_serves_its_own_setup_alone() {
    let world = small(4);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let later = Setup::new(&[1; 32], SMALL, &world.listings).unwrap();
    let key = field_of(&world, &table, 1, 1).unwrap();
    let check = |setup| table.rows[0].check(setup, &table.head, 1, 1, &key).is_some();
    assert!(check(&world.setup) && !check(&later));
}

#[test]
fn a_table_read_from_bytes_serves_its_head() {
    let world = small(4);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let read = Table::from_bytes(&world.setup, &table.root(), &table.to_bytes()).unwrap();
    let check =
        |j| read.rows[0].check(&world.setup, &read.head, 1, j, &field_of(&world, &table, 1, 1).unwrap());
    assert!(check(1).is_some() && check(2).is_none());
}

#[test]
fn a_carry_moves_on_and_is_spent() {
    let world = small(4);
    let mut carry = run(&world, &[], &mut Calm).swap_remove(1).unwrap().carry.unwrap();
    assert_eq!((carry.seed().owner(), carry.batch(), carry.faulty()), (2, 1, &[][..]));
    carry.next(vec![3]);
    assert_eq!((carry.batch(), carry.faulty()), (2, &[3][..]));
    carry.spend();
    assert!(carry.seed().is_spent() && *carry.seed().seed() == [0; 32]);
    let tails = carry.tails().to_vec();
    assert!(!tails.is_empty() && *carry.take_tails() == tails && carry.tails().is_empty());
}
