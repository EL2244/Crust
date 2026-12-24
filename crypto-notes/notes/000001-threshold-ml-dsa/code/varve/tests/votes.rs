//! Fields, openings, tables, paths and proofs beside false input.
mod common;
use common::*;
use harness::seed::Seeds;
use varve::ext::SIGNATURE;
use varve::session::proved;
use varve::table::KEY;
use varve::{Abort, HashedHead, Identity, lab, log};
use varve::{Done, Head, Plan, Row, Setup, Step, Table, Voter, certified, named, padded, unpadded};

/// Seven parties, of which 6 and 7 were late.
fn prepared() -> (World, Done) {
    let world = small(7);
    let done = run(&world, &[6, 7], &mut Calm).swap_remove(0).unwrap();
    (world, done)
}

#[test]
fn a_key_fits_at_its_own_address_alone() {
    let (world, Done { table, .. }) = prepared();
    let check = |row: usize, j: u16, field: &[u8]| {
        table.rows[row - 1].check(&world.setup, &table.head, row as u64, j, field)
    };
    for j in 1..=7 {
        for row in 1..=5 {
            let field = field_of(&world, &table, j, row).unwrap();
            assert_eq!(field.len(), if j < 6 { KEY } else { 16 + 3 * KEY });
            assert_eq!(check(row, j, &field).unwrap().len(), world.setup.plan.pad_len(row));
            assert!((1..=5).all(|other| check(other, j, &field).is_some() == (other == row)));
            assert!((0..=8).all(|other| check(row, other, &field).is_some() == (other == j)));
            for at in 0..field.len() {
                let mut other = field.clone();
                other[at] ^= 1 << (at % 8);
                assert!(check(row, j, &other).is_none());
                assert!(check(row, j, &field[..at]).is_none());
            }
            assert!(check(row, j, &[&field[..], &[0]].concat()).is_none());
        }
    }
}

#[test]
fn a_tag_is_tested_in_each_place() {
    let (world, Done { table, .. }) = prepared();
    let (setup, field) = (&world.setup, field_of(&world, &table, 1, 2).unwrap());
    let values = varve::field::unpack(&table.rows[1].to_bytes(), table.head.leaf_len(setup, 2)).unwrap();
    for at in 0..22 {
        let mut other = values.clone();
        other[at] = varve::field::add(other[at], 1);
        let row = lab::row(setup, &table.head, 2, other).unwrap();
        assert_eq!(row.check(setup, &table.head, 2, 1, &field).is_some(), at == 21);
    }
    // The last value of the coin meets the last value of a long pad.
    let mut head = table.head.clone();
    head.coin[245] = varve::field::add(head.coin[245], 1);
    let under = |u: usize| {
        let leaf = varve::field::unpack(&table.rows[u - 1].to_bytes(), head.leaf_len(setup, u));
        lab::row(setup, &head, u, leaf.unwrap()).unwrap()
    };
    assert!(under(2).check(setup, &head, 2, 1, &field).is_none());
    assert!(under(1).check(setup, &head, 1, 1, &field_of(&world, &table, 1, 1).unwrap()).is_some());
}

#[test]
fn a_missing_party_needs_keys_of_f_plus_one_listed_helpers() {
    let world = small(10);
    let done = run(&world, &[10], &mut Calm).swap_remove(0).unwrap();
    let check = |field: &[u8]| done.table.rows[0].check(&world.setup, &done.table.head, 1, 10, field);
    let field = field_of(&world, &done.table, 10, 1).unwrap();
    assert!(check(&field).is_some());
    let (set, keys) = field.split_at(16);
    let swapped = [set, &keys[KEY..2 * KEY], &keys[..KEY], &keys[2 * KEY..]].concat();
    let twice = [set, &keys[..KEY], &keys[..KEY], &keys[2 * KEY..]].concat();
    assert!(check(&swapped).is_none() && check(&twice).is_none());
    for (low, high) in [(0b0111, 0), (0b1_1111, 0), (0b1000_0111, 0), (0b0111, 0b100)] {
        let mut other = field.clone();
        (other[0], other[1]) = (low, high);
        assert!(check(&other).is_none());
    }
    let short = [&[0b0111][..], &set[1..], &keys[..3 * KEY]].concat();
    assert!(check(&short).is_none(), "f keys");
    assert!(check(&keys[..KEY]).is_none());
}

#[test]
fn an_opening_takes_exactly_t_distinct_voters() {
    let (world, Done { table, .. }) = prepared();
    let open = |voters: &[u16]| {
        let fields: Vec<_> = voters.iter().map(|&j| field_of(&world, &table, j, 1).unwrap()).collect();
        table.rows[0].open(&world.setup, &table.head, 1, voters, &fields)
    };
    assert!(open(&[1, 2, 3, 6, 7]).is_some());
    for voters in [&[1, 2, 3, 6][..], &[1, 2, 3, 4, 6, 7], &[1, 2, 3, 6, 6], &[2, 1, 3, 6, 7], &[]] {
        assert!(open(voters).is_none());
    }
    let mut fields: Vec<_> = (1..=5).map(|j| field_of(&world, &table, j, 1).unwrap()).collect();
    let with =
        |fields: &[Vec<u8>]| table.rows[0].open(&world.setup, &table.head, 1, &[1, 2, 3, 4, 5], fields);
    assert!(with(&fields).is_some() && with(&fields[..4]).is_none());
    assert!(table.rows[0].open(&world.setup, &table.head, 1, &[1, 2, 3, 4], &fields).is_none());
    fields[4][0] ^= 1;
    assert!(with(&fields).is_none());
}

#[test]
fn seeds_follow_the_run_the_view_and_the_head_of_the_value() {
    let (world, Done { table, .. }) = prepared();
    let fields: Vec<_> = (1..=5).map(|j| field_of(&world, &table, j, 2).unwrap()).collect();
    let (seed, value) =
        table.rows[1].open_seed(&world.setup, &table.head, 2, &[1, 2, 3, 4, 5], &fields).unwrap();
    let hashed = |run: &[u8; 48], view| varve::hash::seed(run, view, &varve::open::packed(&value[..21]));
    assert!(value.len() == 226 && seed == hashed(&table.head.run, 2));
    let run = &table.head.run;
    let near = [hashed(&[1; 48], 2), hashed(run, 3), hashed(run, 2 + (1 << 32))];
    assert!(near.iter().all(|other| *other != seed));
}

#[test]
fn tables_and_paths_are_read_under_their_root() {
    let (world, Done { table, .. }) = prepared();
    let (setup, root, bytes) = (&world.setup, table.root(), table.to_bytes());
    assert_eq!(Table::from_bytes(setup, &root, &bytes).unwrap().to_bytes(), bytes);
    assert!(Table::from_bytes(setup, &[0; 48], &bytes).is_none());
    assert!(Table::from_bytes(setup, &root, &[&bytes[..], &[0]].concat()).is_none());
    for at in (0..600).chain((600..bytes.len()).step_by(61)).chain([bytes.len() - 1]) {
        let mut other = bytes.clone();
        other[at] ^= 1 << (at % 8);
        assert!(Table::from_bytes(setup, &root, &other).is_none());
        assert!(Table::from_bytes(setup, &root, &bytes[..at]).is_none());
    }
    let head = Head::from_bytes(setup, &table.head.to_bytes()).unwrap();
    assert!([0, 6, 9, usize::MAX].iter().all(|&u| table.path(u).is_empty()));
    for u in 1..=5 {
        let (leaf, path) = (table.rows[u - 1].to_bytes(), table.path(u));
        let read =
            |head: &Head, u, leaf: &[u8], path: &[_]| Row::from_path(setup, &root, head, u, leaf, path);
        assert!((0..=6).all(|other| read(&head, other, &leaf, &path).is_some() == (other == u)));
        let (mut other_leaf, mut other_path, mut other_head) = (leaf.clone(), path.clone(), head.clone());
        bump(&mut other_leaf, 0);
        other_path[2][0] ^= 1;
        other_head.capsules[0] ^= 1;
        assert!(read(&head, u, &other_leaf, &path).is_none() && read(&head, u, &leaf[1..], &path).is_none());
        assert!(read(&head, u, &leaf, &other_path).is_none() && read(&other_head, u, &leaf, &path).is_none());
    }
}

#[test]
fn a_head_names_t_dealers_and_2f_plus_one_helpers() {
    let (world, Done { table, .. }) = prepared();
    let read = |dealers: u8, helpers: u8| {
        let mut bytes = table.head.to_bytes();
        (bytes[96], bytes[112]) = (dealers, helpers);
        Head::from_bytes(&world.setup, &bytes).is_some()
    };
    assert!(read(0b1_1111, 0b1_1111) && read(0b111_1111, 0));
    assert!(!read(0b1111, 0b1_1111) && !read(0b1_1111, 0b1111) && !read(0b1_1111, 0b11_1111));
    assert!(!read(0b111_1111, 0b1_1111) && !read(0b1001_1111, 0b1_1111) && !read(0b1_1111, 0b1000_1111));
}

#[test]
fn a_table_of_another_epoch_is_refused() {
    let (world, Done { table, proof, .. }) = prepared();
    let later = Setup::new(&[1; 32], world.setup.plan, &world.listings).unwrap();
    let (root, leaf, path) = (table.root(), table.rows[0].to_bytes(), table.path(1));
    for (setup, passes) in [(&world.setup, true), (&later, false)] {
        assert_eq!(Head::from_bytes(setup, &table.head.to_bytes()).is_some(), passes);
        assert_eq!(varve::Table::from_bytes(setup, &root, &table.to_bytes()).is_some(), passes);
        assert_eq!(varve::Row::from_path(setup, &root, &table.head, 1, &leaf, &path).is_some(), passes);
        assert_eq!(certified(setup, &root, &proof), passes);
    }
}

#[test]
fn a_view_opens_on_its_own_row_alone() {
    let (world, Done { table, .. }) = prepared();
    let (setup, voters) = (&world.setup, [1, 2, 3, 6, 7]);
    for view in 0..8 {
        for row in &table.rows {
            let fields: Vec<_> =
                voters.iter().map(|&j| field_of(&world, &table, j, row.u).unwrap()).collect();
            let opened = row.open_seed(setup, &table.head, view, &voters, &fields);
            let reads = table.place_of(setup, view) == Some(row.u - 1);
            assert_eq!(opened.is_some(), reads);
            assert_eq!(row.check(setup, &table.head, view, 1, &fields[0]).is_some(), reads);
            let voter = lab::voter(world.of(1), 1, &table.head, &table.capsules).unwrap();
            assert_eq!(voter.field(setup, &table.head, row, view).is_some(), reads);
        }
    }
    assert_eq!(
        (table.place_of(setup, 0), table.place_of(setup, 3), table.place_of(setup, 6)),
        (None, Some(2), None)
    );
}

#[test]
fn padding_is_zero_and_has_one_size() {
    let (world, Done { table, .. }) = prepared();
    for j in [1, 7] {
        let field = field_of(&world, &table, j, 1).unwrap();
        let long = padded(&world.setup, &field);
        let read = |bytes: &[u8]| unpadded(&world.setup, &table.head, j, bytes);
        assert_eq!((long.len(), read(&long)), (16 + 3 * KEY, Some(field)));
        assert!(
            read(&long[1..]).is_none() && read(&[&long[..], &[0]].concat()).is_none() && read(&[]).is_none()
        );
    }
    let mut long = padded(&world.setup, &field_of(&world, &table, 1, 1).unwrap());
    *long.last_mut().unwrap() = 1;
    assert!(unpadded(&world.setup, &table.head, 1, &long).is_none());
}

#[test]
fn a_party_does_not_sign_under_the_contexts_of_the_protocols() {
    let world = small(4);
    assert!(world.of(1).sign(b"varve-seed/post", b"", &[0; 32]).is_none());
    assert!(world.of(1).sign(b"varve", b"", &[0; 32]).is_some());
}

#[test]
fn a_voter_reads_the_capsules_under_the_head() {
    let (world, Done { table, .. }) = prepared();
    let voter = |capsules: &[u8]| lab::voter(world.of(7), 7, &table.head, capsules).is_some();
    let mut other = table.capsules.clone();
    other[0] ^= 1;
    assert!(voter(&table.capsules) && !voter(&other) && !voter(&table.capsules[1..]));
    let stranger = lab::voter(world.of(6), 7, &table.head, &table.capsules).unwrap();
    assert!(stranger.field(&world.setup, &table.head, &table.rows[0], 1).is_none());
}

#[test]
fn a_root_needs_t_distinct_signatures() {
    let (world, Done { table, proof, .. }) = prepared();
    let (setup, root, each) = (&world.setup, table.root(), 1 + SIGNATURE);
    assert!(certified(setup, &root, &proof));
    assert!(!certified(setup, &[0; 48], &proof) && !proved(setup, Step::Echo as u8, &root, &proof));
    assert!(!certified(setup, &root, &proof[each..]) && !certified(setup, &root, &proof[1..]));
    assert!(!certified(setup, &root, &[&proof[..], &proof[..each]].concat()));
    assert!(!certified(setup, &root, &[&proof[..each], &proof[..4 * each]].concat()), "a signer twice");
    for at in [0, 1, 4 * each, 5 * each - 70] {
        let mut other = proof.clone();
        other[at] ^= 8;
        assert!(!certified(setup, &root, &other));
    }
    let elsewhere = Setup::new(&[9; 32], setup.plan, &world.listings).unwrap();
    assert!(!certified(&elsewhere, &root, &proof));
}

#[test]
fn a_finalization_names_what_t_sign() {
    let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
    assert_eq!(named(&small(4).setup, &[b, b, a, a, a]), Some(a));
    assert_eq!(named(&small(4).setup, &[b, b, a, a, c]), None);
    assert_eq!(named(&small(4).setup, &[]), None);
}

#[test]
fn a_finalization_on_zeros_names_no_seed() {
    let (none, mut seed) = ([0; 32], [0; 32]);
    assert_eq!(named(&small(4).setup, &[none; 4]), None);
    for at in [0, 31] {
        seed[at] = 1;
        assert_eq!(named(&small(4).setup, &[none, seed, seed, seed]), Some(seed));
        seed[at] = 0;
    }
}

#[test]
fn a_setup_refuses_bad_plans_and_keys() {
    let world = World::new(5, Plan::plain(1), Seeds::Fixed("test"));
    let new = |plan: Plan, listings: &[_]| Setup::new(&[0; 32], plan, listings).map(|s| s.sid);
    let plan = Plan { views: 9, spare: 960, first: 3, every: 3, count: 3, timely: false };
    let sid = new(plan, &world.listings).unwrap();
    let refused = [
        Plan { views: 8, ..plan },
        Plan { views: (1 << 20) + 1, ..plan },
        Plan { spare: 961, ..plan },
        Plan { first: 0, ..plan },
        Plan { every: 0, ..plan },
        Plan { count: usize::MAX, ..plan },
        Plan { every: usize::MAX, ..plan },
        Plan::plain(0),
    ];
    assert!(refused.iter().all(|&p| new(p, &world.listings).is_none()));
    let near = [
        Plan { views: 10, ..plan },
        Plan { spare: 0, ..plan },
        Plan { first: 2, ..plan },
        Plan { every: 2, ..plan },
        Plan { count: 2, ..plan },
        Plan { timely: true, ..plan },
    ];
    assert!(near.iter().all(|&p| new(p, &world.listings).unwrap() != sid));
    assert!(new(plan, &world.listings[..4]).is_some() && new(plan, &world.listings[..3]).is_none());
    let edits: [fn(&mut [varve::Listing]); 3] =
        [|l| l[4].encapsulation[..2].fill(0xff), |l| l[4].encapsulation.push(0), |l| l[4].verifying.push(0)];
    for edit in edits {
        let mut listings = world.listings.clone();
        edit(&mut listings);
        assert!(new(plan, &listings).is_none());
    }
    let mut copied = world.listings.clone();
    copied[4] = copied[0].clone();
    assert!(new(plan, &copied).is_some(), "a copied listing does not stop the session");
    let mut swapped = world.listings.clone();
    swapped.swap(0, 1);
    assert_ne!(new(plan, &swapped).unwrap(), sid);
}

/// T corrupt members of another committee can fix a table that names the run of this one. An honest member of both
/// would show there its fields of this run, so a voter tests the run against its join list.
#[test]
fn a_table_of_another_committee_cannot_name_this_run() {
    let world = small(7);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let (setup, joins) = (&world.setup, world.lists.lock().unwrap()[0].clone());
    let other = Setup::new(&[7; 32], setup.plan, &world.listings[..4]).unwrap();
    let mut head = table.head.clone();
    (head.sid, head.dealers) = (other.sid, vec![1, 2, 3, 4]);
    let head = Head::from_bytes(&other, &head.to_bytes()).unwrap();
    let row = lab::row(&other, &head, 1, vec![0; head.leaf_len(&other, 1)]).unwrap();
    // The control: with no test of the run, the field passes on the true table.
    let field = lab::voter(world.of(4), 4, &head, &table.capsules).unwrap().field(&other, &head, &row, 1);
    assert!(table.rows[0].check(setup, &table.head, 1, 4, &field.unwrap()).is_some());
    assert!(Voter::on(&other, world.of(4), 4, &head, &table.capsules, &joins).is_none());
    assert!(Voter::on(setup, world.of(4), 4, &table.head, &table.capsules, &joins).is_some());
    assert!(Voter::on(setup, world.of(4), 4, &table.head, &table.capsules, &joins[1..]).is_none());
    // A voter of this run gives no field under the other head.
    assert!(world.voter(4, &table).unwrap().field(&other, &head, &row, 1).is_none());
    // Nor under a head of its own session with another run, on a row of that head, which a voter of that run reads.
    let mut moved = table.head.clone();
    moved.run[0] ^= 1;
    let row = lab::row(setup, &moved, 1, vec![0; moved.leaf_len(setup, 1)]).unwrap();
    let voter = world.voter(4, &table).unwrap();
    assert!(voter.field(setup, &table.head, &table.rows[0], 1).is_some());
    assert!(voter.field(setup, &moved, &row, 1).is_none());
    let voter = lab::voter(world.of(4), 4, &moved, &table.capsules).unwrap();
    assert!(voter.field(setup, &moved, &row, 1).is_some());
}

/// With a true row and a head of its own choice, an outsider could solve for a coin under which its keys fit.
#[test]
fn a_row_serves_its_own_head_alone() {
    let world = small(7);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let (setup, row, voters) = (&world.setup, &table.rows[1], [1, 2, 3, 4, 5]);
    let fields: Vec<_> = voters.iter().map(|&j| field_of(&world, &table, j, 2).unwrap()).collect();
    // The digest of the capsules enters no test of a dealer's key, so only the binding refuses this head.
    let mut head = table.head.clone();
    head.capsules[0] ^= 1;
    assert!(row.check(setup, &head, 2, 1, &fields[0]).is_none());
    assert!(row.open_seed(setup, &head, 2, &voters, &fields).is_none());
    assert!(world.voter(1, &table).unwrap().field(setup, &head, row, 2).is_none());
    assert!(row.open_seed(setup, &table.head, 2, &voters, &fields).is_some());
    // With one dealer fewer, the public fields of five voters would open a false seed.
    let mut fewer = table.head.clone();
    (fewer.dealers, fewer.missing, fewer.helpers) = (vec![1, 2, 3, 4, 5, 6], vec![7], vec![1, 2, 3]);
    assert!(row.check(setup, &fewer, 2, 1, &fields[0]).is_none());
    // A head that was hashed before gets the same verdicts, also under another setup and for another view.
    let (own, other) = (HashedHead::new(table.head.clone()), HashedHead::new(head));
    let later = Setup::new(&[1; 32], setup.plan, &world.listings).unwrap();
    let check = |setup, hashed, view| row.check_hashed(setup, hashed, view, 1, &fields[0]);
    assert_eq!(check(setup, &own, 2), row.check(setup, &table.head, 2, 1, &fields[0]));
    assert!(check(setup, &own, 2).is_some() && check(setup, &other, 2).is_none());
    assert!(check(&later, &own, 2).is_none() && check(setup, &own, 3).is_none());
    assert!(row.check_hashed(setup, &own, 2, 2, &fields[0]).is_none());
}

/// A corrupt party can list the signature key of another beside an ML-KEM key of its own.
#[test]
fn members_and_voters_stand_only_where_both_of_their_keys_are_listed() {
    let mut world = small(4);
    world.listings[0].verifying = world.listings[3].verifying.clone();
    world.setup = Setup::new(&[0; 32], world.setup.plan, &world.listings).unwrap();
    let table = run(&world, &[], &mut Calm).swap_remove(3).unwrap().table;
    let (setup, joins) = (&world.setup, world.lists.lock().unwrap()[0].clone());
    let stands = |setup: &Setup, me: &Identity, j: u16| {
        let member = varve::Member::at(setup, me, j, &[1; 32]).is_some();
        (member, Voter::on(setup, me, j, &table.head, &table.capsules, &joins).is_some())
    };
    assert_eq!(stands(setup, world.of(4), 4), (true, true));
    assert!([0, 1, 2, 5].iter().all(|&j| stands(setup, world.of(4), j) == (false, false)));
    assert_eq!(stands(setup, world.of(1), 1), (false, false));
    // A voter takes only the setup of the head.
    let later = Setup::new(&[1; 32], setup.plan, &world.listings).unwrap();
    assert_eq!(stands(&later, world.of(4), 4), (true, false));
}

/// A list from a later reading of the log would give no run, and no voter would accept the root.
#[test]
fn a_member_hands_out_the_join_list_of_its_run() {
    let world = small(4);
    let (setup, me) = (&world.setup, world.of(1));
    let new = |j: u16| varve::Member::at(setup, world.of(j), j, &[1; 32]).unwrap();
    let mut joins: Vec<_> = (1..=4).map(|j| new(j).round(setup, world.of(j), &[]).unwrap()).collect();
    let late = log::deliver(&joins, 1);
    joins[3].clear();
    let mut member = new(1);
    member.round(setup, me, &[]).unwrap();
    assert!(member.joins().is_none());
    member.round(setup, me, &log::deliver(&joins, 1)).unwrap();
    let list = member.joins().unwrap().to_vec();
    assert_eq!(list.chunks(6753).map(|e| (e[0], e.len())).collect::<Vec<_>>(), [1, 2, 3].map(|j| (j, 6753)));
    // The join of party 4 comes with the next delivery, and the list stays.
    member.round(setup, me, &late).unwrap();
    assert_eq!(member.joins().unwrap(), list);
}

/// Under another committee's setup a member would seal its points to that committee's keys.
#[test]
fn a_member_refuses_another_setup() {
    let world = small(4);
    let other = Setup::new(&[1; 32], world.setup.plan, &world.listings).unwrap();
    let new = |j: u16| varve::Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let (mut members, mut posts) = ((1..=4).map(new).collect::<Vec<_>>(), Vec::new());
    while members[0].posted().0 != Some(Step::Show) {
        assert_eq!(members[0].round(&other, world.of(1), &log::deliver(&posts, 1)).err(), Some(Abort::Order));
        let stranger = members[0].round(&world.setup, world.of(2), &log::deliver(&posts, 1));
        assert_eq!(stranger.err(), Some(Abort::Order));
        let next = |(j, m): (u16, &mut varve::Member)| {
            m.round(&world.setup, world.of(j), &log::deliver(&posts, j)).unwrap()
        };
        posts = (1..).zip(&mut members).map(next).collect();
    }
    let shown = log::deliver(&posts, 1);
    assert_eq!(members[0].finish(&other, &shown).err(), Some(Abort::Order));
    assert!(members[0].finish(&world.setup, &shown).is_ok());
}
