//! Each refusal stands beside a like case that passes.
mod common;
use Reading::{Deciding, Plain};
use Rule::{InView, Late};
use Verdict::{Accept, Refuse, Wait};
use common::{SALT, View};
use harness::seed::{Seeds, fixed};
use own_key_timelock::*;

const SEEDS: Seeds = Seeds::Fixed("open");
const LABEL: &[u8] = b"alice/bid";
const M: [u8; 32] = *b"a message of exactly 32 bytes...";

fn start(rule: Rule, n: usize, unkeyed: &[usize]) -> (View, Table, Vec<u8>) {
    let view = View::new(SEEDS, rule, n, 5, unkeyed);
    let table = view.table().unwrap();
    let bytes = seal(&table, LABEL, &M, &fixed("seal", 0));
    (view, table, bytes)
}

/// All sets of size parties out of n.
fn sets(n: usize, size: u32) -> Vec<Vec<usize>> {
    let all = (0u32..1 << n).filter(|s| s.count_ones() == size);
    all.map(|s| (0..n).filter(|j| s >> j & 1 == 1).collect()).collect()
}

fn both(table: &Table, label: &[u8], given: &[Option<[u8; 32]>], bytes: &[u8]) -> [Verdict; 2] {
    [Plain, Deciding].map(|reading| open(table, label, given, bytes, reading))
}

#[test]
fn each_quorum_opens_and_fewer_than_t_slots_do_not() {
    for (rule, n, unkeyed, slots, t) in [
        (InView, 4, &[][..], 4, 3),
        (InView, 7, &[1], 6, 4),
        (InView, 7, &[0, 6], 5, 3),
        (InView, 6, &[2, 3], 4, 3),
        (Late, 4, &[], 3, 2),
        (Late, 6, &[0], 3, 2),
        (Late, 7, &[1], 5, 3),
        (Late, 7, &[0, 6], 5, 3),
    ] {
        let (v, table, bytes) = start(rule, n, unkeyed);
        assert_eq!(
            (table.slots(), table.threshold(), bytes.len()),
            (slots, t, slots * SLOT_BYTES + TAIL_BYTES)
        );
        for set in sets(n, (n - (n - 1) / 3) as u32) {
            assert_eq!(both(&table, LABEL, &v.votes(&table, &set), &bytes), [Accept(M); 2]);
        }
        let keyed: Vec<_> = (0..n).filter(|j| !unkeyed.contains(j)).collect();
        assert_eq!(both(&table, LABEL, &v.votes(&table, &keyed[..t - 1]), &bytes), [Wait; 2]);
        assert_eq!(both(&table, LABEL, &v.votes(&table, &keyed[..t]), &bytes), [Accept(M); 2]);
    }
}

#[test]
fn each_opener_refuses_a_replay() {
    for rule in [InView, Late] {
        let (v, table, bytes) = start(rule, 7, &[]);
        let later = View::new(SEEDS, rule, 7, 6, &[]);
        let mut moved = View::new(SEEDS, rule, 7, 5, &[]);
        moved.announced[4].as_mut().unwrap().digest[0] ^= 1;
        let (later_table, moved_table) = (later.table().unwrap(), moved.table().unwrap());
        for set in sets(7, 5) {
            assert_eq!(both(&table, LABEL, &v.votes(&table, &set), &bytes), [Accept(M); 2]);
            assert_eq!(both(&table, b"bob/bid", &v.votes(&table, &set), &bytes), [Refuse; 2]);
            assert_eq!(both(&later_table, LABEL, &later.votes(&later_table, &set), &bytes), [Refuse; 2]);
            // Party 4 has no valid field under the moved table, so no opener holds its vote.
            if !set.contains(&4) {
                assert_eq!(both(&moved_table, LABEL, &moved.votes(&moved_table, &set), &bytes), [Refuse; 2]);
            }
        }
    }
}

#[test]
fn the_two_rules_share_no_key_where_their_tables_have_one_shape() {
    let (a, b) = (start(InView, 7, &[0, 6]), start(Late, 7, &[0, 6]));
    assert_eq!(both(&a.1, LABEL, &a.0.votes(&a.1, &[1, 2, 3]), &b.2), [Refuse; 2]);
    assert_eq!(both(&b.1, LABEL, &a.0.votes(&a.1, &[1, 2, 3]), &b.2), [Wait; 2]);
    assert_eq!(both(&b.1, LABEL, &b.0.votes(&b.1, &[1, 2, 3]), &b.2), [Accept(M); 2]);
}

#[test]
fn failed_slots_give_a_wait_until_t_good_ones_cannot_be_had() {
    // Five slots at threshold three: a plain reader waits at two failed slots and refuses at three.
    let (v, table, bytes) = start(Late, 7, &[]);
    let mut bad = bytes.clone();
    for slot in 0..3 {
        bad[(slot + 1) * SLOT_BYTES - 1] ^= 1;
    }
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 3, 4]), &bad), [Wait, Refuse]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 2]), &bad), [Refuse; 2]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[3, 4]), &bad), [Wait; 2]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1]), &bytes), [Wait; 2]);
    // With one failed slot, t good ones refuse by sealing again.
    let mut one = bytes.clone();
    one[SLOT_BYTES - 1] ^= 1;
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[1, 2, 3]), &one), [Refuse; 2]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[1, 2, 3]), &bytes), [Accept(M); 2]);
}

#[test]
fn a_copied_slot_fails_in_another_message() {
    let (v, table, bytes) = start(Late, 4, &[]);
    let other = seal(&table, LABEL, &M, &fixed("seal", 1));
    let mut mixed = other.clone();
    mixed[..SLOT_BYTES].copy_from_slice(&bytes[..SLOT_BYTES]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0]), &mixed), [Wait, Refuse]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0]), &other), [Wait; 2]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 2]), &mixed), [Refuse; 2]);
    assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 2]), &other), [Accept(M); 2]);
}

#[test]
fn a_field_must_meet_digest_and_key_or_be_zero() {
    let (mut v, table, bytes) = start(Late, 4, &[]);
    let mut false_release = v.releases[0];
    false_release[31] ^= 1;
    assert!(table.check_field(0, &v.releases[0]) && !table.check_field(0, &false_release));
    assert!(!table.check_field(0, &[0; 32]) && !table.check_field(1, &v.releases[0]));
    assert!(table.check_field(3, &[0; 32]) && !table.check_field(3, &v.releases[3]));
    assert!(table.field(3, &v.releases[3]) == Some([0; 32]) && !table.check_field(4, &[0; 32]));
    // A signer shows no release that fails its own check, such as that of the next view.
    let next = View::new(SEEDS, Late, 4, 6, &[]);
    assert_eq!(table.field(0, &v.releases[0]), Some(v.releases[0]));
    assert_eq!((table.field(0, &next.releases[0]), table.field(4, &[0; 32])), (None, None));
    let given = [Some(false_release), Some(v.releases[1])];
    assert_eq!(both(&table, LABEL, &given, &bytes), [Wait; 2]);
    assert_eq!(both(&table, LABEL, &[Some(v.releases[0]), given[1]], &bytes), [Accept(M); 2]);
    // A key made under another salt, or a digest of another release, leaves the party with no valid field.
    let (cx, honest) = (v.epoch.context(5), v.announced[0].unwrap());
    v.announced[0] = Some(Entry { key: key_of(&cx, &[0; 32], 0, &v.releases[0]), ..honest });
    assert!(!v.table().unwrap().check_field(0, &v.releases[0]));
    v.announced[0] = Some(Entry { digest: digest_of(&cx, 0, &false_release), ..honest });
    assert!(!v.table().unwrap().check_field(0, &v.releases[0]));
}

#[test]
fn too_few_keys_give_no_table() {
    for rule in [InView, Late] {
        assert!(View::new(SEEDS, rule, 7, 5, &[0, 1]).table().is_some());
        assert!(View::new(SEEDS, rule, 7, 5, &[0, 1, 2]).table().is_none());
        let mut v = View::new(SEEDS, rule, 7, 5, &[0, 1]);
        v.announced[2].as_mut().unwrap().key[..2].fill(0xff);
        assert!(v.table().is_none(), "a key that fails the check of FIPS 203 does not count");
        let mut cut = View::new(SEEDS, rule, 10, 5, &[]);
        assert!(cut.table().is_some());
        cut.announced.truncate(9);
        assert!(cut.table().is_none(), "the list has a place for each party");
        assert!(View::new(SEEDS, rule, 3, 5, &[]).table().is_none());
        assert!(View::new(SEEDS, rule, 129, 5, &[]).table().is_none());
        let v = View::new(SEEDS, rule, 128, 5, &[]);
        let table = v.table().unwrap();
        let (bytes, last): (_, Vec<_>) = (seal(&table, LABEL, &M, &[0; 64]), (42..128).collect());
        assert_eq!(open(&table, LABEL, &v.votes(&table, &last), &bytes, Plain), Accept(M));
    }
}

#[test]
fn malformed_bytes_are_refused_with_no_release() {
    let (_, table, bytes) = start(Late, 4, &[]);
    assert_eq!(both(&table, LABEL, &[], &bytes), [Wait; 2]);
    for len in [0, bytes.len() - 1] {
        assert_eq!(both(&table, LABEL, &[], &bytes[..len]), [Refuse; 2]);
    }
    assert_eq!(both(&table, LABEL, &[], &[&bytes[..], &[0]].concat()), [Refuse; 2]);
    for (at, byte) in [(1, 0x0f), (31, 0x10)] {
        let mut bad = bytes.clone();
        bad[2 * SLOT_BYTES + KEM_BYTES + at] |= byte;
        assert_eq!(both(&table, LABEL, &[], &bad), [Refuse; 2]);
    }
}

#[test]
fn sampled_flipped_bits_are_not_accepted() {
    for rule in [InView, Late] {
        let (v, table, bytes) = start(rule, 4, &[]);
        assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 2]), &bytes), [Accept(M); 2]);
        let edges = [KEM_BYTES, SLOT_BYTES - 1, bytes.len() - TAIL_BYTES, bytes.len() - 1];
        for at in (0..bytes.len()).step_by(211).chain(edges) {
            let mut bad = bytes.clone();
            bad[at] ^= 1 << (at % 8);
            for set in sets(4, 3) {
                let verdicts = both(&table, LABEL, &v.votes(&table, &set), &bad);
                assert!(!matches!(verdicts[0], Accept(_)) && verdicts[1] == Refuse);
            }
        }
    }
}

#[test]
fn repeated_bytes_give_unrelated_secrets() {
    let (_, table, bytes) = start(Late, 4, &[]);
    assert_eq!(bytes, seal(&table, LABEL, &M, &fixed("seal", 0)));
    let other = seal(&table, LABEL, &[0; 32], &fixed("seal", 0));
    assert_ne!(bytes[bytes.len() - 64..], other[other.len() - 64..]);
}

#[test]
fn batches_bind_each_part_and_have_one_item_per_view() {
    let e = View::new(SEEDS, Late, 4, 5, &[]).epoch;
    let (keys, digests) = ([1; 2 * KEM_BYTES], [1; 64]);
    let base = e.batch(0, &[5, 6], Some(SALT), &keys);
    assert!(base.is_some() && base == e.batch(0, &[5, 6], Some(SALT), &keys));
    let others = [
        Epoch { number: 3, ..e }.batch(0, &[5, 6], Some(SALT), &keys),
        Epoch { rule: InView, ..e }.batch(0, &[5, 6], Some(SALT), &keys),
        Epoch { chain: [0; 32], ..e }.batch(0, &[5, 6], Some(SALT), &keys),
        Epoch { committee: [0; 64], ..e }.batch(0, &[5, 6], Some(SALT), &keys),
        Epoch { n: 5, ..e }.batch(0, &[5, 6], Some(SALT), &keys),
        e.batch(1, &[5, 6], Some(SALT), &keys),
        e.batch(0, &[5, 7], Some(SALT), &keys),
        e.batch(0, &[4, 6], Some(SALT), &keys),
        e.batch(0, &[5, 6], Some([0; 32]), &keys),
        e.batch(0, &[5, 6], Some(SALT), &[2; 2 * KEM_BYTES]),
        e.batch(0, &[5, 6], None, &digests),
    ];
    assert!(others.iter().all(|b| b.is_some() && *b != base));
    for views in [&[6, 5][..], &[5, 5], &[5], &[5, 6, 7], &[]] {
        assert!(
            e.batch(0, views, None, &digests).is_none() && e.batch(0, views, Some(SALT), &keys).is_none()
        );
    }
    assert!(e.batch(0, &[5, 6], None, &digests[1..]).is_none() && e.batch(0, &[], None, &[]).is_none());
    assert!(e.batch(0, &[5, 6], None, &[1; 65]).is_none() && e.batch(0, &[5, 6], None, &keys).is_none());
}

#[test]
fn each_vote_carries_the_view_that_its_rule_names() {
    use Vote::{Finalize, Notarize, Nullify};
    assert_eq!([Notarize, Nullify, Finalize].map(|v| carried(InView, v, 7)), [Some(7); 3]);
    assert_eq!([Notarize, Nullify, Finalize].map(|v| carried(Late, v, 7)), [Some(6), Some(6), Some(7)]);
    assert_eq!([Notarize, Nullify, Finalize].map(|v| carried(Late, v, 2)), [Some(1), Some(1), Some(2)]);
    assert_eq!([Notarize, Nullify, Finalize].map(|v| carried(Late, v, 1)), [None, None, Some(1)]);
}

#[test]
fn one_honest_release_beside_f_corrupt_ones_opens_at_the_lowest_threshold() {
    for (rule, unkeyed) in [(Late, &[][..]), (InView, &[5, 6])] {
        let (v, table, bytes) = start(rule, 7, unkeyed);
        assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1]), &bytes), [Wait; 2]);
        assert_eq!(both(&table, LABEL, &v.votes(&table, &[0, 1, 2]), &bytes), [Accept(M); 2]);
    }
}
