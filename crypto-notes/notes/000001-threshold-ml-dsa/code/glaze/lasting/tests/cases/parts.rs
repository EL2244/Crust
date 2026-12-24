//! Members, strings under pair keys, and trees of leaves.
use crate::common::play;
use glaze_joined::form::{BOUND, Form as Kind};
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::strings;
use glaze_lasting::zq::Zq;
use moulin_core::field::Fp;
use std::sync::Arc;

#[test]
fn a_member_needs_its_group_and_keys_that_differ() {
    let (group, mut keys) = play::keys(Kind::PLAIN, 5, 2, true);
    let member = Member::of(&group, &keys[2]).expect("a member");
    assert_eq!(
        (member.key(), member.party(), member.threshold(), member.parties()),
        (&group.digest, 2, 5, 5)
    );
    keys[0].group[0] ^= 1;
    keys[1].pairs[4] = [0; 32];
    keys[2].pairs[2] = keys[2].pairs[0];
    assert!(keys[..3].iter().all(|k| Member::of(&group, k).err() == Some(Abort::Task)));
    let mut group = Arc::into_inner(group).expect("one owner");
    for kind in [Kind { kind: BOUND, level: 192 }, Kind { level: 228, ..Kind::PLAIN }] {
        (group.row.form, keys[3].form) = (kind, kind);
        assert_eq!(Member::of(&group, &keys[3]).err(), Some(Abort::Task));
    }
    let fits =
        |party, t, n: u8| Member::made([0; 64], party, t, &Vec::from_iter((1..=n).map(|x| [x; 32]))).is_ok();
    assert!(fits(3, 2, 4) && fits(0, 4, 4) && fits(31, 17, 32));
    assert!(!fits(4, 2, 4) && !fits(0, 1, 4) && !fits(0, 5, 4) && !fits(0, 2, 3) && !fits(0, 2, 33));
}

#[test]
fn shares_of_zero_cancel_and_tags_name_all_that_they_cover() {
    let (members, set) = (glaze_lasting::deal::members(2, 6, &[1; 32]), [0, 2, 5]);
    let pairs: Vec<Pairs> = set.iter().map(|&i| Pairs::new(&members[i], &set)).collect();
    assert_eq!(Vec::from_iter(pairs.iter().map(|p| (p.place, p.party()))), [(0, 0), (1, 2), (2, 5)]);
    let sums = |parts: [&[u8]; 3], labels: [&str; 3]| {
        let (mut q, mut p) = ([Zq::ZERO; 3], [Fp::ZERO; 3]);
        for x in 0..3 {
            pairs[x].add_zero_q(labels[x], &[parts[x]], &mut q);
            pairs[x].add_zero_p(labels[x], &[parts[x]], &mut p);
        }
        (q.iter().filter(|x| **x == Zq::ZERO).count(), p.iter().filter(|x| **x == Fp::ZERO).count())
    };
    assert_eq!(sums([b"a"; 3], ["x"; 3]), (3, 3));
    assert_eq!((sums([b"a", b"a", b"b"], ["x"; 3]), sums([b"a"; 3], ["x", "y", "x"])), ((0, 0), (0, 0)));
    let mut bytes = Vec::new();
    pairs[0].hand(2, 5, b"context", b"message", &mut bytes);
    assert_eq!(pairs[2].handed(0, 5, b"context", &bytes), Some(&b"message"[..]));
    assert!(
        pairs[2].handed(0, 6, b"context", &bytes).is_none()
            && pairs[2].handed(0, 5, b"other", &bytes).is_none()
    );
    assert!(
        pairs[0].handed(2, 5, b"context", &bytes).is_none()
            && pairs[1].handed(0, 5, b"context", &bytes).is_none()
    );
    assert!(
        pairs[2].handed(0, 5, b"context", &bytes[1..]).is_none()
            && pairs[2].handed(0, 5, b"", &[0; 31]).is_none()
    );
    *bytes.last_mut().expect("a byte") ^= 128;
    assert!(pairs[2].handed(0, 5, b"context", &bytes).is_none());
    let keys = [Pairs::channel_keys(&members[0], &set), Pairs::channel_keys(&members[5], &set)];
    assert!(keys[0][64..] == keys[1][..32] && keys[0][..32] == [0; 32] && keys[0][32..64] != keys[0][64..]);
}

#[test]
fn trees_nodes_and_verifiers_are_those_of_the_joined_form() {
    use glaze_joined::blocks;
    let leaves = strings::shorts(&harness::seed::fixed::<240>("leaves", 0));
    for i in 0..5 {
        let (root, path) = strings::root_and_path(b"c", &leaves, i);
        let joined = blocks::root_and_path(48, b"c", &leaves, i);
        assert!(root == joined.0 && path[..] == joined.1[..]);
        assert!(
            strings::climb(b"c", &leaves[i], i, &path) == root
                && strings::climb(b"c", &leaves[i], i ^ 2, &path) != root
        );
        assert_eq!(strings::verified(i, 5, 3), blocks::verified(i, 5, 3));
    }
    assert!(strings::node(b"c", &leaves[0], &leaves[1]) == blocks::node(48, b"c", &leaves[0], &leaves[1]));
    assert!(strings::lambda(&[1; 64], 0) != strings::lambda(&[1; 64], 1));
}
