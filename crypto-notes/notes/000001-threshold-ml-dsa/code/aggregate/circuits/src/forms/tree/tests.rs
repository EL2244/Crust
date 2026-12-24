//! Tests of the tree's rules: sums and orders under lying hints, and joins and outer proofs on children that
//! break one rule each. No case breaks a join's order of levels, since its output level is the honest one.
use super::rules::lt16_with;
use super::*;
use crate::outer::context::Native;

fn k(x: u64) -> E {
    E::from_k(x)
}
#[test]
fn a_sum_has_one_set_of_carries() {
    let sum = |x: u64, y: u64, carries: u64| {
        let mut c = Native::new();
        let s = add_with(&mut c, &k(x), &k(y), carries, "sum");
        c.result().map(|_| s.0[0])
    };
    for (x, y) in (0..8).flat_map(|x| (0..8).map(move |y| (x, y))) {
        let found: Vec<u64> = (0..32).filter_map(|carries| sum(x, y, carries).ok()).collect();
        assert_eq!(found, [x + y])
    }
    // A carry out of bit 63 would enter again as the low terms of the field's modulus.
    assert!(sum(1 << 63, 1 << 63, 1 << 63).is_err());
    // A sum that passes 64 bits has no carries: its own are refused, and so are those without the top one.
    assert!(
        sum(!0, 1, !0).is_err() && sum(!0, 1, !0 >> 1).is_err() && sum(!0 >> 1, 1, !0 >> 1) == Ok(1 << 63)
    )
}
#[test]
fn levels_are_ordered_under_any_hints() {
    let holds = |a: u64, b: u64, gap: u64, carries: u64| {
        let mut c = Native::new();
        lt16_with(&mut c, &k(a), &k(b), gap, carries);
        c.result().is_ok()
    };
    for (a, b) in (0..10).flat_map(|a| (0..10).map(move |b| (a, b))) {
        let gaps = (0..16).filter(|gap| (0..16).any(|carries| holds(a, b, *gap, carries)));
        let ordered = a < b && a & b & 1 == 1;
        assert_eq!(gaps.collect::<Vec<_>>(), if ordered { vec![b - a - 1] } else { vec![] })
    }
    // A carry out of bit 63 would enter again as the low terms of the field's modulus.
    let wraps = |gap: u64| (0..64).any(|low| holds(3, 1, gap, !0 << 6 | low));
    assert!(!(0..64).any(|low| wraps(!0 << 6 | low)))
}

const CLASS: Class = CLASSES[0];
const FORMAT: Format = Format { acc_vars: 3, payload: CLASS.tuple(1).sum + SUM_WORDS };
/// The statement of a wrap on these indices.
fn wrapped(bits: u64) -> Vec<u64> {
    let (mut s, at) = (vec![0; FORMAT.len()], FORMAT.payload_at());
    (Format::KEY..Format::ACC).for_each(|i| s[i] = 64 * i as u64);
    (s[Format::LEVEL], s[at], s[at + CLASS.bitmap()]) = (WRAP_LEVEL, bits, 9);
    (s[at + CLASS.proofs()], s[at + CLASS.indices()]) = (1, bits.count_ones().into());
    s
}
/// The rule that refuses two children, the second with these words changed.
fn refusal(rules: fn(&mut Native, &[E], [&[E]; 2]), changed: &[(usize, u64)]) -> Option<&'static str> {
    let (a, mut b) = (wrapped(5), wrapped(2));
    changed.iter().for_each(|(i, v)| b[*i] = *v);
    let [a, b] = [a, b].map(|s| s.into_iter().map(k).collect::<Vec<_>>());
    let mut c = Native::new();
    rules(&mut c, &a[Format::MSG..Format::ACC], [&a, &b]);
    c.result().err()
}
#[test]
fn each_rule_of_a_join_refuses() {
    let straight =
        |c: &mut Native, salt: &[E], x: [&[E]; 2]| _ = join_rules(c, CLASS, &FORMAT, salt, x, false);
    let crossed = |c: &mut Native, salt: &[E], x: [&[E]; 2]| _ = join_rules(c, CLASS, &FORMAT, salt, x, true);
    let (at, [t, u]) = (FORMAT.payload_at(), [0, 1].map(|r| CLASS.tuple(r)));
    for (changed, rule) in [
        (vec![], None),
        (vec![(Format::LEVEL, 125)], None),
        (vec![(Format::LEVEL, 127)], Some("join level")),
        (vec![(Format::LEVEL, 63)], Some("join child level")),
        (vec![(Format::KEY, 1)], Some("join header same")),
        (vec![(Format::MSG - 1, 1)], Some("join header same")),
        (vec![(Format::ACC - 1, 1)], Some("join header salt")),
        (vec![(at + CLASS.bitmap() + LANES - 1, 1)], Some("join header message same")),
        (vec![(at, 6)], Some("join disjoint")),
        (vec![(at + u.bitmap, 4)], None),
        (vec![(at + t.proofs, MOST_PROOFS - 1)], None),
        (vec![(at + t.proofs, MOST_PROOFS)], Some("join most proofs")),
        (vec![(at + t.proofs, !0)], Some("join proofs")),
        (vec![(at + u.proofs, MOST_PROOFS + 1)], Some("join most proofs 1")),
        (vec![(at + t.indices, MOST_INDICES - 2)], None),
        (vec![(at + t.indices, MOST_INDICES - 1)], Some("join most indices")),
        (vec![(at + u.indices, MOST_INDICES + 1)], Some("join most indices 1")),
    ] {
        assert_eq!(refusal(straight, &changed), rule, "{changed:?}")
    }
    // Crossed, the second child's tuples change places whole.
    assert_eq!(refusal(crossed, &[(at, 6), (at + t.proofs, MOST_PROOFS)]), None);
    assert_eq!(refusal(crossed, &[(at + u.bitmap, 4)]), Some("join disjoint"));
    assert_eq!(refusal(crossed, &[(at + u.proofs, MOST_PROOFS)]), Some("join most proofs"))
}
#[test]
fn a_digest_sum_carries_out_of_no_top_bit() {
    for y in [Y1, Y2, Y4] {
        let place = |bit: usize| FORMAT.payload_at() + CLASS.sum() + y.at(bit, y.columns - 1);
        let twice = |bit: usize| {
            let [a, b] = [5, 2].map(|bits| {
                let mut s = wrapped(bits);
                s[place(bit)] = 1 << 63;
                s.into_iter().map(k).collect::<Vec<_>>()
            });
            let mut c = Native::new();
            join_rules(&mut c, CLASS, &FORMAT, &a[Format::MSG..Format::ACC], [&a, &b], false);
            c.result()
        };
        assert_eq!((twice(y.bits - 2), twice(y.bits - 1)), (Ok(()), Err("join digest sum carry")))
    }
}
#[test]
fn each_rule_of_an_outer_proof_refuses() {
    let depth_2 = |c: &mut Native, salt: &[E], x: [&[E]; 2]| outer_rules(c, CLASS, &FORMAT, salt, 2, &x);
    for (changed, rule) in [
        ((Format::LEVEL, 67), None),
        ((Format::LEVEL, 69), Some("level gap range")),
        ((Format::LEVEL, 66), Some("outer child level")),
        ((Format::KEY, 1), Some("outer child key same")),
        ((Format::ROOT, 1), Some("outer child root same")),
        ((Format::MSG, 1), Some("outer child salt")),
        ((FORMAT.payload_at() + CLASS.bitmap(), 1), Some("outer child message same")),
    ] {
        assert_eq!(refusal(depth_2, &[changed]), rule)
    }
}
