//! Tests of rests, answering shares and (E2) against their definitions.
#![allow(missing_docs)]
use super::*;
use crate::pieces::probe::group;
use crate::pieces::probe::shares;

/// The fault that hooks::strike names, on values that a load has just formed: in the own key, the pair keys, a set, a
/// place, the number of pieces, the salt, the party, a seed, the key of a group (1 to 9) or a kept vector (10, 11).
pub(crate) fn strike(s: &mut Shares) {
    match crate::hooks::strikes() {
        1 => s.own.0[31] ^= 1,
        2 => s.pairs.0.iter_mut().for_each(|b| *b = ct::secret(0)),
        3 => s.sets[0] = s.sets[1],
        4 => *s.places.last_mut().unwrap() ^= 1,
        5 => s.held += 1,
        6 => s.salt[63] ^= 1,
        7 => s.i += 1,
        8 => s.seeds.0[0] ^= 1,
        9 => *s.seeds.0.last_mut().unwrap() ^= 1,
        10 => s.kept.0.iter_mut().take(1).for_each(|x| x[0] ^= 1),
        11 => s.kept.0.iter_mut().rev().take(1).for_each(|x| x[255] ^= 1 << 20),
        _ => (),
    }
}
/// All vectors of a party.
fn vectors(row: &Row, s: &Shares) -> Vec<Vec<SignedPoly>> {
    let one = |a| {
        let mut x = vec![[0; 256]; row.both()];
        assert!(s.draw(row, a, &mut x));
        x
    };
    (0..s.sets.len()).map(one).collect()
}
/// Rest by its definition: the shares of the pieces less the weighted estimates.
fn defined(row: &Row, s: &Shares, set: Parties) -> Vec<Long> {
    let (x, mut out) = (vectors(row, s), vec![[0; 256]; row.both()]);
    for a in 0..s.held {
        add_weighted(&mut out, row.den() as i64 / i64::from((s.sets[a] & set).count_ones()), &x[a]);
    }
    for b in s.held..s.sets.len() {
        let (g, size) =
            (s.sets[b], row.sizes.iter().find(|z| z.k == s.sets[b].count_ones() as usize).unwrap());
        let w = -(row.odd() as i64) * size.w[(g & set).count_ones() as usize - 1];
        add_weighted(&mut out, w, &x[b]);
        (0..s.held).filter(|&a| s.sets[a] & g == g).for_each(|a| add_weighted(&mut out, w, &x[a]));
    }
    out
}
fn rests_meet_their_definition_from_memory_and_by_new_draws() {
    for (number, i, sets) in
        [(5, 4, [0b1111111, 0b1101111010]), (203, 2, [0b111, 0b11010]), (204, 5, [0b11100, 0b10011])]
    {
        let mut row = Row::find(number).unwrap();
        for nc in [0, 1] {
            row.nc = nc;
            let s = shares(&row, i).0;
            assert_eq!(s.kept.0.len(), nc as usize * row.both() * s.sets.len());
            for set in sets {
                assert!(*s.sums(&row, set).0.rest.0 == defined(&row, &s, set), "row {number}");
            }
        }
    }
}
/// The weights by counting at 13 of 19, against a count over the groups themselves.
fn weights_by_counting_meet_a_count_over_groups() {
    let row = Row::find(12).unwrap();
    let (groups, weights, set) = (family::groups(&row), family::piece_weights(&row), 0x1fff << 3);
    assert!(groups.iter().filter(|&&g| g & 8 != 0).count() == 12_616 && family::held(&row) == 18_564);
    for u in family::holders(&row).into_iter().filter(|u| u & 8 != 0).step_by(997) {
        let inside = groups.iter().filter(|&&g| g & 8 != 0 && g & u == g);
        let sum: i64 = inside.map(|&g| family::noise_weight(&row, g, set)).sum();
        let size = family::size(u & set);
        assert_eq!(weights[size], row.den() as i64 / size as i64 + sum);
    }
}
/// The answering shares of each set add up to the whole parts of all pieces.
fn answers_add_up_to_the_key() {
    for number in [203, 204] {
        let row = Row::find(number).unwrap();
        let all: Vec<_> = (1..6).map(|i| shares(&row, i).0).collect();
        let mut key = vec![[0; 256]; row.l1()];
        for s in &all {
            let x = vectors(&row, s);
            (0..s.held).filter(|&a| family::least(s.sets[a]) == s.i).for_each(|a| add_whole(&mut key, &x[a]));
        }
        for set in sets::all(5, 3) {
            let mut sum = vec![[0; 256]; row.l1()];
            for i in sets::members(set) {
                let x = all[usize::from(i) - 1].sums(&row, set).0.answer;
                (0..256 * row.l1()).for_each(|p| sum[p / 256][p % 256] += x.0[p / 256][p % 256]);
            }
            assert!(sum == key);
        }
        assert!(*all[0].pair(4).0 == *all[3].pair(1).0 && *all[0].pair(4).0 != *all[0].pair(3).0);
    }
}
fn whole_rounds_half_up() {
    let (mut sum, mut p) = ([[0; 256]; 1], [[0; 256]; 1]);
    p[0][..4].copy_from_slice(&[511, 512, -512, -513]);
    add_whole(&mut sum, &p);
    assert_eq!(sum[0][..4], [0, 1, 0, -1]);
}
/// The least R at which the largest coefficient of a part lies in range.
fn least(x: &[Long], den: u64) -> u64 {
    let top = x.iter().flatten().map(|v| v.unsigned_abs()).max().unwrap().div_ceil(den);
    ((top - 1) * (top - 1)) / 400 + 1
}
/// (E2) refuses a rest one step past its edge in either part, on a row with no check alone.
fn a_rest_out_of_range_is_refused_where_no_check_ran() {
    let (row, set) = (Row::find(204).unwrap(), 0b1101);
    let (mut s, mut g) = (shares(&row, 1).0, group(&row));
    let rest = s.sums(&row, set).0.rest;
    let edge = (least(&rest.0[..7], row.den()), least(&rest.0[7..], row.den()));
    assert!(s.form(&g, 1, set).is_ok() && edge.0 < row.x1 / 9 && edge.1 < row.x2 / 9);
    for (x1, x2, fits) in
        [(edge.0, edge.1, true), (edge.0 - 1, edge.1, false), (edge.0, edge.1 - 1, false), (1, 1, false)]
    {
        (g.row.x1, g.row.x2, g.row.nc) = (x1, x2, 0);
        s.reseal(&g);
        assert_eq!(s.form(&g, 1, set).err(), (!fits).then_some(Abort::Nobody));
        g.row.nc = 1;
        s.reseal(&g);
        assert!(s.form(&g, 1, set).is_ok());
    }
    // Both signs count.
    let mut x = vec![[0; 256]; 15];
    let top = ((400 * row.x2 - 1).isqrt() + 1) as i64 * row.den() as i64;
    for (value, fits) in [(top, true), (top + 1, false), (-top, true), (-top - 1, false)] {
        x[14][255] = value;
        assert_eq!(test::in_range(&row, &x), fits);
    }
}
/// Formed refuses once a byte in memory has changed or a secret has been zeroed.
fn a_fault_in_memory_is_refused() {
    type Fault = fn(&mut Shares, &mut Group);
    let faults: [Fault; 22] = [
        |s, _| s.places[0] ^= 1,
        |s, _| *s.places.last_mut().unwrap() ^= 1,
        |s, _| s.sets[0] ^= 8,
        |s, _| *s.sets.last_mut().unwrap() = s.sets[s.held],
        |s, _| s.held -= 1,
        |s, _| s.seeds.0[0] ^= 1,
        |s, _| s.seeds.0[32 * s.held - 1] ^= 128,
        |s, _| s.seeds.0[32..64].fill(0),
        |s, _| *s.seeds.0.last_mut().unwrap() ^= 1,
        |s, _| s.seeds.0[32 * s.held..].fill(0),
        |s, _| s.seeds.0.fill(0),
        |s, _| s.pairs.0[159] ^= 1,
        |s, _| s.pairs.0.fill(0),
        |s, _| s.own.0[31] ^= 1,
        |s, _| s.salt[63] ^= 1,
        |s, _| s.seal.0[31] ^= 1,
        |s, _| s.i = 3,
        |_, g| g.gid[63] ^= 1,
        |_, g| g.row.sizes[0].w[0] ^= 1,
        |_, g| g.row.x2 += 1,
        |_, g| g.row.lm ^= 1,
        |_, g| g.row.set = mldsa::Set::MlDsa44,
    ];
    for number in [203, 204] {
        let row = Row::find(number).unwrap();
        assert!(shares(&row, 1).0.form(&group(&row), 1, 0b1101).is_ok());
        assert_eq!(shares(&row, 1).0.form(&group(&row), 3, 0b1101).err(), Some(Abort::Nobody));
        for (a, fault) in faults.iter().enumerate() {
            let (mut s, mut g) = (shares(&row, 1).0, group(&row));
            fault(&mut s, &mut g);
            assert_eq!(s.form(&g, 1, 0b1101).err(), Some(Abort::Nobody), "fault {a}");
        }
    }
    let row = Row::find(203).unwrap();
    for at in [0, 109] {
        let mut s = shares(&row, 1).0;
        s.kept.0[at][255] ^= 1 << 20;
        assert_eq!(s.form(&group(&row), 1, 0b1101).err(), Some(Abort::Nobody));
    }
}
/// drawn reads each piece and each noise, the party and its seed.
fn drawn_reads_all_vectors() {
    let row = Row::find(204).unwrap();
    let (s, drawn) = shares(&row, 2);
    let digests = s.digests(&row).0;
    assert!(*drawn.0 == h(b"drawn").part(&[5; 64]).word(2).part(&[3; 64]).part(&digests.0).public());
    for (a, x) in vectors(&row, &s).iter().enumerate() {
        let bytes: Vec<u8> = x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect();
        assert!(digests.0[32 * a..32 * a + 32] == h(b"vector").part(&bytes).public::<32>());
    }
    assert_eq!(digests.0.len(), 32 * (6 + 4));
}

/// Values for the vectors: the keys, drawn, a rest and an answering share.
pub(crate) fn lines(row: &Row, i: Party, set: Parties) -> Vec<(String, Vec<u8>)> {
    let ((s, drawn), name) = (shares(row, i), |x: &str| format!("row {} {x}", row.number));
    let x = s.sums(row, set).0;
    vec![
        (name("own"), s.own().to_vec()),
        (name("pairs"), s.pairs.0.to_vec()),
        (name("group keys"), s.seeds.0[32 * s.held..].to_vec()),
        (name("drawn"), drawn.0.to_vec()),
        (name("rest"), x.rest.0.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()),
        (name("answer"), x.answer.0.iter().flatten().flat_map(|v| v.to_le_bytes()).collect()),
    ]
}

pub const ALL: &[(&str, fn())] = &[
    ("rests_meet_their_definition", rests_meet_their_definition_from_memory_and_by_new_draws),
    ("weights_by_counting_meet_a_count_over_groups", weights_by_counting_meet_a_count_over_groups),
    ("answers_add_up_to_the_key", answers_add_up_to_the_key),
    ("whole_rounds_half_up", whole_rounds_half_up),
    ("a_rest_out_of_range_is_refused_where_no_check_ran", a_rest_out_of_range_is_refused_where_no_check_ran),
    ("a_fault_in_memory_is_refused", a_fault_in_memory_is_refused),
    ("drawn_reads_all_vectors", drawn_reads_all_vectors),
];
