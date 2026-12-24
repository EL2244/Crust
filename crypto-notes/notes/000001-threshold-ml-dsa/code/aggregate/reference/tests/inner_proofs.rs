//! CheckInner on the inner proof of the vectors, with controls on the proof, the pair list and the tables.
mod common;
use aggregate_reference::Refusal;
use aggregate_reference::inner::{Tables, check_inner};
use aggregate_reference::oracle::bytes_of;
use aggregate_reference::register::{Header, descriptor};
use aggregate_vectors::{Text, cases, changed, pairs};
use common::{FORM, file, header, header_bytes, inner_tables, opened, signed, small_files, term_list};
use std::collections::BTreeMap;
use std::sync::Mutex;

/// CheckInner on owned pairs.
fn check(h: &Header, pairs: &[(usize, Vec<u8>)], bytes: &[u8], t: &Tables) -> Result<Vec<usize>, Refusal> {
    let list: Vec<(usize, &[u8])> = pairs.iter().map(|(i, m)| (*i, &m[..])).collect();
    check_inner(h, &list, bytes, t)
}

/// One message for every index of a list.
fn same_for_all(h: &Header, m: &[u8]) -> Vec<(usize, Vec<u8>)> {
    (0..h.keys()).map(|i| (i, m.to_vec())).collect()
}

/// The inner proof of the vectors, with its list and its message at every index.
struct Plain {
    header: Header,
    pairs: Vec<(usize, Vec<u8>)>,
    bytes: Vec<u8>,
}

/// The proof on 46 of 253 keys.
fn plain() -> Plain {
    let header = header("253");
    Plain { pairs: same_for_all(&header, &signed()), header, bytes: file("inner", "253") }
}

/// Flips one bit at each of the places, on four threads, and counts the refusals by the test that made them.
fn flips(p: &Plain, places: &[usize]) -> BTreeMap<&'static str, usize> {
    let t = inner_tables(8, 16);
    assert!(check(&p.header, &p.pairs, &p.bytes, &t).is_ok(), "the twin passes");
    let seen = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for part in 0..4 {
            let (t, seen) = (&t, &seen);
            scope.spawn(move || {
                for &at in places.iter().skip(part).step_by(4) {
                    let mut changed = p.bytes.clone();
                    changed[at] ^= 1 << (at % 8);
                    match check(&p.header, &p.pairs, &changed, t) {
                        Err(Refusal::Proof(test)) => *seen.lock().unwrap().entry(test).or_insert(0) += 1,
                        other => panic!("byte {at}: {other:?}"),
                    }
                }
            });
        }
    });
    seen.into_inner().unwrap()
}

#[test]
fn cases_of_check_inner() {
    let (all, t) = (cases(FORM), inner_tables(8, 16));
    assert_eq!(all.get("inner_cases").list().len(), 16);
    for c in all.get("inner_cases").list() {
        let h = header(c.get("header").text());
        let list = match c.get("lists").list() {
            [] => same_for_all(&h, &Text::of_case(c).formatted()),
            lists => pairs(FORM, &lists[0]).into_iter().map(|(i, m)| (i as usize, m.formatted())).collect(),
        };
        let got = match check(&h, &list, &changed(FORM, "inner", c), &t) {
            Ok(v) => {
                assert_eq!(
                    [v.len(), v[0], v[v.len() - 1]],
                    ["signers", "first", "last"].map(|k| c.get(k).index())
                );
                "accept".into()
            }
            Err(Refusal::Proof(_)) => "Proof".into(),
            Err(other) => format!("{other:?}"),
        };
        assert_eq!(got, c.get("verdict").text(), "{}", c.get("case").text());
    }
}

/// The lists for one and for four proofs hold the same tables 8 to 13, and tables of another class are refused.
#[test]
fn both_lists_of_a_class_serve() {
    let p = plain();
    assert!(check(&p.header, &p.pairs, &p.bytes, &inner_tables(8, 20)).is_ok());
    assert_eq!(check(&p.header, &p.pairs, &p.bytes, &inner_tables(10, 24)), Err(Refusal::Unsupported));
}

#[test]
fn a_flipped_bit_refuses() {
    let p = plain();
    let places: Vec<usize> = (33..p.bytes.len()).step_by(p.bytes.len() / 60).collect();
    assert_eq!(flips(&p, &places).values().sum::<usize>(), places.len());
}

/// At nu = 8, one changed proof word reaches each of these tests first, so each is seen to refuse.
#[test]
fn each_test_is_seen_to_refuse() {
    let p = plain();
    let places = [
        (5_000, "a path of the key table"),
        (17_210, "grinding"),
        (17_425, "R1"),
        (17_500, "a product of factors"),
        (18_100, "link, step 3"),
        (18_380, "link, step 5"),
        (19_750, "Bottom, step 2"),
        (20_220, "Bottom, step 5"),
        (20_231, "link, step 7"),
        (20_400, "link, step 8: the product"),
        (20_413, "link, step 8: the bases"),
        (21_085, "R2"),
        (22_600, "R3, the bits"),
        (22_800, "R3, the twist"),
        (23_100, "R3, the limbs"),
        (23_350, "R5"),
        (25_005, "R6, the regions"),
        (25_080, "R7"),
        (25_470, "section 8, the slot claims"),
        (25_610, "section 8, the zerocheck"),
        (25_935, "section 8, the closing test"),
        (26_000, "the claim of group 0"),
        (26_600, "the claims of group 1"),
        (27_665, "a path of an oracle"),
        (76_669, "the last test of the opening"),
    ];
    let first = 33 + 8 * (113 + 10_272);
    let seen = flips(&p, &places.map(|(word, _)| first + 8 * word));
    assert_eq!(seen, places.iter().map(|&(_, test)| (test, 1)).collect());
}

#[test]
fn a_long_message_refuses() {
    let (Plain { header: h, mut pairs, bytes }, t) = (plain(), inner_tables(8, 16));
    pairs[15].1 = vec![0; 207];
    assert!(matches!(check(&h, &pairs, &bytes, &t), Err(Refusal::Proof(_))), "207 bytes reach the proof");
    pairs[15].1 = vec![0; 208];
    assert_eq!(check(&h, &pairs, &bytes, &t), Err(Refusal::Unsupported));
}

/// CheckInner takes no malformed pair list. The twin stops at the length, since it has no byte.
#[test]
fn malformed_pair_lists() {
    let t = inner_tables(8, 16);
    let (h, m): (_, &[u8]) = (opened(&header_bytes(7, &[])).unwrap(), &[0, 0]);
    assert_eq!(check_inner(&h, &[(3, m)], &[], &t), Err(Refusal::Length));
    assert_eq!(check_inner(&h, &[(3, m), (3, &[0, 0, 1])], &[], &t), Err(Refusal::Unsupported));
    assert_eq!(check_inner(&h, &[(3, m), (5, &[2, 0])], &[], &t), Err(Refusal::Unsupported));
    assert_eq!(check_inner(&h, &[], &[], &t), Err(Refusal::Unsupported));
    assert_eq!(check_inner(&h, &[(3, m), (6, m)], &[], &t), Err(Refusal::Length));
    assert_eq!(
        check_inner(&h, &[(3, m), (7, m)], &[], &t),
        Err(Refusal::Length),
        "an unused pair outside the list"
    );
    let other = opened(&header_bytes(257, &[])).unwrap();
    assert_eq!(check_inner(&other, &[(3, m)], &[], &t), Err(Refusal::Unsupported), "tables of another class");
}

/// The refusals before the inner verifier, on zero words. The twin climbs to top and stops at its first nonce.
#[test]
fn steps_before_the_inner_verifier() {
    let t = inner_tables(8, 16);
    let mut bytes = header_bytes(250, &[]);
    let no_path = opened(&bytes).unwrap();
    bytes[8..64].copy_from_slice(&bytes_of(&descriptor(8, &[0; 113], &[0; 7])));
    let h = opened(&bytes).unwrap();
    let all: Vec<(usize, &[u8])> = (0..250).map(|i| (i, &[0, 0][..])).collect();
    let proof = |shard: u8, offsets: std::ops::Range<usize>, more: usize| {
        let mut b = vec![0; 696_473 + more];
        b[0] = shard;
        offsets.for_each(|o| b[1 + o / 8] |= 1 << (o % 8));
        b
    };
    let passed = Err(Refusal::Proof("grinding"));
    assert_eq!(check_inner(&h, &all, &proof(0, 3..4, 0), &t), passed);
    assert_eq!(check_inner(&h, &all, &proof(0, 3..4, 8), &t), Err(Refusal::Length));
    assert_eq!(check_inner(&h, &all, &proof(0, 3..4, 0)[..696_465], &t), Err(Refusal::Length));
    assert_eq!(check_inner(&h, &all, &proof(1, 3..4, 0), &t), Err(Refusal::Bitmap), "a shard with no key");
    assert_eq!(check_inner(&h, &all, &proof(0, 249..250, 0), &t), passed);
    assert_eq!(check_inner(&h, &all, &proof(0, 250..251, 0), &t), Err(Refusal::Bitmap), "a bit from n_sh on");
    assert_eq!(check_inner(&h, &all, &proof(0, 0..0, 0), &t), Err(Refusal::Bitmap), "no bit");
    assert_eq!(check_inner(&h, &all, &proof(0, 0..192, 0), &t), passed);
    assert_eq!(check_inner(&h, &all, &proof(0, 0..193, 0), &t), Err(Refusal::Bitmap), "more than Hmax bits");
    assert_eq!(check_inner(&h, &all[4..], &proof(0, 3..5, 0), &t), Err(Refusal::Cover));
    assert_eq!(check_inner(&no_path, &all, &proof(0, 3..4, 0), &t), Err(Refusal::Proof("the path to top")));
}

/// Tables load under their key and digests alone.
#[test]
fn changed_tables_do_not_load() {
    let [kw0, kw1, clear_at] = small_files(8);
    let files = [kw0, kw1, clear_at, term_list(16)];
    let load = |f: &[Vec<u8>; 4]| Tables::load(&f[0], &f[1], &f[2], &f[3]).is_some();
    assert!(load(&files), "the twin");
    for i in 0..4 {
        let mut changed = files.clone();
        *changed[i].last_mut().unwrap() ^= 1;
        assert!(!load(&changed), "file {i}");
    }
}
