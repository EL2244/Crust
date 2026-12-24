//! The split of an imported key. A holder keeps the bytes that reach it, and any three pieces of one split sum to
//! the key. The owner's seed is read together with the secret key and the list.
use attacks_nunatak::group::stock_key;
use attacks_nunatak::links::Links;
use attacks_nunatak::ring::{minus, plus, unpack};
use attacks_nunatak::{hosts, judge, report};
use harness::seed::Seeds;
use nunatak::keygen::{Job, split};
use nunatak::{draw, hash};

const SEEDS: Seeds = Seeds::Fixed("attacks-nunatak/splits");
const OTHERS: Seeds = Seeds::Fixed("attacks-nunatak/splits/others");

fn bytes(sk: &[u8], seed: u64, list: &Links) -> Vec<Vec<u8>> {
    split(sk, &SEEDS.get("owner", 0, seed), &list.keys).unwrap().iter().map(|b| b.to_vec()).collect()
}

/// The part of s1 in piece j, from the bytes for a number: pk (1,952), t0 (4,416) and two pieces (8,096 each).
fn piece(bytes: &[u8], number: usize, j: usize) -> Vec<u32> {
    unpack(&bytes[1952 + 4416 + 8096 * (j - usize::from(j > number))..], 1280, 23)
}

/// The key from bytes under two numbers: both pieces of one and the third piece from the other, either way round.
fn from_two(pk: &[u8], (a, i): (&[u8], usize), (b, j): (&[u8], usize)) -> &'static str {
    let sum = |own: &[u8], i: usize, other: &[u8], j: usize| {
        (0..3).filter(|&p| p != i).fold(piece(other, j, i), |sum, p| plus(&sum, &piece(own, i, p)))
    };
    if judge::signs(pk, &sum(a, i, b, j)) || judge::signs(pk, &sum(b, j, a, i)) { "key" } else { "no key" }
}

/// Party 0 has the bytes of its own number, and another handing brings it those for number 1.
#[test]
fn bytes_under_a_second_number() {
    let ((pk, sk), list) = (stock_key(SEEDS), Links::signed(SEEDS));
    for (other, seed, expected) in
        [("the same split or seed", 0, "key"), ("a split on another seed", 1, "no key")]
    {
        let outcome = from_two(&pk, (&bytes(&sk, 0, &list)[0], 0), (&bytes(&sk, seed, &list)[1], 1));
        report(&format!("the other handing from {other}"), outcome, expected);
    }
}

/// Holder 2 leaves and keeps its bytes. The adversary has them, and later reads what party 0 stores.
#[test]
fn a_former_holder_and_one_later_corruption() {
    let ((pk, sk), list) = (stock_key(SEEDS), Links::signed(SEEDS));
    let (old, new_list) = (bytes(&sk, 0, &list), hosts::mixed(&list, &Links::signed(OTHERS), &[2]));
    let share = |handed: &[Vec<u8>], list: &Links, seeds, start| {
        let callers = hosts::importers(handed, list, seeds, start);
        hosts::rounds(Job::Import, callers, |_, _, _| ()).unwrap().deliver(0).unwrap()
    };
    for (split, new, erased, expected) in [
        ("a new split", bytes(&sk, 1, &new_list), true, "no key"),
        ("the old split", old.clone(), true, "key"),
        ("a new split", bytes(&sk, 1, &new_list), false, "key"),
    ] {
        let mut stored = vec![share(&old, &list, [SEEDS; 3], 0)];
        if erased {
            stored.clear();
        }
        stored.push(share(&new, &new_list, [SEEDS, SEEDS, OTHERS], 1));
        let kept = plus(&piece(&old[2], 2, 0), &piece(&old[2], 2, 1));
        let key = stored.iter().any(|s| judge::signs(&pk, &plus(&kept, &s.s1()[2])));
        let outcome = if key { "key" } else { "no key" };
        report(&format!("the new list takes {split}, old share erased {erased}"), outcome, expected);
    }
}

/// Piece j as Split draws it from a seed.
fn drawn(seed: &[u8; 32], j: usize) -> Vec<u32> {
    let mut stream = hash::stream(seed, &[0; 64], b"nunatak/keygen-split", j as u32);
    (0..1280).map(|_| draw::below_q(&mut stream)).collect()
}

/// A holder draws pieces 0 and 1 from each seed that it can form, and takes piece 2 from its bytes if it has it.
fn with_seeds(pk: &[u8], handed: &[Vec<u8>], seeds: &[[u8; 32]]) -> String {
    let one = |i: usize| {
        let third = if i == 2 { vec![0; 1280] } else { piece(&handed[i], i, 2) };
        let signs = |seed| judge::signs(pk, &plus(&plus(&drawn(seed, 0), &drawn(seed, 1)), &third));
        if seeds.iter().any(signs) { "key" } else { "no key" }
    };
    format!("party 0 {}, party 1 {}, party 2 {}", one(0), one(1), one(2))
}

/// The seed that Split forms from the owner's seed, a secret key and identity keys.
fn formed(sk: &[u8], keys: &[Vec<u8>]) -> [u8; 32] {
    let mut data = [b"nunatak/keygen-owner", sk].concat();
    keys.iter().for_each(|key| data.extend([&(key.len() as u64).to_le_bytes()[..], key].concat()));
    hash::digest(&SEEDS.get("owner", 0, 0), &data)[..32].try_into().unwrap()
}

/// The formed seed, as a lucky guess would give it.
#[test]
fn a_hit_on_the_formed_seed() {
    let ((pk, sk), list) = (stock_key(SEEDS), Links::signed(SEEDS));
    let outcome = with_seeds(&pk, &bytes(&sk, 0, &list), &[formed(&sk, &list.keys)]);
    report("the formed seed", &outcome, "party 0 key, party 1 key, party 2 no key");
}

/// The owner's own seed is known, or repeats on another list or on another key.
#[test]
fn the_seed_of_the_owner_is_known_or_repeats() {
    let ((pk, sk), list) = (stock_key(SEEDS), Links::signed(SEEDS));
    let handed = bytes(&sk, 0, &list);
    let without_the_key = [SEEDS.get("owner", 0, 0), formed(&[], &[]), formed(&[], &list.keys)];
    let outcome = with_seeds(&pk, &handed, &without_the_key);
    report("a known seed", &outcome, "party 0 no key, party 1 no key, party 2 no key");

    let mut turned = list.clone();
    turned.keys.swap(0, 1);
    let outcome = from_two(&pk, (&handed[0], 0), (&bytes(&sk, 0, &turned)[1], 1));
    report("one holder at number 0 of a list and number 1 of another", outcome, "no key");

    // The corrupt party 0 has had the owner import a second key, which it knows.
    let (_, known) = stock_key(OTHERS);
    let s1 = mldsa::encode::sk_decode(mldsa::Set::MlDsa65, &known).s1[..5].concat();
    let gap = minus(&piece(&handed[0], 0, 2), &piece(&bytes(&known, 0, &list)[0], 0, 2));
    report("the seed again on a known key", judge::key(&pk, Some(&plus(&s1, &gap))), "no key");
}
