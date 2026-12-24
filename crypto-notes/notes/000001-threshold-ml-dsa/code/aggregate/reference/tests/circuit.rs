//! The slot circuit of tables 8 and 9 against FIPS 204, on sampled inputs (inner proof, section 2).
mod common;
use aggregate_reference::circuit::*;
use aggregate_reference::tables::{TermList, matrix_words, parse};
use harness::stock::{Set, Signer};
use mldsa::Set::MlDsa65;
use mldsa::{Hint, Poly, Xof};

/// gamma_2 of ML-DSA-65. The values gamma_2 m + 1 to gamma_2 (m + 1) have k' = 31 - m.
const G2: u32 = 261_888;

fn terms() -> TermList {
    parse(&common::term_list(16)).unwrap()
}

fn circuit() -> Circuit {
    Circuit::decode(&terms()).unwrap()
}

/// n bytes that follow from a label and a number.
fn bytes(label: &str, i: usize, n: usize) -> Vec<u8> {
    let mut b = vec![0; n];
    Xof::shake256().with(label.as_bytes()).with(&i.to_le_bytes()).finish().squeeze(&mut b);
    b
}

/// The challenge that FIPS 204 forms from tr, M', w and h (Algorithm 8, lines 7, 10, 12 and 8).
fn standard(tr: &[u8; 64], message: &[u8], w: &[Poly], h: &[Hint]) -> Vec<i32> {
    let w1: Vec<Poly> = (0..6).map(|k| mldsa::round::use_hints(MlDsa65, &h[k], &w[k])).collect();
    let c_tilde = mldsa::hash::commitment_hash(MlDsa65, &mldsa::hash::mu_internal(tr, message), &w1);
    signed(&mldsa::sample::challenge(MlDsa65, &c_tilde[..48]))
}

/// A hint with ones at the given places 256 k + u.
fn hint(ones: impl Iterator<Item = usize>) -> Vec<Hint> {
    let mut h = vec![[false; 256]; 6];
    ones.for_each(|i| h[i / 256][i % 256] = true);
    h
}

/// The slot of a stock signature on a message M' of len bytes, with pos and neg set from its challenge.
fn signed_slot(len: usize) -> (Vec<u8>, Slot, Slot, Vec<i32>, Vec<Hint>) {
    let signer = Signer::from_seed(Set::MlDsa65, &[len as u8; 32]);
    let body = bytes("body", len, len - 2);
    let (tr, w, h, c) = parts(&signer.public_key(), &signer.sign(b"", &body)).unwrap();
    let (bare, c) = (slot_of(&tr, &w, &h), signed(&c));
    let mut full = bare.clone();
    for u in 0..256 {
        full.set(plane_bit(POS, u), c[u] == 1);
        full.set(plane_bit(NEG, u), c[u] == -1);
    }
    ([&[0, 0], &body[..]].concat(), bare, full, c, h)
}

/// Whether a circuit holds on a stock signature and finds its challenge from tr, k', x and h alone.
fn finds_the_challenge(c: &Circuit, len: usize) -> bool {
    let (m, mut s, _, challenge, _) = signed_slot(len);
    c.run(&mut s, &m, &[]).unwrap().holds() && challenge_of(&s) == Some(challenge)
}

/// Stock signatures hold, and each change that FIPS 204 refuses breaks the circuit.
fn signatures_and_their_changes(c: &Circuit) {
    for len in [2, 39, 71, 72, 136, 207] {
        assert!(finds_the_challenge(c, len), "{len} bytes");
        let (m, _, full, challenge, h) = signed_slot(len);
        let holds = |s: &Slot, m: &[u8]| c.run(&mut s.clone(), m, &[]).unwrap().holds();
        let flipped = |bit: usize| {
            let mut s = full.clone();
            s.set(bit, !s.get(bit).unwrap());
            s
        };
        assert!(holds(&full, &m));
        let other = if len == 2 { vec![0, 0, 0] } else { [&m[..len - 1], &[m[len - 1] ^ 1]].concat() };
        assert!(!holds(&full, &other), "another message");
        let one = (0..1536).find(|i| h[i / 256][i % 256]).unwrap();
        assert!(!holds(&flipped(plane_bit(h_plane(one / 256), one % 256)), &m), "a hint cleared");
        assert!(!holds(&flipped(plane_bit(k_plane(3, 4), len)), &m), "another w1");
        assert!(!holds(&flipped(plane_bit(252, len % 128)), &m), "another tr");
        for (plane, value) in [(POS, 0), (POS, 1), (NEG, 0), (NEG, -1)] {
            let u = (0..256).find(|&u| challenge[u] == value).unwrap();
            assert!(!holds(&flipped(plane_bit(plane, u)), &m), "a mask of c");
        }
        // The twin of another w1: the other half of the same cell, where no hint is set.
        let u = (0..256).find(|&u| !h[3][u]).unwrap();
        let k = (0..5).map(|b| (full.get(plane_bit(k_plane(3, b), u)).unwrap() as usize) << b).sum::<usize>();
        let (mut s, twin) = (full.clone(), if k % 2 == 0 { (k + 31) % 32 } else { (k + 1) % 32 });
        (0..5).for_each(|b| s.set(plane_bit(k_plane(3, b), u), (twin >> b) & 1 == 1));
        assert!(holds(&s, &m), "the same w1");
    }
    assert!(c.run(&mut signed_slot(2).1, &[0; 208], &[]).is_none());
}

/// Every coefficient meets every k', with and without its hint. A hint of all ones breaks the bound on its weight alone.
fn use_hint_at_every_place(c: &Circuit) {
    for run in 0..64 {
        let (tr, m): ([u8; 64], _) = (bytes("tr", run, 64).try_into().unwrap(), [0, 0, run as u8]);
        let h = hint(0..1536 * (run % 2));
        let at = |end: u32| -> Vec<Poly> {
            (0..6).map(|k| std::array::from_fn(|u| G2 * ((u + 7 * k + run / 2) % 32) as u32 + end)).collect()
        };
        let (low, high) = (at(1), at(G2));
        let mut s = slot_of(&tr, &low, &h);
        assert_eq!(s.value, slot_of(&tr, &high, &h).value, "both ends of a half cell have one k'");
        let r = c.run(&mut s, &m, &[]).unwrap();
        assert_eq!((r.broken.len(), r.open), (run % 2, 0));
        assert_eq!(challenge_of(&s), Some(standard(&tr, &m, &low, &h)), "run {run}");
        assert_eq!(challenge_of(&s), Some(standard(&tr, &m, &high, &h)), "run {run}");
        assert_ne!(challenge_of(&s), Some(standard(&tr, &m, &low, &hint(5..6))), "control");
    }
}

/// x = 1 is refused at each coefficient where k' is not 0, with or without its hint. At k' = 0 it serves w = 0.
fn x_needs_a_zero_k(c: &Circuit) {
    let (tr, m) = ([9; 64], [0, 0, 1]);
    for run in 0..64 {
        let (k, h) = (run / 2, hint(0..1536 * (run % 2)));
        let mut s = slot_of(&tr, &[[G2 * (31 - k as u32) + 1; 256]; 6], &h);
        (0..1536).for_each(|i| s.set(plane_bit(x_plane(i / 256), i % 256), true));
        let r = c.run(&mut s, &m, &[]).unwrap();
        let on_x = r.broken.len() - run % 2;
        assert!(r.open == 0 && on_x.is_multiple_of(1536) && (on_x == 0) == (k == 0), "k' = {k}");
        if k == 0 {
            let zero = [[0; 256]; 6];
            assert_eq!(slot_of(&tr, &zero, &h).get(plane_bit(x_plane(5), 255)), Some(true));
            assert_eq!(challenge_of(&s), Some(standard(&tr, &m, &zero, &h)));
        }
    }
}

/// 55 hints pass and 56 do not, in runs that cover every place; larger weights do not wrap around.
fn at_most_55_hints(c: &Circuit) {
    let holds =
        |h: Vec<Hint>| c.run(&mut slot_of(&[9; 64], &[[5; 256]; 6], &h), &[0, 0], &[]).unwrap().holds();
    for first in (0..28).map(|g| if g < 27 { 56 * g } else { 1480 }) {
        assert!(!holds(hint(first..first + 56)), "56 from {first}");
        assert!(holds(hint(first + 1..first + 56)), "55 from {first}");
    }
    // Ones that meet in the same adders: a drawn 55 or 56 of the 192 places in two neighbouring nibbles of all words.
    for run in 0..96 {
        let mut places: Vec<usize> = (0..192).map(|i| 16 * (i / 2) + (run + i % 2) % 16).collect();
        let order = bytes("order", run, 1536);
        places.sort_by_key(|&p| (order[p], p));
        assert!(
            holds(hint(places[..55].iter().copied())) && !holds(hint(places[..56].iter().copied())),
            "run {run}"
        );
    }
    for n in [64, 119, 128, 256, 311, 512, 1024, 1079, 1536] {
        assert!(!holds(hint(0..n)), "{n} hints");
    }
    // The count adds 64 lanes of 24 places, in halves. Both operands of one such sum get drawn weights, so that its
    // carries move; other lanes fill a small total up to 55 and 56.
    for run in 0..120 {
        let coins = bytes("folds", run, 1540);
        let (half, top) = (32 >> (run % 6), 8 << (coins[1537] % 8));
        let first = coins[1536] as usize % half;
        let lane = |p: usize| (4 * (p % 16) + 2 + p / 16 % 4) % 64;
        let mut places: Vec<usize> = (0..1536).collect();
        places.sort_by_key(|&p| (coins[p], p));
        let mut ones = Vec::new();
        for side in 0..2 {
            let weight = (coins[1538 + side] as usize * top) >> 8;
            ones.extend(places.iter().filter(|&&p| lane(p) % (2 * half) == first + side * half).take(weight));
        }
        let apart = |p: usize| half == 1 || lane(p) % half != first;
        let rest: Vec<usize> = places.iter().copied().filter(|p| apart(*p) && !ones.contains(p)).collect();
        for total in if ones.len() < 55 { vec![55, 56] } else { vec![ones.len()] } {
            let all = ones.iter().chain(&rest).copied().take(total);
            assert_eq!(holds(hint(all)), total <= 55, "run {run}, {total} hints");
        }
    }
}

/// SampleInBall (Algorithm 29) on a stream: the challenge and the bytes read.
fn sample(stream: &[u8]) -> (Vec<i32>, usize) {
    let (mut c, mut at) = (vec![0; 256], 8);
    for i in 207..256 {
        while stream[at] as usize > i {
            at += 1;
        }
        let (j, sign) = (stream[at] as usize, (stream[(i - 207) / 8] >> ((i - 207) % 8)) & 1);
        (c[i], at) = (c[j], at + 1);
        c[j] = 1 - 2 * sign as i32;
    }
    (c, at)
}

/// Streams set by hand in the last states of unit 9 and, for a short message, unit 1: the cuts at 136 and 264 bytes,
/// and bytes that repeat or are refused far more often than a hash gives them.
fn sample_in_ball_on_given_streams(c: &Circuit) {
    let mut real = vec![0; 400];
    Xof::shake256().with(&[3; 48]).finish().squeeze(&mut real);
    assert_eq!(sample(&real).0, signed(&mldsa::sample::sample_in_ball(&[3; 48], 49)));
    let mut seen = [0; 2];
    let mut run = |stream: &[u8], long: bool| {
        let mut s = slot_of(&[9; 64], &[[5; 256]; 6], &hint(0..0));
        let given: &[usize] = if long { &[9] } else { &[9, 1] };
        for (block, &u) in given.iter().enumerate() {
            for l in 0..25 {
                let word = if l < 17 { &stream[136 * block + 8 * l..][..8] } else { &[7; 8] };
                (s.known[256 * l + 24 * u + 23], s.value[256 * l + 24 * u + 23]) =
                    (u64::MAX, u64::from_le_bytes(word.try_into().unwrap()));
            }
        }
        let holds = c.run(&mut s, &vec![0; if long { 72 } else { 71 }], given).unwrap().holds();
        let (challenge, read) = sample(stream);
        assert_eq!(holds, read <= if long { 136 } else { 264 }, "{read} bytes read");
        assert!(!holds || challenge_of(&s) == Some(challenge));
        seen[holds as usize] += 1;
        holds
    };
    for (long, read) in
        [(true, 135), (true, 136), (true, 137), (false, 137), (false, 264), (false, 265), (false, 272)]
    {
        // 47 bytes pass at once, the byte 255 is refused until the last step, and one byte lets the last step come.
        let mut stream = [bytes("signs", read, 8), vec![255; 400]].concat();
        (0..47).for_each(|i| stream[8 + i] = 3 * i as u8);
        stream[read - 2] = 7;
        assert_eq!(sample(&stream).1, read);
        run(&stream, long);
    }
    for i in 0..48 {
        let mut stream = bytes("stream", i, 3000);
        for b in &mut stream[8..] {
            *b = [*b % 4, 200 + *b % 56, 207 + *b % 49, if *b % 3 == 0 { *b } else { 255 }][i % 4];
        }
        run(&stream, i % 8 < 4);
    }
    // Each step gets each byte that it can take, after drawn gaps. A run past its cut tests the refusal, and runs
    // again with its large gap shortened, so that each pair of a step and a byte meets FIPS 204's challenge.
    let mut met = std::collections::HashSet::new();
    for r in 0..256 {
        let (mut coins, mut stream) =
            (bytes("gaps", r, 999).into_iter().map(usize::from), bytes("signs", r, 8));
        let (byte, mut large) = (|t: usize| (r * (2 * t + 1) + 3 * t) % 256 % (208 + t), 0..0);
        for t in 0..49 {
            let gap = if t == r % 48 { 5 * r % 200 } else { coins.next().unwrap() % (1 + r % 3) };
            if t == r % 48 {
                large = stream.len()..stream.len() + gap
            }
            for _ in 0..if t < 48 { gap } else { 0 } {
                stream.push((208 + t + coins.next().unwrap() % (48 - t)) as u8);
            }
            stream.push(byte(t) as u8);
        }
        let (read, long) = (stream.len(), stream[0] < 64);
        stream.resize(500, 0);
        let held = run(&stream, long) || {
            let over = large.len().min(read - if long { 136 } else { 264 });
            stream.drain(large.start..large.start + over);
            run(&stream, long && read - over <= 136)
        };
        assert!(held, "run {r}");
        met.extend((0..49).map(|t| (t, byte(t))));
    }
    assert_eq!(met.len(), (208..257).sum::<usize>());
    assert!(seen[0] > 5 && seen[1] > 5, "{seen:?}");
    // For a short message, unit 1 permutes unit 9's last state into the second block of the stream.
    for r in 0..4 {
        let mut first = bytes("state", r, 200);
        first[8..136].fill(255);
        let mut state: [u64; 25] = aggregate_reference::words_of(&first).try_into().unwrap();
        let mut s = slot_of(&[9; 64], &[[5; 256]; 6], &hint(0..0));
        (0..25).for_each(|l| (s.known[256 * l + 239], s.value[256 * l + 239]) = (u64::MAX, state[l]));
        mldsa::keccak::keccak_p(&mut state, 24);
        let stream = [&first[..136], &aggregate_reference::oracle::bytes_of(&state[..17])].concat();
        assert!(c.run(&mut s, &vec![0; 2 + 23 * r], &[9]).unwrap().holds());
        assert_eq!(challenge_of(&s), Some(sample(&stream).0));
    }
}

/// The five checks above.
const CHECKS: [fn(&Circuit); 5] = [
    sample_in_ball_on_given_streams,
    signatures_and_their_changes,
    at_most_55_hints,
    x_needs_a_zero_k,
    use_hint_at_every_place,
];

#[test]
fn the_circuit_means_what_section_2_says() {
    let c = circuit();
    std::thread::scope(|scope| CHECKS.iter().for_each(|check| drop(scope.spawn(|| check(&c)))));
}

/// Whether decoding or one of the checks fails on the list without its term at.
fn removal_is_seen(at: usize) -> bool {
    let mut t = terms();
    t.terms.remove(at);
    let Ok(c) = Circuit::decode(&t) else { return true };
    !finds_the_challenge(&c, 39) || CHECKS.iter().any(|check| std::panic::catch_unwind(|| check(&c)).is_err())
}

/// The places of the terms of a table.
fn terms_of(tab: usize) -> Vec<usize> {
    let all = terms();
    (0..all.terms.len()).filter(|&i| all.terms[i].tab == tab).collect()
}

/// One term in ten of T, and each term of Kc, removed in turn, with a list of those that no check misses. Some terms
/// have no effect: they add steps of SampleInBall to places that these steps cannot reach, or fix bits that go nowhere.
#[test]
#[ignore = "takes many minutes"]
fn removed_terms() {
    let places: Vec<usize> = terms_of(8).into_iter().skip(5).step_by(10).chain(terms_of(9)).collect();
    let missed: Vec<usize> = std::thread::scope(|scope| {
        let parts: Vec<_> = (0..6)
            .map(|p| {
                let places = &places;
                scope.spawn(move || {
                    places
                        .iter()
                        .skip(p)
                        .step_by(6)
                        .copied()
                        .filter(|&at| !removal_is_seen(at))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    });
    println!("removed {}, missed {missed:?}", places.len());
    assert!(25 * missed.len() < places.len());
}

/// The count of hints fills the generic rows from the second half of row 499 on, and none of its terms can go.
#[test]
#[ignore = "takes some minutes"]
fn each_term_of_the_count_is_needed() {
    let all = terms();
    let last = |at: usize| {
        let (t, block) = (&all.terms[at], &all.templates[all.terms[at].template]);
        let rows = block.entries.iter().map(|e| ((t.r0 + t.sr * (t.len - 1)) << block.rb) + e.1 as u64);
        rows.filter(|r| (r >> 4) & 1 == 0).map(|r| r >> 5).max()
    };
    let places: Vec<usize> =
        terms_of(8).into_iter().chain(terms_of(9)).filter(|&at| last(at) >= Some(8 * 499 + 3)).collect();
    assert_eq!(places.len(), 491);
    std::thread::scope(|scope| {
        for part in places.chunks(62) {
            scope.spawn(move || {
                for &at in part {
                    let mut t = terms();
                    t.terms.remove(at);
                    let c = Circuit::decode(&t).unwrap();
                    assert!(std::panic::catch_unwind(|| at_most_55_hints(&c)).is_err(), "term {at} removed");
                }
            });
        }
    });
}

/// A changed entry of T or Kc is refused or seen, and so is an entry that the verifier's claim does not weigh.
#[test]
fn changed_tables() {
    for tab in [8, 9] {
        let places = terms_of(tab);
        std::thread::scope(|scope| {
            for &at in places.iter().step_by(places.len() / 5) {
                scope.spawn(move || assert!(removal_is_seen(at), "term {at} of table {tab} removed"));
            }
        });
        // Columns from 2^19 on, and rows from 2^18 on, have weight zero in the claim.
        for (dc, dr) in [(1 << 13, 0), (0, 1 << 18)] {
            let mut t = terms();
            let rb = t.templates[t.terms[places[0]].template].rb;
            t.terms[places[0]].c0 += dc;
            t.terms[places[0]].r0 += dr >> rb;
            assert!(Circuit::decode(&t).is_err(), "table {tab}");
        }
        let mut t = terms();
        t.terms[places[0]].coef = 1;
        assert!(Circuit::decode(&t).is_err(), "a value other than 1");
    }
}

#[test]
#[ignore = "takes about a minute"]
fn every_length_of_message() {
    let c = circuit();
    assert!((2..=207).all(|len| finds_the_challenge(&c, len)));
}

/// All classes and systems share T and Kc, so the checks above hold for each.
#[test]
fn every_list_has_this_circuit() {
    let own = terms();
    for b in [16, 20, 24, 28, 48, 52] {
        let t = parse(&common::term_list(b)).unwrap();
        assert!((8..10).all(|tab| matrix_words(&t, tab) == matrix_words(&own, tab)), "system {b}");
        assert_ne!(matrix_words(&t, 8), matrix_words(&own, 9), "control");
    }
}
