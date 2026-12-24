//! Attacks by T - 1 corrupt parties and the coordinator, and attacks on a caller that fails a duty, with controls.
use super::*;
use crate::coordinator::Session;
use crate::params::{Pieces, Row};
use harness::seed::fixed;
use mldsa::Set;

#[cfg(target_os = "linux")]
#[path = "stack.rs"]
mod stack;

/// The seeds of the parties, the record and the parcels of one key.
struct Dealt {
    seeds: Vec<[u8; 64]>,
    record: Vec<u8>,
    parcels: Vec<Vec<u8>>,
}

fn dealt(kind: Pieces, t: u16, n: u16, dealer: u64) -> Dealt {
    let seeds: Vec<[u8; 64]> = (0..u64::from(n)).map(|i| fixed("party", 100 * dealer + i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) =
        crate::dealer::deal(&Row::find(kind, t, n).unwrap(), &keys, &fixed("dealer", dealer)).unwrap();
    Dealt { seeds, record, parcels }
}

fn signers(d: &Dealt) -> Vec<Signer> {
    let load = |i: usize| Signer::load(&d.seeds[i], i as Party + 1, &d.record, &d.parcels[i]).unwrap();
    (0..d.seeds.len()).map(load).collect()
}

/// The states after Commit, and the Reveal request.
fn committed(parties: &[Signer], run: u64) -> (Vec<Committed>, Vec<u8>) {
    let commit = |p: &Signer| p.commit(&fixed("fresh", 100 * run + u64::from(p.i))).unwrap();
    let (states, values): (Vec<_>, Vec<_>) = parties.iter().map(commit).unzip();
    let g = parties[0].group();
    (states, Session::committed(g, &values).unwrap().reveal(g, b"", b"m").unwrap())
}

/// The states after Reveal, and the Flag request. If split is set, party 1 sees another sum in attempt 0.
fn revealed(parties: &[Signer], run: u64, split: bool) -> (Vec<Revealed>, Vec<u8>) {
    let (states, request) = committed(parties, run);
    let mut other = request.clone();
    other[64 * parties.len()] ^= u8::from(split);
    let reveal =
        |(p, c): (&Signer, _)| p.reveal(c, if p.i == 1 { &other } else { &request }, b"", b"m").unwrap();
    let (states, seeds): (Vec<_>, Vec<_>) = parties.iter().zip(states).map(reveal).unzip();
    (states, seeds.concat())
}

/// The states after Flag in a session with an attempt from 1 on that parties 1 to 3 accept, and this attempt.
fn flagged(parties: &[Signer], split: bool) -> (Vec<Flagged>, usize) {
    let session = |run| {
        let (states, seeds) = revealed(parties, run, split);
        let states: Vec<_> = parties.iter().zip(states).map(|(p, r)| p.flag(r, &seeds).unwrap().0).collect();
        let k = (1..states[0].bits.0.len()).find(|&k| states[..3].iter().all(|f| f.bits.0[k] == 1))?;
        Some((states, k))
    };
    (0..20).find_map(session).unwrap()
}

fn norm(z: &[Poly]) -> u32 {
    z.iter().map(ring::norm).max().unwrap()
}

/// The norm of the sum of the first count responses to one attempt, less the masks that parties 4 and 5 know.
fn unmasked(parties: &[Signer], count: usize, split: bool) -> u32 {
    let (states, k) = flagged(parties, split);
    let challenge = |f: &Flagged| f.picks[k].as_ref().unwrap().hash;
    assert!(states.iter().all(|f| challenge(f) == challenge(&states[0])));
    let mut sum = vec![[0; 256]; L];
    for (p, f) in parties.iter().zip(states).take(count) {
        for corrupt in &parties[3..] {
            add_mask(&hash::mask(corrupt.key(p.i), &f.label, k as u16, 2560 * L).0, false, &mut sum);
        }
        let z = pack::take(&p.respond(f, &[k as u8, 0]).unwrap(), 23, L);
        (0..L).for_each(|l| ring::add_assign(&mut sum[l], &z[l]));
    }
    norm(&sum)
}

#[test]
fn responses_stay_masked_unless_all_honest_parties_answer_one_view() {
    let parties = signers(&dealt(Pieces::Stock, 3, 5, 0));
    // One honest party is left out, or it sees a second session with the same challenge in this attempt.
    assert!(unmasked(&parties, 2, false) > 4_000_000 && unmasked(&parties, 3, true) > 4_000_000);
    // The control: all three answer one view, and the sum shows at the width of three nonces.
    assert!(unmasked(&parties, 3, false) < 500_000);
}

#[test]
fn a_state_serves_only_the_signer_that_made_it() {
    let parties = signers(&dealt(Pieces::Stock, 3, 5, 0));
    let (same_row, larger) =
        (signers(&dealt(Pieces::Stock, 3, 5, 1)), signers(&dealt(Pieces::Narrow, 7, 10, 2)));
    // Another party, the same party of another key and of a larger group, and, as the control, the owner.
    for (taker, refusal) in [
        (&parties[1], Some(Abort::Refused)),
        (&same_row[0], Some(Abort::Refused)),
        (&larger[0], Some(Abort::Refused)),
        (&parties[0], None),
    ] {
        let (mut states, request) = committed(&parties, 0);
        assert_eq!(taker.reveal(states.remove(0), &request, b"", b"m").err(), refusal);
        let (mut states, seeds) = revealed(&parties, 1, false);
        assert_eq!(taker.flag(states.remove(0), &seeds).err(), refusal);
        let (mut states, k) = flagged(&parties, false);
        assert_eq!(taker.respond(states.remove(0), &[k as u8, 0]).err(), refusal);
    }
}

/// A record that lists the digest of this parcel at place i.
fn listing(record: &[u8], n: usize, i: usize, parcel: &[u8]) -> Vec<u8> {
    let (mut out, at) = (record.to_vec(), record.len() - 32 * (n + 1 - i));
    out[at..at + 32].copy_from_slice(&hash::parcel_digest(parcel));
    out
}

#[test]
fn a_false_record_opens_no_changed_parcel() {
    let d = dealt(Pieces::Stock, 5, 9, 0);
    let load = |record: &[u8], parcel: &[u8]| Signer::load(&d.seeds[4], 5, record, parcel).err();
    // Without the tag, the test of the piece on such parcels would read each coefficient.
    for change in 1..16 {
        let mut parcel = d.parcels[4].clone();
        parcel[KEM] ^= change;
        assert_eq!(load(&listing(&d.record, 9, 5, &parcel), &parcel), Some(Abort::Nobody));
    }
    // A parcel that is cut to a smaller row would drop the masks of honest pairs.
    let end = KEM + PIECE + 32 * 5;
    let parcel = [&d.parcels[4][..end], &d.parcels[4][d.parcels[4].len() - 32..]].concat();
    let mut record = listing(&d.record[..d.record.len() - 32 * 4], 5, 5, &parcel);
    record[..3].copy_from_slice(&[2, 3, 5]);
    assert_eq!(load(&record, &parcel), Some(Abort::Nobody));
    // Another key over the same parcel is refused, and a false digest of another party changes the group's name alone.
    let mut record = d.record.clone();
    record[100] ^= 1;
    assert_eq!(load(&record, &d.parcels[4]), Some(Abort::Nobody));
    assert_eq!(load(&listing(&d.record, 9, 1, b"false"), &d.parcels[4]), None);
}

#[test]
fn a_parcel_opens_only_at_the_place_of_its_party() {
    let d = dealt(Pieces::Stock, 3, 5, 0);
    // A record lists party 2's parcel at place i, where the same seed gives the same shared key and a piece that passes.
    let load = |i: Party| {
        Signer::load(&d.seeds[1], i, &listing(&d.record, 5, i.into(), &d.parcels[1]), &d.parcels[1]).err()
    };
    assert_eq!([1, 3, 4, 5].map(load), [Some(Abort::Nobody); 4]);
    // The control: the parcel opens at place 2.
    assert_eq!(load(2), None);
}

#[test]
fn a_long_piece_under_a_true_tag_is_refused() {
    let d = dealt(Pieces::Stock, 3, 5, 0);
    // A dealer that errs: it tags a parcel whose piece has the given four bits at each place.
    let load = |fill: u8| {
        let shared = ext::decaps(&d.seeds[0], &d.parcels[0][..KEM]);
        let mut hidden = hash::parcel_pad(&shared.0, PIECE + 32 * 5).0.to_vec();
        hidden[..PIECE].iter_mut().for_each(|b| *b ^= fill);
        let tag = hash::parcel_tag(&shared.0, 1, &d.record[..HEAD], &hidden);
        let parcel = [&d.parcels[0][..KEM], &hidden, &tag].concat();
        Signer::load(&d.seeds[0], 1, &listing(&d.record, 5, 1, &parcel), &parcel).err()
    };
    assert_eq!((load(0x77), load(0xbb)), (None, Some(Abort::Nobody)));
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

#[test]
fn accept_bits_on_a_repeated_nonce_show_its_product_with_the_piece() {
    let s = signers(&dealt(Pieces::Narrow, 5, 9, 0)).remove(0);
    let nonce = |k: u64| {
        let (mut y, blocks) = (piece::zero(), hash::nonce(&fixed("token", k), 0, s.g.nonce.blocks()));
        assert!(s.g.nonce.sample(&blocks.0, &mut y.0.one, &mut y.0.two));
        y
    };
    // The test reads the nonce through the inner product of the challenge with this vector.
    let first = nonce(0);
    let turn = |j: usize| piece::shift(&std::array::from_fn(|e| u32::from(e == j)), &s.piece.0);
    let product: Vec<f64> = (0..256).map(|j| accept::weighed(&first.0, &turn(j).0) as f64).collect();
    // The correlation of that vector with the sum of the rejected challenges, less its mean, over 10,000 bits.
    let seen = |repeat: bool| {
        let mut sum = [0.0; 256];
        let admitted = (0..).map(|k| fixed::<64>("label", k));
        let admitted = admitted.map(|b| (b, mldsa::sample::challenge(Set::MlDsa65, &b[..48])));
        let (mut pads, mut other) = (Vec::new(), piece::zero());
        for (k, (label, c)) in admitted.filter(|x| steer::admissible(&x.1)).take(10_000).enumerate() {
            if k % 400 == 0 {
                pads = s.pads(&label, &label).0.0.to_vec();
            }
            let at = 3 * (k % 400);
            let pad = accept::pad(value(&pads, at), value(&pads, at + 1), value(&pads, at + 2));
            if !repeat {
                other = nonce(k as u64 + 1);
            }
            let bit = s.test(if repeat { &first.0 } else { &other.0 }, &c, pad, &label[48..56]);
            for (x, e) in sum.iter_mut().zip(ring::centred(&c)) {
                *x += (0.806 - f64::from(bit)) * f64::from(e);
            }
        }
        dot(&sum, &product) / (dot(&sum, &sum) * dot(&product, &product)).sqrt()
    };
    // The expected value is 0.38 with a repeated nonce and 0 with fresh ones, with an error of 0.06.
    assert!(seen(true) > 0.25 && seen(false).abs() < 0.15);
}
