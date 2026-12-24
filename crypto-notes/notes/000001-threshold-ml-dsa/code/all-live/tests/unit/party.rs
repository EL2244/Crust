//! What a mask that serves twice gives away. The public calls do not allow this, so the tests call the inner step.
use super::*;
use crate::params::{Pieces, Row};
use harness::seed::fixed;
use mldsa::{Q, Set};

fn signer() -> Signer {
    let row = Row::find(Pieces::Narrow, 5, 9).unwrap();
    let seeds: Vec<[u8; 64]> = (0..9).map(|i| fixed("party", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) = crate::dealer::deal(&row, &keys, &fixed("dealer", 0)).unwrap();
    Signer::load(&seeds[2], 3, &record, &parcels[2]).unwrap()
}

fn challenge(k: u64) -> Poly {
    mldsa::sample::challenge(Set::MlDsa65, &fixed::<48>("challenge", k))
}

fn difference(a: &Poly, b: &Poly) -> Poly {
    let mut d = *a;
    ring::sub_assign(&mut d, b);
    d
}

/// a / b in the ring, for b a unit.
fn quotient(a: &Poly, b: &Poly) -> SignedPoly {
    let (mut a, mut b) = (*a, *b);
    ring::ntt(&mut a);
    ring::ntt(&mut b);
    let inverse = |x: u32| {
        (0..23).rev().fold(1, |r, bit| {
            let square = ring::mul(r, r);
            if (Q - 2) >> bit & 1 == 1 { ring::mul(square, x) } else { square }
        })
    };
    let mut out = std::array::from_fn(|j| ring::mul(a[j], inverse(b[j])));
    ring::intt(&mut out);
    ring::centred(&out)
}

#[test]
fn a_mask_and_a_nonce_that_serve_two_challenges_give_the_piece() {
    let s = signer();
    let (state, _) = s.commit(&fixed("fresh", 0)).unwrap();
    let (y, c, d) = (&state.nonces[0].0, challenge(0), challenge(1));
    let guess = |first: &Digest, second: &Digest| -> Vec<SignedPoly> {
        let (a, b) = (s.response(first, 0, &c, y), s.response(second, 0, &d, y));
        (0..L).map(|l| quotient(&difference(&a.0[l], &b.0[l]), &difference(&c, &d))).collect()
    };
    let (label, other) = (fixed("label", 0), fixed("label", 1));
    assert!(guess(&label, &label) == s.piece.0.one);
    // The control: another challenge comes with another label, and the same steps give noise.
    assert!(guess(&label, &other).iter().all(|p| ring::signed_norm(p) > 1_000_000));
}

#[test]
fn a_mask_that_serves_two_attempts_shows_one_party_alone() {
    let s = signer();
    let (state, _) = s.commit(&fixed("fresh", 1)).unwrap();
    let label = fixed("label", 0);
    let gap = |second: usize| {
        let a = s.response(&label, 0, &challenge(0), &state.nonces[0].0);
        let b = s.response(&label, second, &challenge(1), &state.nonces[1].0);
        (0..L).map(|l| ring::norm(&difference(&a.0[l], &b.0[l]))).max().unwrap()
    };
    // Under one mask the difference is that of two bare responses, at the width of two nonces.
    assert!(gap(0) < 400_000);
    assert!(gap(1) > 4_000_000);
}

#[test]
fn a_list_of_attempts_has_one_or_two_rising_numbers() {
    assert_eq!(wanted(&[3, 0], 8), Some(vec![3]));
    assert_eq!(wanted(&[3, 0, 7, 0], 8), Some(vec![3, 7]));
    assert_eq!(wanted(&[0, 1], 257), Some(vec![256]));
    for bad in [&[][..], &[3], &[8, 0], &[3, 0, 3, 0], &[4, 0, 3, 0], &[1, 0, 2, 0, 3, 0], &[0, 1]] {
        assert_eq!(wanted(bad, 8), None);
    }
}

#[test]
fn the_dealer_draws_again_after_a_failed_test() {
    let row = Row::find(Pieces::Stock, 3, 5).unwrap();
    let seeds: Vec<[u8; 64]> = (0..5).map(|i| fixed("party", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let fails = |seed: &[u8; 64]| {
        let dealt = hash::dealing(seed, &row.name(), &keys);
        (1..6).any(|i| !piece::passes(&row, &piece::draw(&row, &dealt.0, i, 0).0))
    };
    let seed = (0..1000).map(|k| fixed("again", k)).find(fails).unwrap();
    let (record, parcels) = crate::dealer::deal(&row, &keys, &seed).unwrap();
    assert!((0..5).all(|i| Signer::load(&seeds[i], i as Party + 1, &record, &parcels[i]).is_ok()));
    // A party opens no parcel but its own, and has a number in the group.
    let load = |i: Party, parcel: usize| Signer::load(&seeds[0], i, &record, &parcels[parcel]).err();
    assert_eq!((load(1, 0), load(1, 1), load(2, 1)), (None, Some(Abort::Coordinator), Some(Abort::Nobody)));
    assert_eq!((load(0, 0), load(6, 0)), (Some(Abort::Refused), Some(Abort::Refused)));
}

#[test]
fn each_pick_passes_the_filter() {
    let s = signer();
    let (state, _) = s.commit(&fixed("fresh", 2)).unwrap();
    let w = piece::image(&s.g.key.a, &state.nonces[0].0);
    let picks = (0..40).map(|k| steer::steer(&s.g.steer, s.g.row.hidden, &fixed("mu", k), &w.0).unwrap());
    assert!(picks.into_iter().all(|p| steer::admissible(&p.c)));
    // The control: about three challenges in ten fail the filter.
    assert!((5..20).contains(&(0..40).filter(|&k| !steer::admissible(&challenge(k))).count()));
}

/// Whether an attempt gives a signature if all parties answer it, whatever their tests say. The tests move the summed
/// response by a tenth of a deviation in one direction of 2,816, which this leaves out.
fn fits(parties: &[Signer], k: u64) -> bool {
    let (g, bits) = (&parties[0].g, parties[0].g.row.bits);
    let (mut cells, mut z, seeds) = (vec![[0; 256]; K], vec![[0; 256]; L], vec![0; 48 * parties.len()]);
    for s in parties {
        let mut y = piece::zero();
        let blocks = hash::nonce(&fixed("fit", k), s.i, g.nonce.blocks());
        assert!(g.nonce.sample(&blocks.0, &mut y.0.one, &mut y.0.two));
        let mut w = piece::image(&g.key.a, &y.0);
        w.0.iter_mut().for_each(|p| padded::high(bits, p));
        padded::add(&w.0, bits, &mut cells);
        let pad = hash::commit_pad(&g.gid, s.i, &[0; 48], 0, g.row.padded_len());
        padded::add(&pack::take(&pad.0, bits, K), bits, &mut cells);
        (0..L).for_each(|l| ring::add_assign(&mut z[l], &ring::lifted(&y.0.one[l])));
    }
    let mut sum = vec![0; g.row.padded_len()];
    pack::put(&cells, bits, &mut sum, 0);
    let w = padded::open(g, &sum, &seeds, 0, 1);
    let Some(p) = steer::steer(&g.steer, g.row.hidden, &fixed("mu", k), &w) else { return false };
    for l in 0..L {
        ring::add_assign(&mut z[l], &steer::offset(p.offset)[l]);
        for s in parties {
            ring::add_assign(&mut z[l], &ring::lifted(&ring::challenge_times(&p.c, &s.piece.0.one[l])));
        }
    }
    g.key.assemble(&p.hash, &z, &p.w1, &mut [0; 3309])
}

/// How many of 4,000 sums on 20 keys fit the format.
fn fitting(kind: Pieces, t: u16, n: u16) -> usize {
    let row = Row::find(kind, t, n).unwrap();
    let seeds: Vec<[u8; 64]> = (0..n).map(|i| fixed("party", i.into())).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let mut good = 0;
    for key in 0..20 {
        let (record, parcels) = crate::dealer::deal(&row, &keys, &fixed("dealer", key)).unwrap();
        let load = |i: u16| Signer::load(&seeds[i as usize], i + 1, &record, &parcels[i as usize]).unwrap();
        let parties: Vec<Signer> = (0..n).map(load).collect();
        good += (0..200).filter(|k| fits(&parties, 200 * key + k)).count();
    }
    good
}

/// The counts that calc/all-live/sessions.py reads. check.sh runs this test, and WRITE_VECTORS=1 writes the file anew:
/// cargo test --release -p all-live --lib share_of_sums -- --ignored
#[test]
#[ignore = "some minutes of processor time"]
fn the_share_of_sums_that_fit_the_format() {
    let narrow = [(5, 9), (7, 10), (11, 15), (13, 19), (17, 25)].map(|c| (Pieces::Narrow, "narrow", c));
    let stock = [(3, 5), (4, 7), (5, 9), (7, 10)].map(|c| (Pieces::Stock, "stock", c));
    let head = "Of 4,000 sums of responses on 20 dealt keys, those that fit the format. calc/all-live/_rows.py reads this file.";
    let mut v = harness::Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/fit.txt"), head);
    std::thread::scope(|s| {
        let start =
            |(kind, name, (t, n))| (format!("{name} {t} of {n}"), s.spawn(move || fitting(kind, t, n)));
        let runs: Vec<_> = narrow.into_iter().chain(stock).map(start).collect();
        runs.into_iter().for_each(|(name, run)| v.text(&name, &run.join().unwrap().to_string()));
    });
    v.finish();
}

#[test]
fn each_listed_attempt_needs_its_accept_bit() {
    let bits = [1, 0, 1];
    assert!(accepted(&bits, &[0, 2]) && !accepted(&bits, &[1, 2]) && !accepted(&bits, &[0, 1]));
}
