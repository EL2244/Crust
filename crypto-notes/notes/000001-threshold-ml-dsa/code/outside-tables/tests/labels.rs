//! Inputs of hashes once more, from the text of the specification and the stored forms.
mod common;

use common::{generate, set_up};
use frazil::key::GROUP_BYTES;
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use outside_tables::Helper;
use outside_tables::pairs::{self, Pairing, Pairs};
use outside_tables::profile::Profile;
use outside_tables::view::{self, Name};
use seed_engine::hash::{self, Key};
use seed_engine::keys::Long;
use seed_engine::{setup, wire};

/// The run and the key with party l, from the stored form.
fn stored(pairs: &Pairs, l: usize) -> (Vec<u8>, Key) {
    let b = pairs.encode();
    (b[134..198].to_vec(), b[198 + 32 * l..][..32].try_into().unwrap())
}

#[test]
fn an_echo_names_the_run_and_both_ends() {
    let p = Profile::row(3, 1, 2, 2).unwrap();
    let key = |j: usize| setup::kem_key(&[j as u8 + 1; 64]);
    let (kems, engine): (Vec<_>, Vec<_>) = ((0..5).map(key).collect(), (5..8).map(key).collect());
    let first = |j: usize| Pairing::new(&p, j, (&kems, &engine), &[j as u8 + 1; 64], &[9; 64]).unwrap();
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..5).map(first).unzip();
    for round in 1..pairs::ROUNDS {
        let replies = pairs::relay(&p, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(s, b)| s.step(b).unwrap()).unzip();
    }
    let replies = pairs::relay(&p, pairs::ROUNDS, &sent).unwrap();
    for (j, s) in states.into_iter().enumerate() {
        let pairs = s.finish(&replies[j]).unwrap();
        let echo = |l: usize| {
            let (run, k) = stored(&pairs, l);
            hash::short(&k, "frazil-outside/pairs-echo", &[&[&run[..], &[j as u8, l as u8]].concat()])
        };
        assert!(sent[j] == (0..5).filter(|&l| l != j).flat_map(echo).collect::<Vec<_>>());
    }
}

#[test]
fn enrolment_and_shift_name_the_key() {
    let (p, mut m, seeds) = (Profile::row(3, 1, 3, 2).unwrap(), Meter::new(6), Seeds::Run(1));
    let (pairs, mut keys) = set_up(&mut m, &p, Long::Aes, seeds).unwrap();
    let mut shares = (0..8).find_map(|run| generate(&mut m, (&pairs, &keys), (seeds, run)).ok()).unwrap().0;
    // The senders for the holders 0 and 2 start at helper 5 modulo 3.
    let (signers, a) = (0b101u64, 2);
    let (share, record) = (shares[a].encode(), shares[a].record().clone());
    let tie = &share[GROUP_BYTES + 1..][..64];
    let kid = hash::digest("frazil-outside/kid", &[&[&record.group().kid[..], tie].concat()]);
    let mut row = wire::take_residues(&share[GROUP_BYTES + 161..][..3680], 1280).unwrap();
    for j in [3, 5] {
        let ((run, k), mut r) = (stored(&pairs[a], j), vec![0; 1280]);
        let layer =
            hash::short(&k, "frazil-outside/layer", &[&[&kid[..], &run, &[a as u8, j as u8]].concat()]);
        let name = [&kid[..], &signers.to_le_bytes(), &[4, a as u8, j as u8]].concat();
        hash::residues(&mut hash::prf(&layer, "frazil-outside/enrol", &[&name]), &mut r);
        row.iter_mut().zip(r).for_each(|(x, r)| *x = ring::sub(*x, r));
    }
    let helper = Helper::new(shares.remove(a), keys.remove(a), &pairs[a]).unwrap();
    assert!(wire::take_residues(&helper.enrol(signers).unwrap()[..3680], 1280).unwrap() == row);
    let coin = Name { rid: [7; 64], kind: view::COIN, index: 258 };
    let want = [&kid[..], &[7; 64], &[2, 2, 1], &[8; 64]].concat();
    assert_eq!(view::coin(&record, &coin, &[8; 64]), want);
}
