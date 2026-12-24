//! Three moves behind the rules of proofs/frazil-robust-committees.md.
#![cfg(feature = "lab")]

mod common;
use common::play::{Play, stock};
use common::*;
use frazil_robust::letter::*;
use frazil_robust::{Abort, Approval, Group, Holders, Order, certificate, holder, key_for_claims};
use harness::{Meter, seed::Seeds};
use seed_engine::firm::certificate::{of_account, sign_value};
use seed_engine::firm::claims::{SIGNATURE_BYTES, Signer, Tag};
use seed_engine::firm::spot::Signed;
use seed_engine::firm::tally::Birth;
use seed_engine::firm::{Data, fit};
use seed_engine::fq::F;
use seed_engine::hash::{Digest, digest};
use seed_engine::keys::{Long, Terms};
use seed_engine::program::Ring;
use seed_engine::setup::{self, Setup};
use seed_engine::wire;

/// The digest d of a case, and the digests st, h_0 and h_1 of a tail. A holder tests none of them.
const D: Digest = [1; 64];
const H: Digest = [7; 64];

/// A case of kind 2, on a source that nobody has joined.
fn case(group: &Group) -> Vec<u8> {
    let body = Order { attempts: 2, kits: 2, coins: 1, short: true, late: [1; 32] }.encode();
    let birth = Birth { kid: group.kid, setup: group.setup, preparers: 15, body, held: D, salts: D };
    [&[2, 1, 0][..], &[9; 48], &D, &[3; 32], &birth.encode()].concat()
}

/// A signed tail of prover j on two plain rows in F, with its summary.
fn tail(group: &Group, j: usize, signer: &mut Signer, case: &[u8]) -> (Vec<u8>, Digest) {
    let rows = digest("seed-engine/firm-rows", &[&[3, 1, 1, 2, 0, 0, 0]]);
    let mut out = [&[j as u8, 0, 2][..], &rows, &H, &H, &H, &[0; 32]].concat();
    let length = (case.len() as u32).to_le_bytes();
    let summary = digest("seed-engine/firm-summary", &[&group.kid, &length, case, &out]);
    out.extend(signer.sign(&group.kid, Tag::Summary, &summary, &[]));
    (out, summary)
}

/// The signed value of a holder on an account.
fn sealed(w: &mut World, by: usize, case: &[u8], tail: &[u8]) -> Signed {
    let part = [&[SEAL, 0][..], &join(&[case.to_vec(), Vec::new(), tail.to_vec()])].concat();
    let out = split(&w.parties[by].take(None, &part).unwrap(), 1).unwrap().remove(0);
    Signed { by, values: out[..32].to_vec(), signature: out[32..].to_vec() }
}

/// A process that signs under the key for claims of holder j.
fn signer(group: &Group, j: usize, seeds: Seeds) -> Signer {
    holder::signer(group, j, &seeds.get("claims", j, 0), &[9; 64]).unwrap().0
}

/// On a false account of holder 3, the seed of holder 0 names holder 2 in a certificate that a judge takes.
#[test]
fn a_seed_for_claims_names_an_honest_holder() {
    let seeds = Seeds::Run(8);
    let mut w = World::made(&mut Meter::new(4), 1, Long::Keccak, seeds);
    let (group, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    let case = case(&group);
    let (tail, summary) = tail(&group, 3, &mut signer(&group, 3, seeds), &case);
    let [zero, one, two] = [0, 1, 2].map(|by| sealed(&mut w, by, &case, &tail));
    let holders = common::terms(1, Long::Keccak, seeds).0;
    let judge = |entries: &[Signed]| {
        let b = of_account(3, &summary, &tail[tail.len() - SIGNATURE_BYTES..], &[Ring::F], entries);
        certificate::judge(&group, &terms, &holders, &b)
    };
    assert_eq!(judge(&[zero, one.clone(), two.clone()]), Ok(1 << 3));
    assert_eq!(judge(&[one.clone(), two.clone()]), Err(Abort::Test));

    let points = [Data::decode(Ring::F, 1, &one.values).unwrap(), Data::F(vec![F::ZERO])];
    let mut values = Vec::new();
    wire::put_f(&mut values, &fit::read(&terms, Ring::F, 1, 0b1010, &points, fit::At::Holder(0)).f()[0]);
    let signature = sign_value(&mut signer(&group, 0, seeds), &group.kid, &summary, &[Ring::F], &values);
    assert_eq!(judge(&[Signed { by: 0, values, signature }, one, two]), Ok(1 << 2));
}

/// The first List of a letter spends the approval, whatever set a later one names.
#[test]
fn the_first_of_two_lists_spends_the_approval() {
    let mut w = World::dealt(1, Seeds::Run(2), true);
    w.coins = 2;
    let [attempts, kits, coins] = stock(&mut w);
    let list = |signers, i: usize| {
        let play = Play::new(&w, signers, b"m", coins[i], &[(attempts[i], kits[i])]);
        open(&play.out).unwrap().remove(0)
    };
    let letter = seal(&[list(0b1101, 0), list(0b0111, 1)]);
    let mut approval = Approval::new(w.parties[0].group(), b"", b"m");
    let answers = split(&w.parties[0].answer(1 << 40, &mut approval, &letter).unwrap(), 2).unwrap();
    assert!(!answers[0].is_empty() && answers[1].is_empty() && approval.is_none());
}

/// A holder tests its own place alone, and the engine's call tests no key for claims.
#[test]
fn a_set_up_tests_the_own_place() {
    let (home, away) = (Seeds::Run(1), Seeds::Run(2));
    let (kem, first, second) = (home.get("kem", 0, 0), home.get("claims", 0, 0), home.get("claims", 0, 1));
    let (mut kems, mut keys) = (kems(1, away), claims(1, away));
    kems[0] = setup::kem_key(&kem);
    let on = |keys: &[Vec<u8>]| {
        let holders = Holders::new(&setup::holders(&kems).unwrap(), keys).unwrap();
        let terms = Terms { n: 4, f: 1, holders: holders.digest(), long: Long::Keccak, slots: 2 };
        (holders, terms)
    };

    let (holders, terms) = on(&keys);
    assert_eq!(holders.set_up((&terms, 0), &kems, (&kem, &first), &[3; 64]).err(), Some(Abort::Order));
    let listed: Vec<u8> =
        keys.iter().flat_map(|k| [&(k.len() as u32).to_le_bytes()[..], k].concat()).collect();
    let inner = digest("frazil-robust/claims", &[&listed]);
    assert!(Setup::firm(&terms, 0, (&kems, &inner), &kem, &[3; 64]).is_ok());

    keys[0] = key_for_claims(&second).unwrap();
    keys[1] = key_for_claims(&first).unwrap();
    let (holders, terms) = on(&keys);
    assert!(holders.set_up((&terms, 0), &kems, (&kem, &second), &[3; 64]).is_ok());
}
