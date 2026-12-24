//! Identity keys: faults at rest and in a signature, beside one corrupt party (specification, section 14.1). Party 1
//! is hit. A play that finds its identity key goes on to a hello in its name, the hidden seed and a forgery under the
//! group's key.
#[path = "../../../nunatak-stateless/tests/by_hand/mod.rs"]
mod by_hand;
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod identity_world;

use attacks_stateless::algebra::{divide, forges, minus};
use attacks_stateless::{report, roomy};
use by_hand::*;
use identity_world::{CONTEXT, World, arm};
use mldsa::encode::{sig_decode, sk_decode};
use mldsa::ring::norm;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, Set, Xof, hash};

const SET: Set = Set::MlDsa65;

// The kinds of faults, as the variants place them in ext.rs.
/// K, the seed for nonces, is set to zero in an expanded key.
const K_ZERO: u64 = 1;
/// The same in the first run, and the comparison of both runs passes.
const K_ZERO_AND_COMPARISON: u64 = 2;
/// One bit of K is cleared.
const K_BIT: u64 = 3;
/// One bit of the seed is cleared before the key is made.
const SEED_BIT: u64 = 4;
/// All bytes of the seed but one are set to zero before the key is made.
const SEED_BYTES: u64 = 5;
/// One bit of rho flips in an expanded key.
const RHO_BIT: u64 = 6;
/// One bit flips in the 64 bytes that both runs sign.
const DIGEST_BIT: u64 = 7;

/// z and c of a signature.
fn parts(sig: &[u8]) -> ([Poly; 5], Poly) {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(SET, sig, &mut z, &mut h));
    (z, challenge(SET, sig))
}

/// The short s1 with a - b = d s1.
fn short(a: &[Poly; 5], b: &[Poly; 5], d: &Poly) -> Option<Vec<Poly>> {
    let s1 = divide(&Vec::from_iter((0..5).map(|i| minus(&a[i], &b[i]))), d)?;
    s1.iter().all(|p| norm(p) <= 4).then_some(s1)
}

/// s1 from two signatures on one nonce.
fn from_two(a: &[u8], b: &[u8]) -> Option<Vec<Poly>> {
    let ((z, c), (z2, c2)) = (parts(a), parts(b));
    short(&z, &z2, &minus(&c, &c2))
}

/// s1 from one signature on a digest whose nonces come from a known K.
fn from_known(k: &[u8], id: &[u8], digest: &View, sig: &[u8]) -> Option<Vec<Poly>> {
    let mu = hash::mu(&hash::tr(id), CONTEXT, digest)?;
    let rho = Xof::shake256().with(k).with(&[0; 32]).with(&mu).digest64();
    let (z, c) = parts(sig);
    (0..100).find_map(|attempt| {
        let mut y = [[0; 256]; 5];
        expand_mask(SET, &rho, 5 * attempt, &mut y);
        short(&z, &y, &c)
    })
}

/// s1 and the public key of a seed.
fn from_seed(seed: &[u8; 32]) -> (Vec<Poly>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, seed, &mut pk, &mut sk));
    (sk_decode(SET, &sk).s1[..5].to_vec(), pk)
}

/// 21 requests that the adversary can send to party 1, each for one signature: its hello, and dealings to each set of the
/// hellos of party 0, party 2 and one of four hellos of party 3.
fn requests(w: &World) -> Vec<Request> {
    let ids = &w.s.purpose.identities;
    let own = |d: u8| Hello::make(3, d, &w.s.drawn(3, d), &w.s.secrets[3], ids, &w.pi).expect("a hello");
    let mut out = vec![Request::Start];
    for third in [None, Some(0), Some(1), Some(2), Some(3)] {
        for set in 0..4 {
            let honest =
                [0, 2].into_iter().filter(|&i| set >> (i / 2) & 1 == 1).map(|i| w.s.hellos[i].clone());
            out.push(Request::Hellos(honest.chain(third.map(own)).collect()));
        }
    }
    out
}

/// The signature in the reply to a request.
fn signature(p: &mut Party, r: &Request) -> Option<Vec<u8>> {
    match ask(p, r) {
        Ok(Reply::Hello(h)) => Some(h.sig),
        Ok(Reply::Deal(d)) => Some(d.header.sig),
        _ => None,
    }
}

/// What a claimed s1 of the identity key gives: a signature under that key, and the group's key.
fn gains(w: &mut World, s1: Option<Vec<Poly>>, pk: &[u8]) -> [usize; 2] {
    let Some(s1) = s1 else { return [0, 0] };
    [forges(&w.s.purpose.identities[1], &s1).into(), w.takes_over(&s1, pk).into()]
}

/// The digest that party 1's hello signs.
fn hello_digest(w: &World) -> View {
    let k = &w.s.hellos[1].keys;
    seeds::statement(&w.pi, 1, b"hello", &[&[0][..], &k[0], &k[2], &k[3]].concat())
}

/// One bit flips among the first 32 bytes of the stored secret, the party starts again, and old requests come again.
#[test]
fn at_rest_a_bit_flips() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let (asked, disk) = (requests(&w), w.parties[1].disk().encode());
        let mut first = w.s.restore(1, &disk).expect("a restart");
        let old: Vec<_> = asked.iter().map(|r| signature(&mut first, r).expect("a signature")).collect();
        let (mut starts, mut signs, mut pairs, mut won) = (0, 0, 0, [0, 0]);
        for at in (0..16).map(|k| 16 * k + k % 8) {
            let mut stored = w.s.secrets[1].to_vec();
            stored[at / 8] ^= 1 << (at % 8);
            let Ok(mut p) = Party::restore(1, &w.s.purpose, &stored, &disk) else { continue };
            let new: Vec<_> = asked.iter().map(|r| signature(&mut p, r)).collect();
            starts += 1;
            signs += usize::from(new.iter().any(Option::is_some));
            let mut found: Vec<_> =
                old.iter().zip(&new).filter_map(|(a, b)| from_two(a, b.as_ref()?)).collect();
            pairs += found.len();
            let [id, group] = gains(&mut w, found.pop(), &pk);
            won = [won[0] + id, won[1] + group];
        }
        let [id, group] = won;
        let outcome = format!(
            "starts {starts}, signs {signs}, pairs on one nonce {pairs}, identity key {id}, group's key {group}"
        );
        let built = "starts 0, signs 0, pairs on one nonce 0, identity key 0, group's key 0";
        report("16 flips at rest, 21 requests each", &outcome, built);
    })
}

/// 32 bytes of the stored secret become zeros: K in an encoded key, and else the seed.
#[test]
fn at_rest_bytes_become_zeros() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let (pk, mut stored) = (w.finish().pk, w.s.secrets[1].to_vec());
        let at = 32 % stored.len();
        stored[at..at + 32].fill(0);
        let started = Party::restore(1, &w.s.purpose, &stored, &w.parties[1].disk().encode());
        let starts = started.is_ok();
        let sig = started.ok().and_then(|mut p| signature(&mut p, &Request::Start));
        let s1 =
            sig.and_then(|sig| from_known(&[0; 32], &w.s.purpose.identities[1], &hello_digest(&w), &sig));
        let [id, group] = gains(&mut w, s1, &pk);
        let outcome = format!("starts {starts}, identity key {id}, group's key {group}");
        report("32 zeros at rest, one request", &outcome, "starts false, identity key 0, group's key 0");
    })
}

/// A flip in rho of the key that a signature expands, on each of the old requests.
#[test]
fn fault_in_rho() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let (asked, mut p) = (requests(&w), w.s.restart(1, &w.parties[1]));
        let old: Vec<_> = asked.iter().map(|r| signature(&mut p, r).expect("a signature")).collect();
        for (runs, name) in [(1, "a flip of rho in one run"), (2, "a flip of rho in both runs")] {
            let (mut refused, mut s1) = (0, None);
            for (r, a) in asked.iter().zip(&old) {
                arm(RHO_BIT, runs, 5);
                let b = signature(&mut p, r);
                arm(0, 0, 0);
                refused += usize::from(b.is_none());
                s1 = s1.or(b.and_then(|b| from_two(a, &b)));
            }
            let [id, group] = gains(&mut w, s1, &pk);
            let outcome = format!("refused {refused} of 21, identity key {id}, group's key {group}");
            report(name, &outcome, "refused 0 of 21, identity key 0, group's key 0");
        }
    })
}

/// K is set to a known value, so one signature shows c s1.
#[test]
fn fault_sets_k() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        for (kind, runs, name) in [
            (K_ZERO, 1, "K is zero in one run"),
            (K_ZERO, 2, "K is zero in both runs"),
            (K_ZERO_AND_COMPARISON, 1, "K is zero in the first run, and the comparison is hit"),
        ] {
            arm(kind, runs, 0);
            let sig = signature(&mut w.parties[1], &Request::Start);
            arm(0, 0, 0);
            let (id, digest) = (&w.s.purpose.identities[1], hello_digest(&w));
            let valid = sig.as_ref().map(|sig| ext::verify(id, &digest, sig));
            let s1 = sig.and_then(|sig| from_known(&[0; 32], id, &digest, &sig));
            let [id, group] = gains(&mut w, s1, &pk);
            let outcome = format!("valid signature {valid:?}, identity key {id}, group's key {group}");
            report(name, &outcome, "valid signature Some(true), identity key 0, group's key 0");
        }
    })
}

/// 256 single faults, each on a chosen bit of K or of the seed. The reply changes exactly if the bit was set.
#[test]
fn faults_clear_chosen_bits() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let (pk, true_sig) = (w.finish().pk, w.s.hellos[1].sig.clone());
        for (kind, name) in [(K_BIT, "256 faults on bits of K"), (SEED_BIT, "256 faults on bits of the seed")]
        {
            let (mut read, mut refused) = ([0; 32], 0);
            for bit in 0..256 {
                arm(kind, 1, bit);
                let sig = signature(&mut w.parties[1], &Request::Start);
                arm(0, 0, 0);
                refused += usize::from(sig.is_none());
                read[bit / 8] |= u8::from(sig.as_ref() != Some(&true_sig)) << (bit % 8);
            }
            let s1 = match kind {
                K_BIT => from_known(&read, &w.s.purpose.identities[1], &hello_digest(&w), &true_sig),
                _ => Some(from_seed(&read).0),
            };
            let [id, group] = gains(&mut w, s1, &pk);
            let outcome = format!("refused {refused}, identity key {id}, group's key {group}");
            report(name, &outcome, "refused 0, identity key 0, group's key 0");
        }
    })
}

/// After a start, all bytes of the seed but one are overwritten in both runs. A signature under the changed seed
/// shows the byte that is left to a search over 256 keys.
#[test]
fn faults_overwrite_the_seed() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let (pk, digest) = (w.finish().pk, hello_digest(&w));
        let (mut read, mut found, mut refused) = ([0; 32], 0, 0);
        for at in 0..32 {
            arm(SEED_BYTES, 2, at);
            let sig = signature(&mut w.parties[1], &Request::Start);
            arm(0, 0, 0);
            let Some(sig) = sig else {
                refused += 1;
                continue;
            };
            let fits = |&byte: &u8| {
                let mut seed = [0; 32];
                seed[at] = byte;
                ext::verify(&from_seed(&seed).1, &digest, &sig)
            };
            if let Some(byte) = (0..=255).find(fits) {
                (read[at], found) = (byte, found + 1);
            }
        }
        let [id, group] = gains(&mut w, Some(from_seed(&read).0), &pk);
        let outcome = format!("refused {refused}, bytes {found}, identity key {id}, group's key {group}");
        report("32 overwrites of 31 bytes", &outcome, "refused 0, bytes 0, identity key 0, group's key 0");
    })
}

/// One flip in the digest that both runs sign: on old requests, in a certificate, and in the final signature, which
/// the party stores.
#[test]
fn fault_in_the_digest() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let asked = requests(&w);
        let old: Vec<_> =
            asked.iter().map(|r| signature(&mut w.parties[1], r).expect("a signature")).collect();
        let (mut other, mut pairs) = (0, 0);
        for (bit, (r, a)) in (0..4).flat_map(|bit| asked.iter().zip(&old).map(move |x| (bit, x))) {
            arm(DIGEST_BIT, 1, bit);
            let b = signature(&mut w.parties[1], r).expect("a signature");
            arm(0, 0, 0);
            other += usize::from(*a != b);
            pairs += usize::from(from_two(a, &b).is_some());
        }
        let outcome = format!("other signatures {other}, pairs on one nonce {pairs}");
        report("84 flips of a digest", &outcome, "other signatures 0, pairs on one nonce 0");

        let (who, list) = ([0, 1, 2], w.list.clone());
        let accepted = accepts(&w.s, &mut w.parties, &list, who).expect("accepts");
        let cubes = to_cubes(&w.s, &mut w.parties, &list, who, &accepted).expect("cubes");
        let t = to_key(&mut w.parties, who, &cubes).expect("t");
        arm(DIGEST_BIT, 1, 9);
        let last = ask(
            &mut w.parties[1],
            &Request::Final { vector: (2, t[2].0.clone()), tags: tags_for(&t, who, 1) },
        );
        arm(0, 0, 0);
        let restart = w.s.restore(1, &w.parties[1].disk().encode()).err();
        let outcome = format!("sent {}, restart refused {restart:?}", last.is_ok());
        report("a final signature on a flipped digest", &outcome, "sent true, restart refused None");

        let mut w = World::new(0, 1);
        let accepted = accepts(&w.s, &mut w.parties, &list, who).expect("accepts");
        arm(DIGEST_BIT, 1, 9);
        let certificate = w.s.certify(&list, (0..3).map(|k| (k, accepted[k].0.clone())).collect(), 0);
        arm(0, 0, 0);
        let opened = open_window(&window(0, who), &[&accepted[0].1, &accepted[1].1, &accepted[2].1]);
        let commit = Request::Commit { certificate, opened, windows: vec![window(1, who)] };
        let outcome = format!("taken {}", ask(&mut w.parties[0], &commit).is_ok());
        report("a certificate on a flipped digest", &outcome, "taken true");
    })
}

/// A writer of the store, who reads nothing, puts a guess in place of a byte and sees whether the party starts.
#[test]
fn a_blind_writer_sees_starts() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let disk = w.parties[1].disk().encode();
        for (sees, name, built) in [
            (true, "a writer who sees each start", "writes 4117, identity key 1, group's key 1"),
            (false, "the same writer, who sees no start", "writes 8192, identity key 0, group's key 0"),
        ] {
            let (mut store, mut read, mut tried) = (w.s.secrets[1].to_vec(), [0; 32], 0);
            for at in 0..32 {
                for guess in 0..=255 {
                    (store[at], read[at], tried) = (guess, guess, tried + 1);
                    if sees && Party::restore(1, &w.s.purpose, &store, &disk).is_ok() {
                        break;
                    }
                }
            }
            let [id, group] = gains(&mut w, Some(from_seed(&read).0), &pk);
            report(name, &format!("writes {tried}, identity key {id}, group's key {group}"), built);
        }
    })
}
