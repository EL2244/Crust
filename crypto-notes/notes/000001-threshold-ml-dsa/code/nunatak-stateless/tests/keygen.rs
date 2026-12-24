//! Key generation with no trusted party, driven through harness::Meter with four parties: an honest run ends with
//! keys in the long form, whose pieces sum to a key of FIPS 204's form that signs under the public key, whose
//! key tags are those of the definition, and which sign through the stateless signer's coordinator; and the count
//! of rounds.
mod common;

use common::{CALM, World, four_triples, named, run_keygen, unnamed_parties};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::encode::{SecretParts, pk_decode, sk_encode};
use mldsa::ring::{add, centre, from_signed};
use mldsa::{MAX_K, MAX_L, Set};
use nunatak_stateless::keys::{Keys, PIECE_LEN, givers};
use nunatak_stateless::tags;
use zeroize::Zeroizing;

/// The four parties' stored keys of a run, decoded.
fn decoded(stored: &[Zeroizing<Vec<u8>>]) -> Vec<Keys> {
    let mut out = Vec::new();
    for i in 0..4 {
        out.push(Keys::decode(&stored[i]).expect("stored keys decode"));
    }
    out
}

/// The key that the pieces sum to, centred, after checking that all holders of a piece or seed agree, and all
/// parties on kd and the public key.
fn summed(keys: &[Keys]) -> Vec<i32> {
    for j in 0..4 {
        for i in 0..4 {
            if i != j {
                assert_eq!(keys[i].pieces[j], keys[(j + 1) % 4].pieces[j], "piece {j}");
                assert_eq!(keys[i].seeds[j], keys[(j + 1) % 4].seeds[j], "seed {j}");
                assert_eq!(keys[i].pair[j], keys[j].pair[i], "pair key of {i} and {j}");
                assert_ne!(keys[i].pair[j], [0; 32]);
            }
        }
        assert_eq!((keys[j].kd, &keys[j].pk, &keys[j].t0), (keys[0].kd, &keys[0].pk, &keys[0].t0));
    }
    let mut s = Vec::new();
    for c in 0..PIECE_LEN {
        let mut sum = 0;
        for j in 0..4 {
            sum = add(sum, keys[(j + 1) % 4].pieces[j][c]);
        }
        s.push(centre(sum));
    }
    s
}

/// A stock secret key of FIPS 204 for s, the public key and t0, with a key K of the test's own.
fn secret_key(s: &[i32], pk: &[u8], t0: &[i32]) -> Vec<u8> {
    let set = Set::MlDsa65;
    let mut parts = SecretParts {
        rho: [0; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    let mut t1 = [[0; 256]; MAX_K];
    parts.rho = pk_decode(set, pk, &mut t1);
    for c in 0..PIECE_LEN {
        let x = from_signed(s[c]);
        if c < 1280 { parts.s1[c / 256][c % 256] = x } else { parts.s2[(c - 1280) / 256][c % 256] = x }
    }
    for i in 0..1536 {
        parts.t0[i / 256][i % 256] = from_signed(t0[i]);
    }
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    sk
}

/// Checks a generated key: short coefficients, one stock signature that verifies under pk, key tags of
/// the definition, and gives chi^2 of its coefficients on nine values.
fn check_key(keys: &[Keys]) -> f64 {
    let s = summed(keys);
    let mut counts = [0u32; 9];
    for c in 0..PIECE_LEN {
        assert!((-4..=4).contains(&s[c]), "coefficient {c}: {}", s[c]);
        counts[(s[c] + 4) as usize] += 1;
    }
    let sk = secret_key(&s, &keys[0].pk, &keys[0].t0);
    let mut sig = vec![0; Set::MlDsa65.sig_len()];
    assert!(mldsa::sign(Set::MlDsa65, &sk, b"", b"stock", &[1; 32], &mut sig));
    harness::stock::assert_verifies(&keys[0].pk, b"", b"stock", &sig);
    for me in 0..4 {
        for w in 0..4 {
            if w != me {
                let (chi, masks) =
                    tags::lasting(&keys[(me + 1) % 4].seeds[me], &keys[0].kd, keys[0].rules, w);
                let truth = tags::key_tags(&chi, &masks, &keys[me].pieces[w]);
                for g in givers(me, w) {
                    assert!(keys[me].key_tags[w][g] == truth, "key tags of {me} for {w} from {g}");
                }
            }
        }
    }
    let mean = PIECE_LEN as f64 / 9.0;
    let mut chi2 = 0.0;
    for v in 0..9 {
        chi2 += (counts[v] as f64 - mean).powi(2) / mean;
    }
    chi2
}

#[test]
fn an_honest_run_gives_keys_that_sign() {
    let mut meter = Meter::new(4);
    let mut world = World::keygen(&mut meter, Seeds::Fixed("keygen honest"));
    let keys = decoded(&world.stored);
    let chi2 = check_key(&keys);
    // Nine values and 2816 coefficients: chi^2 on 8 degrees of freedom passes 26.1 with chance 0.001.
    assert!(chi2 < 26.1, "chi^2 {chi2}");
    let tally = meter.of(Phase::Keygen).clone();
    assert_eq!(tally.rounds, 9 + 1, "the rounds of requests and the last delivery");
    let busiest = *tally.sent.iter().max().unwrap();
    let received = *tally.received.iter().max().unwrap();
    println!(
        "keygen: rounds {}, bytes sent by the busiest party {busiest}, received {received}",
        tally.rounds
    );
    let (sig, _) =
        world.sign(&mut meter, b"", b"after key generation", CALM, &four_triples()).expect("a signature");
    harness::stock::assert_verifies(&world.pk, b"", b"after key generation", &sig);
}

#[test]
fn two_purposes_give_two_keys() {
    // Identities and fresh bytes are the same, and the task alone differs.
    let run = |task: &[u8]| {
        let (purpose, parties) = unnamed_parties(Seeds::Fixed("keygen one"), task);
        let mut parties: Vec<_> = parties.into_iter().map(named).collect();
        run_keygen(&mut Meter::new(4), &purpose, &mut parties)
    };
    let (one, two) = (run(b"one"), run(b"two"));
    assert!(run(b"one").stored == one.stored);
    assert!(one.done && two.done);
    let (a, b) = (decoded(&unwrap_all(&one.stored)), decoded(&unwrap_all(&two.stored)));
    assert_ne!(a[0].pk, b[0].pk);
    assert_ne!(a[0].kd, b[0].kd);
}

/// The stored keys of all four parties.
fn unwrap_all(stored: &[Option<Zeroizing<Vec<u8>>>]) -> Vec<Zeroizing<Vec<u8>>> {
    let mut out = Vec::new();
    for i in 0..4 {
        out.push(stored[i].clone().expect("keys of every party"));
    }
    out
}
