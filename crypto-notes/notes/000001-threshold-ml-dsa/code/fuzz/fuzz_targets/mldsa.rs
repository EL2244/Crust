//! ML-DSA verification against three outside libraries and, at ML-DSA-65, the check of plain lists.
#![no_main]
use harness::stock::{self, Signer};
use mldsa::encode::{pack_centred, unpack_centred};
use mldsa::hash::{commitment_hash, mu};
use mldsa::params::{MAX_K, MAX_L, Set};
use mldsa::verify::{PublicKey, verify};

type State = ();
const SETS: [Set; 3] = [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87];

/// Three keys and their signatures. Next, three keys with t1 = 0, and signatures on them whose z has two values
/// next to the bound, of opposite signs. These start after the hash.
fn valid() -> (State, Vec<Vec<u8>>) {
    let sets = [stock::Set::MlDsa44, stock::Set::MlDsa65, stock::Set::MlDsa87];
    let signers = sets.map(|set| Signer::from_seed(set, &[1; 32]));
    let blank = SETS.map(|set| [vec![7; 32], vec![0; set.pk_len() - 32]].concat());
    let long = [0, 1, 2].map(|i| {
        let (p, mut z) = (SETS[i].params(), [0; 256]);
        let mut sig = stock::blank_signature(&blank[i], b"", b"m");
        (z[0], z[4]) = (p.gamma1 - p.beta - 1, 8380417 - (p.gamma1 - p.beta - 1));
        pack_centred(&z, p.gamma1, p.z_bits, &mut sig, p.hash);
        sig.split_off(p.hash)
    });
    let (keys, sigs) = (signers.each_ref().map(Signer::public_key), signers.map(|s| s.sign(b"", b"m")));
    ((), [keys, sigs, blank, long].concat())
}

/// Under a key with t1 = 0 the commitment does not depend on the challenge. This call reads z, and reads the hint
/// with no test of its form, and writes the hash that fits, so that only the tests of form and size decide.
fn fit(set: Set, pk: &[u8], sig: &mut [u8]) {
    let (p, key) = (set.params(), PublicKey::expand(set, pk).unwrap());
    let (mut z, mut h, mut w1) = ([[0; 256]; MAX_L], [[false; 256]; MAX_K], [[0; 256]; MAX_K]);
    for i in 0..p.l {
        z[i] = unpack_centred(sig, p.hash + i * 32 * p.z_bits as usize, p.gamma1, p.z_bits);
    }
    let (places, ends) = sig[sig.len() - p.omega - p.k..].split_at(p.omega);
    for i in 0..p.k {
        let from = if i == 0 { 0 } else { ends[i - 1] as usize };
        places.iter().take(ends[i].into()).skip(from).for_each(|&j| h[i][j as usize] = true);
    }
    key.recompute(&sig[..p.hash], &z, &h, &mut w1);
    let mu = mu(&mldsa::hash::tr(pk), b"", b"m").unwrap();
    sig[..p.hash].copy_from_slice(&commitment_hash(set, &mu, &w1)[..p.hash]);
}

fn test(_: &State, all: &[Vec<u8>], k: usize, bytes: Vec<u8>) {
    let (set, same) = (SETS[k % 3], bytes == all[k]);
    let (pk, sig) = &mut if k % 6 < 3 { (bytes, all[k + 3].clone()) } else { (all[k - 3].clone(), bytes) };
    if k >= 6 {
        sig.splice(..0, vec![0; set.params().hash]);
    }
    if pk.len() == set.pk_len() && sig.len() == set.sig_len() && pk[32..].iter().all(|&b| b == 0) {
        fit(set, pk, sig);
    }
    let ours = verify(set, pk, b"", b"m", sig);
    let theirs = stock::verdicts(pk, b"", b"m", sig);
    assert!(theirs.iter().all(|v| v.1 == ours) && (ours || !same), "{ours} {theirs:?}");
    if set == Set::MlDsa65 {
        let signed = aggregate_list::Signed::new(b"", b"m", sig).unwrap();
        assert_eq!(aggregate_list::check_from_bytes(&[pk], &[signed]).is_ok(), ours);
    }
}

crates_fuzz::target!(valid, test);
