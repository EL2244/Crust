//! Compares keys, signatures and verdicts with those of the FAEST team's library on random and extreme
//! inputs, and prints the count of agreeing cases of each kind. A single disagreement fails the run.
//!
//!     ROUNDS=2048 differential path/to/libfaest.so

#[path = "../../tf-core/tests/support/differential.rs"]
mod differential;
#[path = "../tests/support/reference.rs"]
mod reference;
#[path = "../tests/support/signer.rs"]
mod signer;

use differential::{Counts, below, damage, edge, later, message, resized};
use faest::params::{N_MASK, N_MULT};
use faest::signature::Signature;
use faest::vole::Commitment;
use faest::{Params, PublicKey, Scheme, SecretKey, Variant, hash};
use reference::Reference;
use signer::Signer;
use std::ops::Range;
use std::sync::Arc;
use tf_core::{BitMatrix, Gf128, Prg, shake::Shake128};

/// For this `rho`, the all-zero key and the empty message, the IV begins with the word 2^32 - 1, so that
/// the PRG's counter wraps after the first block.
const WRAPPING: [u8; 16] = 0xdb88_6ff9_u128.to_le_bytes();

fn flip(matrix: &mut BitMatrix, row: usize, lane: usize) {
    matrix.row_mut(row)[lane / 64] ^= 1 << (lane % 64);
}

/// The names and lengths of the fields of a signature whose opening has `nodes` nodes.
fn fields(params: &Params, nodes: usize) -> [(&'static str, usize); 11] {
    [
        ("changed: corrections", (params.tau() - 1) * params.ell() / 8),
        ("changed: gate corrections", N_MASK * N_MULT / 8),
        ("changed: u tilde", 64),
        ("changed: masked witness", params.ell() / 8),
        ("changed: coefficients", 96),
        ("changed: hidden commitments", params.tau() * params.leaf_commitment_bytes()),
        ("changed: nodes", 16 * nodes),
        ("changed: padding", 16 * (params.t_open() - nodes)),
        ("changed: last challenge", 16),
        ("changed: iv_pre", 16),
        ("changed: counter", 4),
    ]
}

/// Signers that deviate from `honest`, with the verdict where the deviation determines it.
fn deviations(prg: &mut Prg, honest: &Signer, round: usize) -> Vec<(&'static str, Signer, Option<bool>)> {
    let params = honest.key.scheme.params;
    let with = |change: &mut dyn FnMut(&mut Signer)| {
        let mut signer = honest.clone();
        change(&mut signer);
        signer
    };
    let (i, lane) = (1 + below(prg, params.tau() - 1), below(prg, params.ell()));
    let correction =
        with(&mut |s| s.tamper = Arc::new(move |out: &mut Commitment| flip(&mut out.c, i - 1, lane)));
    let (mask, gate) = (below(prg, N_MASK), below(prg, N_MULT));
    let gate =
        with(&mut |s| s.tamper = Arc::new(move |out: &mut Commitment| flip(&mut out.c_mult, mask, gate)));
    let j = [0, params.vector_leaves(i) - 1, below(prg, params.vector_leaves(i))][round % 3];
    let byte =
        params.leaf_index(i, j) * params.leaf_commitment_bytes() + below(prg, params.leaf_commitment_bytes());
    let leaf =
        with(&mut |s| s.tamper = Arc::new(move |out: &mut Commitment| out.tree.leaf_commitments[byte] ^= 1));
    let bit = Gf128::new(1 << below(prg, 128));
    let mut all = vec![
        ("signer: any root and iv_pre", honest.clone(), Some(true)),
        ("signer: a later counter", with(&mut |s| s.first_counter = later(prg)), Some(true)),
        (
            "signer: one grinding bit set",
            with(&mut |s| s.grinding_bits = 1 << below(prg, params.w_grind())),
            Some(false),
        ),
        (
            "signer: one grinding bit set, cleared in the signature",
            with(&mut |s| (s.grinding_bits, s.tidy) = (1 << below(prg, params.w_grind()), true)),
            Some(false),
        ),
        ("signer: a long opening", with(&mut |s| s.fits = false), Some(false)),
        ("signer: a long opening, cut", with(&mut |s| (s.fits, s.tidy) = (false, true)), Some(false)),
        ("signer: a wrong witness bit", with(&mut |s| flip(&mut s.witness, 0, lane)), Some(false)),
        (
            "signer: a wrong bit of y",
            with(&mut |s| s.key.y[below(prg, 16)] ^= 1 << below(prg, 8)),
            Some(false),
        ),
        ("signer: a wrong u tilde", with(&mut |s| s.u_error[below(prg, 4)] = bit), Some(false)),
        ("signer: a wrong coefficient", with(&mut |s| s.a_error[below(prg, 7)] = bit), Some(false)),
        ("signer: a wrong gate correction", gate, None),
        ("signer: a wrong correction", correction.clone(), None),
        ("signer: a wrong leaf commitment", leaf.clone(), None),
    ];
    // These need a longer search.
    if round.is_multiple_of(16) {
        all.push((
            "signer: a wrong correction, leaf 0 hidden",
            Signer { hide: Some((i, 0)), ..correction },
            Some(true),
        ));
        all.push((
            "signer: a wrong leaf commitment, that leaf hidden",
            Signer { hide: Some((i, j)), ..leaf },
            Some(true),
        ));
    }
    all
}

fn compare(library: &str, params: &'static Params, prg: &mut Prg, rounds: Range<usize>) -> (Counts, [u8; 4]) {
    let (theirs, scheme) =
        (Reference::load(library, params), Scheme { params: *params, variant: Variant::V3 });
    let (mut counts, mut digest) = (Counts::default(), Shake128::new());
    let split = |bytes: [u8; 32]| (bytes.as_chunks().0[0], bytes.as_chunks().0[1]);
    let verify = |counts: &mut Counts, kind, key: &PublicKey, message: &[u8], signature: &[u8], expected| {
        let verdict = theirs.verify(&key.to_bytes(), message, signature);
        counts.add(kind, key.verify(message, signature), verdict, expected);
    };

    if rounds.start == 0 {
        let key = SecretKey::new(scheme, [0; 16], [0; 16]).unwrap();
        let (signature, mu) = (key.sign_with(b"", &WRAPPING), key.public_key().mu(b""));
        let iv_pre = Signature::parse(key.public_key(), &mu, &signature).unwrap().iv_pre;
        assert_eq!(hash::iv(&iv_pre, &mu)[..4], [0xff; 4]);
        let same = signature == theirs.sign(&[0; 32], b"", &WRAPPING);
        counts.add("signature: equal where the PRG counter wraps", true, same, None);
        let kind = "signature: accepted where the PRG counter wraps";
        verify(&mut counts, kind, key.public_key(), b"", &signature, Some(true));
    }

    for round in rounds {
        let (secret, public) = theirs.keygen();
        let (x, k) = split(secret);
        let same = SecretKey::new(scheme, k, x).is_some_and(|key| key.public_key().to_bytes() == public);
        counts.add("key: theirs, with our public key", same, true, None);

        let (mut k, x, message) = (edge(prg), edge(prg), message(prg, round));
        let secret = |k: [u8; 16]| [x, k].as_flattened().try_into().unwrap();
        let signer = Signer::honest(scheme, k, x);
        let pair = theirs.is_pair(&secret(k), &signer.key.to_bytes());
        counts.add("key: ours, valid", SecretKey::new(scheme, k, x).is_some(), pair, Some(k[0] & 3 != 3));
        if !pair {
            let kind = "signer: both low bits of the key set";
            verify(&mut counts, kind, &signer.key, &message, &signer.sign(&message), Some(false));
            k[0] ^= 1 + below(prg, 3) as u8;
        }
        let (key, secret) = (SecretKey::new(scheme, k, x).unwrap(), secret(k));
        let public = *key.public_key();

        let rho = edge(prg);
        let signature = key.sign_with(&message, &rho);
        counts.add("signature: equal", true, signature == theirs.sign(&secret, &message, &rho), None);
        verify(&mut counts, "signature: accepted", &public, &message, &signature, Some(true));
        digest.absorb(&signature);
        let long_rho = theirs.sign(&secret, &message, &message);
        verify(
            &mut counts,
            "signature: theirs, with rho of any length",
            &public,
            &message,
            &long_rho,
            Some(true),
        );

        let nodes = Signature::parse(&public, &public.mu(&message), &signature).unwrap().opening.nodes.len();
        let mut start = 0;
        for (kind, length) in fields(params, nodes).into_iter().filter(|&(_, length)| length > 0) {
            let changed = damage(prg, &signature, start..start + length);
            verify(&mut counts, kind, &public, &message, &changed, Some(false));
            start += length;
        }
        assert_eq!(start, signature.len());
        for changed in resized(prg, &signature) {
            verify(&mut counts, "changed: length", &public, &message, &changed, Some(false));
        }
        let other =
            PublicKey::from_bytes(scheme, &damage(prg, &public.to_bytes(), 0..32).try_into().unwrap());
        verify(&mut counts, "changed: public key", &other, &message, &signature, Some(false));
        let other = if round.is_multiple_of(2) {
            [&message[..], &[0]].concat()
        } else {
            damage(prg, &message, 0..message.len())
        };
        verify(&mut counts, "changed: message", &public, &other, &signature, Some(false));
        let prime = SecretKey::new(Scheme { params: *params, variant: Variant::Prime }, k, x)
            .unwrap()
            .sign_with(&message, &rho);
        verify(
            &mut counts,
            "changed: a signature of the other variant",
            &public,
            &message,
            &prime,
            Some(false),
        );

        let honest =
            Signer { root: Gf128::from_bytes(edge(prg)), iv_pre: edge(prg), ..Signer::honest(scheme, k, x) };
        for (kind, signer, expected) in deviations(prg, &honest, round) {
            let signature = signer.sign(&message);
            verify(&mut counts, kind, &signer.key, &message, &signature, expected);
            digest.absorb(&signature);
        }
    }
    (counts, digest.finish().bytes())
}

fn main() {
    let library = std::env::args().nth(1).expect("usage: differential path/to/libfaest.so");
    differential::run(&Params::ALL.map(|params| (params.name(), params)), |params, prg, rounds| {
        compare(&library, params, prg, rounds)
    });
}
