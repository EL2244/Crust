//! Keys, signatures and verdicts against another library, and the assembly of signatures.
mod common;
use common::{Coins, SETS, keys, signed};
use fips204::traits::{KeyGen, SerDes, Signer};
use mldsa::{MAX_K, MAX_L, PublicKey, Set, SigningKey, encode, hash, ring, round};

macro_rules! against {
    ($name:ident, $module:ident, $set:expr) => {
        #[test]
        fn $name() {
            use fips204::$module as other;
            let mut coins = Coins::new("test/against");
            for _ in 0..40 {
                let seed = coins.array();
                let (pk, sk) = keys($set, &seed);
                let (their_pk, their_sk) = other::KG::keygen_from_seed(&seed);
                assert_eq!(pk, their_pk.into_bytes());
                assert_eq!(sk, their_sk.clone().into_bytes());
                let (n, c) = (coins.below(300) as usize, coins.below(256) as usize);
                let (m, ctx, rnd) = (coins.bytes(n), coins.bytes(c), coins.array());
                let sig = signed($set, &sk, &ctx, &m, &rnd);
                assert_eq!(sig, their_sk.try_sign_with_seed(&rnd, &m, &ctx).unwrap());
                assert!(mldsa::verify($set, &pk, &ctx, &m, &sig));
                harness::stock::assert_verifies(&pk, &ctx, &m, &sig);
                harness::stock::assert_verifies(&pk, b"", &m, &signed($set, &sk, b"", &m, &rnd));
                for _ in 0..12 {
                    let mut bad = sig.clone();
                    let at = coins.below(sig.len() as u64) as usize;
                    bad[at] ^= 1 << coins.below(8);
                    assert!(!mldsa::verify($set, &pk, &ctx, &m, &bad));
                    harness::stock::assert_refused(&pk, &ctx, &m, &bad);
                }
                let oid = [6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 3];
                let digest = <sha2::Sha512 as sha2::Digest>::digest(&m);
                let mut hashed = vec![0; sig.len()];
                assert!(SigningKey::expand($set, &sk).unwrap().sign_hashed(
                    &ctx,
                    &oid,
                    &digest,
                    &rnd,
                    &mut hashed
                ));
                let theirs = their_sk
                    .try_hash_sign_with_seed(&rnd, &digest, &ctx, &fips204::pre_hash::SHA2_512)
                    .unwrap();
                assert_eq!(hashed, theirs);
                assert!(mldsa::verify_hashed($set, &pk, &ctx, &oid, &digest, &hashed));
                assert!(!mldsa::verify($set, &pk, &ctx, &digest, &hashed));
            }
        }
    };
}
against!(set_44_meets_another_library, ml_dsa_44, Set::MlDsa44);
against!(set_65_meets_another_library, ml_dsa_65, Set::MlDsa65);
against!(set_87_meets_another_library, ml_dsa_87, Set::MlDsa87);

#[test]
fn lengths_and_contexts_are_tested() {
    for set in SETS {
        let (pk, sk) = keys(set, &[1; 32]);
        let ctx = [7; 256];
        let sig = signed(set, &sk, &ctx[..255], b"m", &[0; 32]);
        assert!(mldsa::verify(set, &pk, &ctx[..255], b"m", &sig));
        let mut out = sig.clone();
        assert!(!mldsa::sign(set, &sk, &ctx, b"m", &[0; 32], &mut out));
        assert!(!mldsa::sign(set, &sk[1..], b"", b"m", &[0; 32], &mut out));
        assert!(!mldsa::sign(set, &sk, b"", b"m", &[0; 32], &mut out[1..]));
        // A context of 256 bytes must not be read as the empty context of a longer message.
        let joined = signed(set, &sk, b"", &[&ctx[..], b"m"].concat(), &[0; 32]);
        assert!(!mldsa::verify(set, &pk, &ctx, b"m", &joined));
        let (key, mut hashed) = (SigningKey::expand(set, &sk).unwrap(), sig.clone());
        let rest = [&ctx[11..], &[0; 11], b"m"].concat();
        assert!(key.sign_hashed(b"", &[7; 11], &rest, &[0; 32], &mut hashed));
        assert!(mldsa::verify_hashed(set, &pk, b"", &[7; 11], &rest, &hashed));
        assert!(!mldsa::verify_hashed(set, &pk, &ctx, &[0; 11], b"m", &hashed));
        assert!(
            hash::mu(&[0; 64], &ctx, b"m").is_none()
                && hash::mu_hashed(&[0; 64], &ctx, &[0; 11], b"m").is_none()
        );
        for (k, s) in [(&pk[1..], &sig[..]), (&pk[..], &sig[1..]), (&[][..], &[][..])] {
            assert!(!mldsa::verify(set, k, &ctx[..255], b"m", s));
        }
        assert!(!mldsa::verify(set, &[&pk[..], &[0]].concat(), &ctx[..255], b"m", &sig));
        assert!(!mldsa::verify(set, &pk, &ctx[..255], b"m", &[&sig[..], &[0]].concat()));
        assert!(PublicKey::expand(set, &[&pk[..], &[0]].concat()).is_none());
        assert!(SigningKey::expand(set, &[&sk[..], &[0]].concat()).is_none());
        assert!(!mldsa::keygen(set, &[1; 32], &mut pk.clone()[1..], &mut sk.clone()));
        assert!(!mldsa::keygen(set, &[1; 32], &mut pk.clone(), &mut [&sk[..], &[0]].concat()));
    }
}

#[test]
fn assemble_rebuilds_a_stock_signature_from_its_response() {
    let mut coins = Coins::new("test/assemble");
    for set in SETS {
        let p = set.params();
        let (pk, sk) = keys(set, &coins.array());
        let key = PublicKey::expand(set, &pk).unwrap();
        let sig = signed(set, &sk, b"", b"message", &coins.array());
        let (mut z, mut h, mut w1) = ([[0; 256]; MAX_L], [[false; 256]; MAX_K], [[0; 256]; MAX_K]);
        assert!(encode::sig_decode(set, &sig, &mut z, &mut h));
        key.recompute(&sig, &z, &h, &mut w1);
        let mu = hash::mu(&key.tr, b"", b"message").unwrap();
        assert_eq!(hash::commitment_hash(set, &mu, &w1)[..p.hash], sig[..p.hash]);
        let mut again = vec![0; sig.len()];
        assert!(key.assemble(&sig, &z, &w1, &mut again));
        assert_eq!(again, sig);
        assert!(key.verify_mu(&mu, &again));
        assert!(!key.assemble(&sig[..p.hash - 1], &z, &w1, &mut again));
        assert!(!key.assemble(&sig, &z[..p.l - 1], &w1, &mut again));
        assert!(!key.assemble(&sig, &z, &w1[..p.k - 1], &mut again));
        for (row, at) in [(0, 0), (p.l - 1, 255)] {
            let mut wide = z;
            wide[row][at] += mldsa::Q;
            assert!(!mldsa::verify::reduced(&wide, p.l) && !key.assemble(&sig, &wide, &w1, &mut again));
        }
        let built = PublicKey::with_matrix(set, &pk, &key.a, &key.tr).unwrap();
        again.fill(0);
        assert!(built.assemble_for(&mldsa::sample::challenge(set, &sig), &sig, &z, &w1, &mut again));
        assert_eq!(again, sig);
        let c = mldsa::sample::challenge(set, &sig);
        assert!(!built.assemble_for(&c, &sig[..p.hash - 1], &z, &w1, &mut again));
        assert!(PublicKey::with_matrix(set, &pk[1..], &key.a, &key.tr).is_none());
        let narrow = mldsa::Matrix { l: p.l - 1, ..key.a.clone() };
        assert!(PublicKey::with_matrix(set, &pk, &narrow, &key.tr).is_none());
        assert!(!key.assemble(&sig, &z, &w1, &mut again[1..]));
        assert!(!key.assemble(&sig, &z, &w1, &mut vec![0; sig.len() + 1]));
        // A target two cells away has no hint.
        for (row, at) in [(0, 0), (p.k - 1, 255)] {
            let mut far = w1;
            far[row][at] = (far[row][at] + 3) % p.cells;
            assert!(!key.assemble(&sig, &z, &far, &mut again));
        }
        // All coefficients on the hinted side need more than omega ones.
        let mut w = [[0; 256]; MAX_K];
        key.estimate(&sig, &z, &mut w);
        let mut many = w1;
        many[0] = round::use_hints(set, &[true; 256], &w[0]);
        assert!(!key.assemble(&sig, &z, &many, &mut again));
    }
}

/// Under the key t1 = 0 anyone can sign, which lets a test put z and the hint at their limits.
fn free_signature(set: Set, top: i32, ones: usize) -> (Vec<u8>, Vec<u8>, bool) {
    let p = set.params();
    let pk = vec![0; set.pk_len()];
    let key = PublicKey::expand(set, &pk).unwrap();
    let mut z = [[0; 256]; MAX_L];
    z[p.l - 1][255] = ring::from_signed(top);
    let (mut h, mut w1) = ([[false; 256]; MAX_K], [[0; 256]; MAX_K]);
    h[p.k - 1][..ones].fill(true);
    key.recompute(&[0; 64], &z, &h, &mut w1);
    let c_tilde = hash::commitment_hash(set, &hash::mu(&key.tr, b"", b"m").unwrap(), &w1);
    let mut sig = vec![0; set.sig_len()];
    let assembled = key.assemble(&c_tilde, &z, &w1, &mut sig);
    let encoded = encode::sig_encode(set, &c_tilde, &z, &h, &mut sig);
    assert_eq!(encoded, ones <= p.omega);
    (pk, sig, assembled)
}

#[test]
fn the_limits_on_the_response_and_the_hint_are_exact() {
    for set in SETS {
        let p = set.params();
        let bound = (p.gamma1 - p.beta) as i32;
        for (top, ones, good) in [
            (bound - 1, 0, true),
            (1 - bound, p.omega, true),
            (bound, 0, false),
            (-bound, 0, false),
            (0, p.omega + 1, false),
        ] {
            let (pk, sig, assembled) = free_signature(set, top, ones);
            assert_eq!(assembled, good);
            assert_eq!(mldsa::verify(set, &pk, b"", b"m", &sig), good);
        }
    }
}

/// Under t1 = 0 the challenge has no effect, so only the comparison refuses another commitment hash.
#[test]
fn each_byte_of_the_commitment_hash_is_compared() {
    for set in SETS {
        let (pk, sig, _) = free_signature(set, 5, 3);
        assert!(mldsa::verify(set, &pk, b"", b"m", &sig));
        for i in 0..set.params().hash {
            let mut bad = sig.clone();
            bad[i] ^= 0x80;
            assert!(!mldsa::verify(set, &pk, b"", b"m", &bad));
        }
    }
}

#[test]
fn a_hint_has_one_encoding() {
    for set in SETS {
        let p = set.params();
        let (pk, sig, _) = free_signature(set, 5, 3);
        assert!(mldsa::verify(set, &pk, b"", b"m", &sig));
        let at = sig.len() - p.omega - p.k;
        let change = |f: &dyn Fn(&mut [u8])| {
            let mut bad = sig.clone();
            f(&mut bad[at..]);
            assert!(!mldsa::verify(set, &pk, b"", b"m", &bad));
        };
        change(&|y| y.swap(1, 2));
        change(&|y| y[3] = 1);
        change(&|y| y[p.omega - 1] = 1);
        change(&|y| (y[3], y[p.omega + p.k - 1]) = (2, 4));
        change(&|y| y[p.omega + p.k - 1] = p.omega as u8 + 1);
    }
}

/// Counts that fall from one row to the next would give a second encoding of a hint with ones in row 0 alone.
#[test]
fn the_counts_of_a_hint_must_not_fall() {
    for set in SETS {
        let p = set.params();
        let pk = vec![0; set.pk_len()];
        let key = PublicKey::expand(set, &pk).unwrap();
        let (z, mut h, mut w1) = ([[0; 256]; MAX_L], [[false; 256]; MAX_K], [[0; 256]; MAX_K]);
        h[0][0] = true;
        key.recompute(&[0; 64], &z, &h, &mut w1);
        let c_tilde = hash::commitment_hash(set, &hash::mu(&key.tr, b"", b"m").unwrap(), &w1);
        let mut sig = vec![0; set.sig_len()];
        assert!(encode::sig_encode(set, &c_tilde, &z, &h, &mut sig));
        assert!(mldsa::verify(set, &pk, b"", b"m", &sig));
        let n = sig.len();
        sig[n - p.k + 1..].fill(0);
        assert!(!mldsa::verify(set, &pk, b"", b"m", &sig));
    }
}

#[test]
#[should_panic]
fn the_counter_of_masks_does_not_wrap() {
    mldsa::sample::expand_mask(Set::MlDsa65, &[0; 64], 65536 - 4, &mut [[0; 256]; MAX_L]);
}
