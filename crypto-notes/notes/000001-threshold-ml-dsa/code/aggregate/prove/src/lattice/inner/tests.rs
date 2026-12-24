//! Tests of the digest's sums, and of one inner proof from signatures to its check.
use super::digest::{Digits, ELEMENTS, digest_sums};
use super::key_table::{BIG_P, PAIR_ROWS, crt};
use super::ring_check::Poly;
use super::system::InnerSystem;
use crate::forms::common::{InnerWitness, check_inner, key_table, prove_inner, salt_of};
use crate::lattice::fq::PRIMES;
use crate::lattice::set::{PK_BYTES, SIG_BYTES};
use crate::lattice::tests::Words;
use mldsa::Set::MlDsa65;

/// The sums are linear in the signers, and no signer gives zero.
#[test]
fn digest_sums_add_up() {
    let mut r = Words(5);
    let mut poly = |m: u32| -> Poly { core::array::from_fn(|_| (r.word() % m as u64) as u32) };
    let rows: Vec<Vec<Poly>> =
        (0..6).map(|x| (0..PAIR_ROWS).map(|_| poly(PRIMES[x % 2])).collect()).collect();
    let digits: Vec<Digits> =
        (0..3).map(|_| core::array::from_fn(|_| poly(1 << 11).map(|x| x as u16))).collect();
    let of = |from: usize, to: usize| {
        digest_sums(|j, half, row| &rows[2 * (from + j) + half][row], &digits[from..to]).c
    };
    let (all, first, rest) = (of(0, 3), of(0, 1), of(1, 3));
    assert!(all.len() == 256 * ELEMENTS && of(0, 0).iter().all(|x| *x == 0));
    assert!(all.iter().zip(first.iter().zip(&rest)).all(|(a, (b, c))| *a == (b + c) % BIG_P));
    // With the digit 1 at one place alone, an entry that reads that digit is a row of the matrix.
    let mut one: Digits = [[0; 256]; 11];
    one[0][0] = 1;
    let alone = digest_sums(|_, half, row| &rows[half][row], &[one]).c;
    let shows = |row: usize| alone.chunks(256).any(|e| e[7] == crt(rows[0][row][7], rows[1][row][7]));
    assert!(!cfg!(feature = "module") || (shows(0) && !shows(1)))
}
/// The bytes do not depend on the pool, each change of a word is refused, and the check reads its tables.
#[test]
fn an_inner_proof_is_accepted_and_a_changed_one_is_not() {
    use rayon::prelude::*;
    let mprime = [&[0, 0][..], b"a message"].concat();
    let made = (0..3u8).map(|i| {
        let (mut pk, mut sk, mut sig) = ([0; PK_BYTES], vec![0; MlDsa65.sk_len()], [0; SIG_BYTES]);
        assert!(mldsa::sign::keygen(MlDsa65, &[i; 32], &mut pk, &mut sk));
        assert!(mldsa::sign::sign(MlDsa65, &sk, &[], b"a message", &[0; 32], &mut sig));
        (pk, sig)
    });
    let (pks, sigs): (Vec<_>, Vec<_>) = made.unzip();
    let (mut s, sigma) = (InnerSystem::registered(8), [1, 2, 3, 4, 5, 64, 7]);
    let salt = salt_of(&sigma);
    s.set_salt(&salt);
    s.set_message(&mprime);
    let table = key_table(&s, &pks.iter().collect::<Vec<_>>(), &sigma).unwrap();
    let prove = || prove_inner(&s, &table, &[0, 2], &[&sigs[0], &sigs[2]], 0).unwrap();
    let inner = prove();
    for threads in [3, 17] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).stack_size(64 << 20).build().unwrap();
        assert!(pool.install(prove).proof == inner.proof)
    }
    let check = |s: &InnerSystem, proof: Vec<u64>| {
        check_inner(s, &salt, &inner.lanes, &InnerWitness { proof, ..inner.clone() })
    };
    assert_eq!(check(&s, inner.proof.clone()), Ok(()));
    let n = inner.proof.len();
    let taken: Vec<usize> = (0..n)
        .into_par_iter()
        .step_by(n / 500)
        .filter(|&i| {
            let mut changed = inner.proof.clone();
            changed[i] ^= 1 << (i % 64);
            check(&s, changed).is_ok()
        })
        .collect();
    assert!(taken.is_empty(), "{taken:?}");
    assert_eq!(check(&s, [&inner.proof[..], &[0]].concat()), Err("proof length"));
    let turn = crate::SWITCH.lock();
    assert_eq!(prove_inner(&s, &table, &[0, 1], &[&sigs[0], &sigs[2]], 0).err(), Some(1));
    drop(turn);
    // A verifier whose tables differ from those that its key names.
    s.setup.prep.circuit.gen_rows[0].a1.konst ^= 1;
    assert_eq!(check_inner(&s, &salt, &inner.lanes, &inner), Err("slot table"));
    s.setup.prep.circuit.gen_rows[0].a1.konst ^= 1;
    let limbs = std::sync::Arc::make_mut(&mut s.shape.alpha);
    *limbs.iter_mut().find(|x| **x != crate::outer::exponent::NONE).unwrap() ^= 1;
    assert_eq!(check_inner(&s, &salt, &inner.lanes, &inner), Err("alpha"))
}
