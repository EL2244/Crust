//! A prover that does not stop at a false statement makes proofs of the right form, and the check refuses each.
//! Each cheat has a twin on the same path whose statement is true.
use super::*;
use crate::lattice::fq::{P2, Q};
use crate::lattice::inner::digest::DigestSums;
use crate::lattice::inner::ring_check::{KeyRows, NP};
use crate::lattice::inner::system::{Parts, prove_from};
use crate::lattice::set::{PK_BYTES, SIG_BYTES};
#[cfg(not(feature = "module"))]
use aggregate_verify::ring as form;
#[cfg(feature = "module")]
use aggregate_verify::two_layer as form;
use aggregate_verify::{PublicKey, Runner, Salt};
use core::num::NonZeroU64;
use core::sync::atomic::Ordering::Relaxed;
use mldsa::Set::MlDsa65;
use mldsa::sign::SigningKey;
use rayon::prelude::*;

type Sig = [u8; SIG_BYTES];
const P: u64 = Q as u64 * P2 as u64;
/// gamma_1 - beta: a coefficient of z must stay below it.
const BOUND: i32 = (1 << 19) - 196;

pub(crate) struct Pool;
impl Runner for Pool {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        (0..jobs).into_par_iter().for_each(f)
    }
}
pub(crate) fn pair(seed: u8) -> ([u8; PK_BYTES], SigningKey) {
    let (mut pk, mut sk) = ([0; PK_BYTES], [0; 4032]);
    assert!(mldsa::sign::keygen(MlDsa65, &[seed; 32], &mut pk, &mut sk));
    (pk, SigningKey::expand(MlDsa65, &sk).unwrap())
}
pub(crate) fn mu(pk: &[u8], m: &Message) -> [u8; 64] {
    mldsa::hash::mu_internal(&mldsa::hash::tr(pk), read::bytes_of(m))
}
pub(crate) fn signed(key: &SigningKey, mu: &[u8; 64]) -> Sig {
    let mut sig = [0; SIG_BYTES];
    assert!(key.sign_mu(mu, &[0; 32], &mut sig));
    sig
}
/// A signature under a key with t1 = 0, for which any z and hints meet the equation. z is 1 but for its first
/// value, and 55 hints stand in the first row. One more stands in the last row, if the last count names the
/// first count as its place.
fn free(pk: &[u8], m: &Message, first: i32, one_more: bool) -> Sig {
    let (mut z, mut h, mut w1, mut sig) = ([[1; 256]; 5], [[false; 256]; 6], [[0; 256]; 6], [0; SIG_BYTES]);
    z[0][0] = mldsa::ring::from_signed(first);
    h[0][..55].fill(true);
    let mut used = h;
    used[5][55] = one_more;
    mldsa::verify::PublicKey::expand(MlDsa65, pk).unwrap().recompute(&[0; 48], &z, &used, &mut w1);
    let c = mldsa::hash::commitment_hash(MlDsa65, &mu(pk, m), &w1);
    assert!(mldsa::encode::sig_encode(MlDsa65, &c[..48], &z, &h, &mut sig));
    sig[SIG_BYTES - 1] += u8::from(one_more);
    sig
}

/// One run of the prover: the indices and messages that it claims, and what its slots hold.
struct Claim<'a> {
    indices: &'a [usize],
    claimed: &'a Message,
    held: &'a Message,
    sigs: &'a [&'a Sig],
    parts: Parts<'a>,
}
fn plain(keys: &[KeyRows]) -> Parts<'_> {
    Parts { keys, sums: &|_| (), words: &|_| () }
}
/// Whether the check takes the proof. Under the module digest the reference verifier must agree.
fn accepted(p: &Prover, claim: Claim) -> bool {
    let (c, table) = (p.key_list.header(), &p.shards[0].key_table);
    let times = |m| vec![m; claim.indices.len()];
    let digest = read::message_digest(c, &times(claim.claimed)).unwrap();
    let slots = slots_of(times(claim.held).into_iter());
    let each = Some((&digest[..], &slots[..]));
    let proof = prove_from(&p.base, table, claim.indices, claim.sigs, each, [0; 4], &claim.parts).unwrap();
    let (com, bits, path) = (table.com_words(), p.base.bitmap(claim.indices), p.shards[0].path.clone());
    let bytes = inner_bytes(&InnerWitness { lanes: Vec::new(), com, shard: 0, path, bits, proof });
    let verdict = check_here(c, &p.base, p.inner_words, claim.claimed.into(), &bytes);
    let refused = Refusal::Proof(aggregate_verify::Failure::Check(Check::InnerProof));
    assert!(verdict.as_ref().err().is_none_or(|e| *e == refused));
    #[cfg(feature = "module")]
    {
        use aggregate_reference::{inner, register};
        let part = |kind: &str| aggregate_vectors::file("two-layer", kind, "8");
        let terms = read::plain_terms(&read::pins_module()[0].pin).unwrap();
        let tables = inner::Tables::load(&part("kw0"), &part("kw1"), &part("clear-at"), &terms).unwrap();
        let header = register::open(&c.to_bytes(), &c.id().to_bytes()).unwrap();
        let listed: Vec<_> = claim.indices.iter().map(|&i| (i, read::bytes_of(claim.claimed))).collect();
        assert_eq!(inner::check_inner(&header, &listed, &bytes, &tables).is_ok(), verdict.is_ok())
    }
    verdict.is_ok()
}

#[test]
fn proofs_of_false_statements_are_refused() {
    let ((pk0, key0), (pk1, key1), (outside, thief)) = (pair(1), pair(2), pair(3));
    let mut weak = [0; PK_BYTES];
    weak[..32].fill(9);
    let list = [pk0, pk1, weak].map(|pk| (PublicKey::new(&pk), NonZeroU64::MIN));
    let keys = form::register(&list, Salt::Hashed, &Pool).unwrap();
    let mut p = Prover::new(&keys, std::thread::available_parallelism().unwrap()).unwrap();
    p.base.set_each();
    p.base.set_salt(&salt_of(&read::sigma(keys.header())));
    let (mut held, m, other) = (p, Message::new(b"c", b"yes").unwrap(), Message::new(b"c", b"no").unwrap());
    let (p, own) = (&held, &held.shards[0].key_table.keys);
    let (good0, good1) = (signed(&key0, &mu(&pk0, &m)), signed(&key1, &mu(&pk1, &m)));
    let both = |sigs: &[&Sig], held: &Message, parts: Parts| {
        accepted(p, Claim { indices: &[0, 1], claimed: &m, held, sigs, parts })
    };
    let mut taken = Vec::new();
    let mut refused = |accepted: bool, what: String| taken.extend(accepted.then_some(what));
    let _held = crate::SWITCH.lock();
    crate::CHEATING.store(true, Relaxed);

    assert!(both(&[&good0, &good1], &m, plain(own)), "the twin of the next cases");
    for place in [2, 255] {
        crate::LIE.set(crate::Lie::Miss(place));
        assert!(both(&[&good0, &good1], &m, plain(own)), "a hint at place {place} of the spare slots")
    }
    crate::LIE.set(crate::Lie::None);
    let elsewhere = signed(&key1, &mu(&pk1, &other));
    refused(both(&[&good0, &elsewhere], &m, plain(own)), "a signature on another message".into());
    let mut moved = good1;
    moved[48] ^= 1;
    refused(both(&[&good0, &moved], &m, plain(own)), "a changed z".into());
    let on_other = [&signed(&key0, &mu(&pk0, &other)), &elsewhere];
    refused(
        both(&on_other, &other, plain(own)),
        "slots that hold another message than the statement names".into(),
    );

    // The slot holds a valid signature under a key that is not listed, on the listed key's tr.
    let mut rows = KeyRows::from_pk(&outside).p;
    rows[NP - 1] = own[1].p[NP - 1];
    let hybrid = [own[0].clone(), KeyRows::with_polys(rows)];
    refused(
        both(&[&good0, &signed(&thief, &mu(&pk1, &m))], &m, plain(&hybrid)),
        "a key that is not listed".into(),
    );
    let twice = [own[0].clone(), own[0].clone()];
    refused(both(&[&good0, &good0], &m, plain(&twice)), "one signature at two indices".into());

    for (by, what) in
        [(1 << 30, "both primes"), (Q as u64, "the second prime"), (P2 as u64, "the first prime")]
    {
        let sums = move |s: &mut DigestSums| s.c[300] = (s.c[300] + by) % P;
        let parts = Parts { keys: own, sums: &sums, words: &|_| () };
        refused(both(&[&good0, &good1], &m, parts), format!("a digest that is false modulo {what}"))
    }
    let parts = Parts { keys: own, sums: &|_| (), words: &|w| w[5] ^= 1 };
    refused(both(&[&good0, &good1], &m, parts), "a digest word that the slots do not hold".into());

    let ends = [(BOUND - 1, true), (BOUND, false), (1 - BOUND, true), (-BOUND, false)];
    for (first, one_more, valid) in ends.map(|x| (x.0, false, x.1)).into_iter().chain([(0, true, false)]) {
        let sig = free(&weak, &m, first, one_more);
        assert_eq!(mldsa::verify::verify(MlDsa65, &weak, b"c", b"yes", &sig), valid);
        let claim = Claim { indices: &[2], claimed: &m, held: &m, sigs: &[&sig], parts: plain(own) };
        refused(
            accepted(p, claim) != valid,
            format!("a coefficient {first} of z, a hint too many: {one_more}"),
        )
    }
    // The rounds over slots also read the key that is not listed, and the committed table holds the listed one.
    held.shards[0].key_table.keys[1] = hybrid[1].clone();
    let sigs = [&good0, &signed(&thief, &mu(&pk1, &m))];
    let claim = Claim { indices: &[0, 1], claimed: &m, held: &m, sigs: &sigs, parts: plain(&hybrid) };
    refused(accepted(&held, claim), "values of a key that the table does not hold".into());
    // A true proof over a key table that does not lead to the header's top.
    held.shards[0].key_table = key_table(&held.base, &[&pk0, &outside], &read::sigma(keys.header())).unwrap();
    let (sigs, rows) = ([&good0, &signed(&thief, &mu(&outside, &m))], &held.shards[0].key_table.keys);
    let claim = Claim { indices: &[0, 1], claimed: &m, held: &m, sigs: &sigs, parts: plain(rows) };
    refused(accepted(&held, claim), "a true proof over another key table".into());
    crate::CHEATING.store(false, Relaxed);
    assert!(taken.is_empty(), "wrong verdicts: {taken:?}")
}

/// The forms on one message refuse a true proof over another key table under the same salt, and a changed word.
#[cfg(not(feature = "module"))]
#[test]
fn one_message_forms_refuse_another_table_and_a_changed_word() {
    use aggregate_verify::{level3, tree};
    let (pairs, m) = ([pair(1), pair(2), pair(3)], Message::new(b"c", b"yes").unwrap());
    let list = |a: usize, b: usize| [a, b].map(|i| (PublicKey::new(&pairs[i].0), NonZeroU64::MIN));
    let refused = Err(Refusal::Proof(aggregate_verify::Failure::Check(Check::InnerProof)));
    macro_rules! form {
        ($form:ident) => {{
            let register = |l: [_; 2]| {
                $form::register(&l, Salt::Drawn(core::array::from_fn(|i| i as u8)), &Pool).unwrap()
            };
            let [listed, other] = [list(0, 1), list(0, 2)].map(register);
            let mut p = Prover::new(&other, std::thread::available_parallelism().unwrap()).unwrap();
            let vote = |j: u32, i: usize| {
                $form::check_signature(&other, &m, j, &signed(&pairs[i].1, &mu(&pairs[i].0, &m))).unwrap()
            };
            let mut bytes = p.prove_inner(&[vote(0, 0), vote(1, 2)]).unwrap();
            let verdict = |keys: &KeyList, bytes: &[u8]| {
                check_here(keys.header(), &p.base, p.inner_words, (&m).into(), bytes).map(|_| ())
            };
            assert_eq!((verdict(&other, &bytes), verdict(&listed, &bytes)), (Ok(()), refused));
            let middle = bytes.len() / 2;
            bytes[middle] ^= 1;
            assert_eq!(verdict(&other, &bytes), refused)
        }};
    }
    form!(tree);
    form!(level3)
}
