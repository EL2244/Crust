//! A prover on unregistered slots that fills its witness with other keys than the list names. The check refuses
//! each proof, and takes the honest twins.
use super::*;
use crate::boolean::slot::expand;
use crate::forms::common::salt_of;
use crate::forms::inner_any_keys::verify_native;
use crate::lattice::inner::ring_check::{KeyRows, NP};
use crate::lattice::set::{PK_BYTES, SIG_BYTES};
use crate::outer::field::E as Outer;
use aggregate_verify::any_keys::{Key, Message};
use aggregate_verify::prover::any as read;
use mldsa::Set::MlDsa65;

type Pk = [u8; PK_BYTES];
type Sig = [u8; SIG_BYTES];
const SLOT: usize = digest::SPARE;

/// A key with t1 = 0, under which anyone signs.
fn weak(seed: u8) -> Pk {
    let mut pk = [0; PK_BYTES];
    pk[..32].fill(seed);
    pk
}
fn weak_signature(mu: &[u8; 64]) -> Sig {
    let (c, mut sig) = (mldsa::hash::commitment_hash(MlDsa65, mu, &[[0; 256]; 6]), [0; SIG_BYTES]);
    assert!(mldsa::encode::sig_encode(MlDsa65, &c[..48], &[[0; 256]; 5], &[[false; 256]; 6], &mut sig));
    sig
}
fn mu(pk: &Pk, m: &Message) -> [u8; 64] {
    mldsa::hash::mu_internal(&mldsa::hash::tr(pk), m.as_bytes())
}
fn rows_of(pk: &Pk) -> KeyRows {
    let mut k = KeyRows::from_pk(pk);
    k.p[NP - 1] = [0; 256];
    k
}
fn table_value(rows: &[read::Row]) -> impl Fn(&[Outer], &[Outer]) -> Outer {
    let limbs = |x: &[Outer]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    move |slot, at| Outer(read::key_table_value(rows, &limbs(slot), &limbs(at)).unwrap())
}
/// One run on one entry: the key that the list names, the key of the ring check, the record and mu that the
/// slot holds, and a last change of the witness.
struct Run<'a> {
    listed: &'a Pk,
    ring: KeyRows,
    held: (&'a Pk, [u8; 64]),
    sig: &'a Sig,
    change: &'a dyn Fn(&mut Witness),
}
fn accepted(s: &InnerSystem, table: &KeyTable, m: &Message, run: Run) -> bool {
    let key = Key::new(run.listed).unwrap();
    let (listed, salt) = (read::rows(&[(&key, m)]), salt_of(&read::inner_salt([&key].into_iter())));
    let md = read::message_digest(&salt, &listed).unwrap();
    let (n, l, slot) = (s.p.log_keys, &s.layout, s.setup.prep.wide.as_ref().unwrap());
    let make = |d: &[digest::Digits]| digest::digest_sums(|j, pi, t| table.row(SLOT + j, pi, NP + t), d);
    let (own, log_words) = (OwnKeys { table, keys: vec![run.ring] }, slot.sig.log_words());
    let mut sig = Witness { log_words, data: Buf::pooled_zeroed(1 << (n + log_words)), ..Witness::new(n, 0) };
    let mut made =
        witness::build_any(&own.keys, &make, &[run.sig], &[run.held.1], &slot.sig, l, &mut sig).unwrap();
    made.slots.iter_mut().for_each(|x| x.tr = [0; 256]);
    let mut w = wide::Blocks::new(slot, n, &[wide::row(run.held.0, &run.held.1)], SLOT).unwrap().with(&sig);
    (run.change)(&mut w);
    let words = digest::words(&sig, l);
    let mut stmt = [&s.stmt_prefix()[..], &table.com_words(), &[SLOT as u64 + 1], &md].concat();
    stmt.resize(stmt.len() + s.pad(0, stmt.len()), 0);
    stmt.extend(&words);
    let inst = Instance {
        key_table: &own,
        signers: vec![SLOT],
        slots: made.slots,
        digits: made.digits,
        quot: made.quot,
    };
    let links = |ses: &mut ProverSession, lo: &link::Out| {
        let value = |cs: &[E], cw: &[E]| wide::value(&listed, SLOT, cs, cw);
        wide::prover_links(&mut ses.tr, &mut ses.links, &w, [&lo.l, lo.a.as_ref().unwrap()], &words, value)
    };
    let planes = [&sig.data[l.plane_base << n..], &w.data[wide::LINKS[2].0 << n..]];
    let proof = [words.clone(), rounds(s, &salt, &w, planes, &stmt, [0; SALT], &inst, &[], links)].concat();
    verify_native(s, &salt, &md, &table.com_words(), 1, &proof, table_value(&listed)).is_ok()
}

#[test]
fn slots_that_hold_other_keys_are_refused() {
    let (s, m) = (InnerSystem::any(6), Message::new(b"", b"yes").unwrap());
    let table = KeyTable::table(&s.p, &read::sigma()).unwrap();
    let (mut pk, mut sk) = ([0; PK_BYTES], [0; 4032]);
    assert!(mldsa::sign::keygen(MlDsa65, &[1; 32], &mut pk, &mut sk));
    let signer = mldsa::sign::SigningKey::expand(MlDsa65, &sk).unwrap();
    let sign = |mu: &[u8; 64]| {
        let mut sig = [0; SIG_BYTES];
        assert!(signer.sign_mu(mu, &[0; 32], &mut sig));
        sig
    };
    let put = |w: &mut Witness, word: usize, v: u64| w.data[(word << w.n) + SLOT] = v;
    let go = |listed, ring, held, sig: &Sig, change: &dyn Fn(&mut Witness)| {
        accepted(&s, &table, &m, Run { listed, ring, held, sig, change })
    };
    let _turn = crate::SWITCH.lock();
    crate::CHEATING.store(true, core::sync::atomic::Ordering::Relaxed);
    let mut taken = Vec::new();
    let mut refused = |accepted: bool, what: &'static str| taken.extend(accepted.then_some(what));

    let (own, other) = (mu(&pk, &m), mu(&pk, &Message::new(b"", b"no").unwrap()));
    let twin = go(&pk, rows_of(&pk), (&pk, own), &sign(&own), &|_| ());
    refused(go(&pk, rows_of(&pk), (&pk, other), &sign(&other), &|_| ()), "mu of another message");
    let mut no_t1 = pk;
    no_t1[32..].fill(0);
    let forged = weak_signature(&own);
    refused(go(&pk, rows_of(&no_t1), (&no_t1, own), &forged, &|_| ()), "t1 = 0 in the slot");
    refused(go(&pk, rows_of(&no_t1), (&pk, own), &forged, &|_| ()), "t1 = 0 in the ring check alone");

    // Under a key with t1 = 0 and z = 0 the equation holds for each matrix, so only the ties to rho refuse.
    let (a, b) = (weak(3), weak(4));
    let (held, sig) = ((&a, mu(&a, &m)), weak_signature(&mu(&a, &m)));
    let weak_twin = go(&a, rows_of(&a), held, &sig, &|_| ());
    refused(go(&a, rows_of(&b), (&b, held.1), &sig, &|_| ()), "another rho in all blocks");
    let (block, (row, column)) = (29, wide::poly(29));
    let mut entry = mldsa::sample::expand_a_entry(b[..32].try_into().unwrap(), row, column);
    mldsa::ring::intt(&mut entry);
    let mut polys = rows_of(&a).p;
    polys[5 * row + column] = entry;
    let one_entry = || KeyRows::with_polys(polys.clone());
    refused(go(&a, one_entry(), held, &sig, &|_| ()), "another entry of A in the ring check alone");
    let rho = |w: &mut Witness, of: &Pk| {
        (0..4).for_each(|i| put(w, wide::block_word(block, expand::RHO + i), wide::row(of, &held.1)[i]))
    };
    let expanded = |w: &mut Witness| {
        rho(w, &b);
        assert!(wide::fill_blocks(w).is_empty());
        wide::copy_planes(w)
    };
    refused(go(&a, one_entry(), held, &sig, &expanded), "one block under another rho");
    let hidden = |w: &mut Witness| {
        expanded(w);
        rho(w, &a)
    };
    refused(go(&a, one_entry(), held, &sig, &hidden), "one block whose states come from another rho");
    crate::CHEATING.store(false, core::sync::atomic::Ordering::Relaxed);
    assert!(twin && weak_twin && taken.is_empty(), "wrong verdicts: {taken:?}")
}

/// An inner proof over a key that the list does not name is true for its own record table. The aggregate over
/// it is refused, since the verifier computes the table's value from the list.
#[test]
fn an_aggregate_over_another_record_table_is_refused() {
    use crate::forms::any_keys::{Inner, ParamSet::Fast, Witness};
    let q = crate::forms::pinned::pinned_any().unwrap().into_iter().find(|q| q.form.ln == 6).unwrap();
    let (s, m) = (&q.base.sys, Message::new(b"", b"yes").unwrap());
    let table = KeyTable::table(&s.p, &read::sigma()).unwrap();
    let (mut listed, systems) = (weak(5), aggregate_verify::any_keys::load());
    for taken in [true, false] {
        listed[40] = u8::from(!taken);
        let (key, mu) = (Key::new(&listed).unwrap(), mu(&listed, &m));
        let sigma = read::inner_salt([&key].into_iter());
        let (salt, com) = (salt_of(&sigma), table.com_words());
        let digest = read::message_digest(&salt, &read::rows(&[(&key, &m)])).unwrap();
        let entry = Entry { pk: &weak(5), mu: &mu, sig: &weak_signature(&mu) };
        let proof = prove_any_keys(s, &salt, &table, &[entry], &digest, [0; SALT]).unwrap();
        let own = [wide::row(&weak(5), &mu)];
        let value = verify_native(s, &salt, &digest, &com, 1, &proof, table_value(&own)).unwrap();
        let (id, fold) = read::named(&[sigma]);
        let inner = Inner { com, count: SLOT as u64 + 1, salt, digest, value, proof };
        let pf = q.prove(Fast, &Witness { salt: salt_of(&fold), proofs: vec![inner] }, &id, 0).unwrap();
        let words = [q.acc_of(&pf), pf.words].concat();
        let mut bytes = vec![q.at(Fast).unwrap().0.byte(), 1];
        bytes.extend(words.iter().flat_map(|x| x.to_le_bytes()));
        assert_eq!(aggregate_verify::any_keys::verify(&systems, &[(&key, &m)], &bytes).is_ok(), taken)
    }
}
