//! The witness of a slot at the edges of FIPS 204: it exists exactly for valid signatures, meets each row of
//! the slot circuit, and holds the plane block of the plain split.
use super::*;
use crate::boolean::circuit::{Term, WordExpr};
use crate::boolean::slot::{SlotOptions, slot_circuit_with};
use crate::lattice::tests::Words;
use mldsa::Set::MlDsa65;

type Vector = [[u32; 256]; 7];
type Hint = [[bool; 256]; 8];

/// None if the builder refuses, else whether all rows hold and the plane block is the plain one.
fn built(pk: &[u8; 1952], mprime: &[u8], sig: &[u8; SIG_BYTES]) -> Option<bool> {
    let (c, l) = slot_circuit_with(mprime, &SlotOptions::with_tr(28 << 8));
    let mut w = Witness::new(6, c.log_words());
    build(&[KeyRows::from_pk(pk)], &[0], &[sig], mprime, &c, &l, &mut w).ok()?;
    let at = |e: &WordExpr| {
        e.terms.iter().fold(e.konst, |a, t| match *t {
            Term::Rot { word, mask, rot } => a ^ (w.get(word as usize, 0) & mask).rotate_left(rot.into()),
            Term::Spread { word, bit, mask } => a ^ ((w.get(word as usize, 0) >> bit & 1) * mask),
        })
    };
    let rows =
        c.gen_rows.iter().all(|g| at(&g.a1) & at(&g.b1) == at(&g.c1) && at(&g.a2) & at(&g.b2) == at(&g.c2));
    let (mut z, mut h, mut est) = ([[0; 256]; 7], [[false; 256]; 8], [[0; 256]; 8]);
    assert!(mldsa::encode::sig_decode(MlDsa65, sig, &mut z, &mut h));
    mldsa::PublicKey::expand(MlDsa65, pk).unwrap().estimate(&sig[..48], &z, &mut est);
    let block = plane_block::block(
        &from_fn(|m| z[m].map(|x| mldsa::ring::centre(x).into())),
        &from_fn(|m| est[m].map(i64::from)),
        &from_fn(|m| h[m].map(u8::from)),
        &mldsa::sample::challenge(MlDsa65, &sig[..48]).map(mldsa::ring::centre),
        &mldsa::hash::tr(pk),
    );
    Some(rows && (0..block.len()).all(|q| w.get(l.plane_base + q, 0) == block[q]))
}
/// Under a key with t1 = 0, any z and hint give a signature that only the bounds can refuse.
fn signed(pk: &[u8; 1952], mprime: &[u8], z: &Vector, h: &Hint) -> [u8; SIG_BYTES] {
    let (mut w1, mut sig) = ([[0; 256]; 8], [0; SIG_BYTES]);
    mldsa::PublicKey::expand(MlDsa65, pk).unwrap().recompute(&[0; 48], z, h, &mut w1);
    let mu = mldsa::hash::mu_internal(&mldsa::hash::tr(pk), mprime);
    assert!(mldsa::encode::sig_encode(
        MlDsa65,
        &mldsa::hash::commitment_hash(MlDsa65, &mu, &w1),
        z,
        h,
        &mut sig
    ));
    sig
}
fn agrees(pk: &[u8; 1952], mprime: &[u8], sig: &[u8; SIG_BYTES], valid: bool) {
    assert_eq!(mldsa::verify_internal(MlDsa65, pk, mprime, sig), valid);
    assert_eq!(built(pk, mprime, sig), valid.then_some(true))
}

#[test]
fn signatures_and_changed_ones() {
    #[cfg(feature = "wide")]
    let _held = crate::SWITCH.lock();
    let (mut pk, mut sk, mut r) = ([0; 1952], vec![0; MlDsa65.sk_len()], Words(1));
    assert!(mldsa::sign::keygen(MlDsa65, &[7; 32], &mut pk, &mut sk));
    for len in [0, 69, 70, 205] {
        let (text, mut sig) = (vec![len as u8; len], [0; SIG_BYTES]);
        let mprime = [&[0, 0][..], &text].concat();
        assert!(mldsa::sign::sign(MlDsa65, &sk, &[], &text, &[0; 32], &mut sig));
        agrees(&pk, &mprime, &sig, true);
        for (from, to) in [(0, 48), (48, 3248), (3248, SIG_BYTES)] {
            let mut other = sig;
            other[from + r.word() as usize % (to - from)] ^= 1 << (r.word() % 8);
            agrees(&pk, &mprime, &other, false)
        }
    }
}
#[test]
fn the_bounds_on_z_and_on_hints() {
    #[cfg(feature = "wide")]
    let _held = crate::SWITCH.lock();
    let (mut pk, mut r, mprime) = ([0; 1952], Words(2), [0, 0, 1, 2, 3]);
    pk[..32].fill_with(|| r.word() as u8);
    for (v, valid) in [(524_091, true), (Q - 524_091, true), (524_092, false), (Q - 524_092, false)] {
        let mut z = [[0; 256]; 7];
        (z[0][0], z[4][255]) = (196, v);
        agrees(&pk, &mprime, &signed(&pk, &mprime, &z, &[[false; 256]; 8]), valid)
    }
    for round in 0..4 {
        let (mut z, mut h) = ([[0; 256]; 7], [[false; 256]; 8]);
        let draw = |_| if round == 0 { 0 } else { (r.word() % 1_048_183) as u32 + Q - 524_091 };
        z[..5].as_flattened_mut().iter_mut().zip((0..).map(draw)).for_each(|(x, v)| *x = v % Q);
        (0..55).for_each(|k| h[k % 6][(41 * k + 7 * round) % 256] = true);
        let mprime = &[0; 207][..if round % 2 == 0 { 5 } else { 207 }];
        agrees(&pk, mprime, &signed(&pk, mprime, &z, &h), true)
    }
    let mut h = [[false; 256]; 8];
    h[1][3] = true;
    let one = signed(&pk, &mprime, &[[0; 256]; 7], &h);
    agrees(&pk, &mprime, &one, true);
    // A padding byte, a count that falls, and a count past 55.
    for (at, byte) in [(54, 1), (58, 0), (60, 56)] {
        let mut other = one;
        other[3248 + at] = byte;
        agrees(&pk, &mprime, &other, false)
    }
}
