//! The arithmetic table of a proof, filled from the class's plan (aggregate-inner-proof.md, section 6). The
//! wirings gamma, beta and alpha name the terms of every row, so a proof needs no new recording of the
//! equations: it adds up each row's terms in the order in which the recorder made the rows. The items of the
//! trusted side are re-exported here.

pub use circuits::lattice::inner::recorder::*;

use super::digest::SPARE;
use super::ring_check::CLASS_LA;
use super::ring_check::CLASS_LS;
use super::ring_check::Clear;
use super::ring_check::LO;
use super::ring_check::LinkInts;
use super::system::InnerSystem;
use crate::lattice::fq::PRIMES;
use crate::outer::exponent::CF;
use crate::outer::exponent::Class;
use crate::outer::exponent::DF;
use crate::outer::exponent::DFP;
use crate::outer::exponent::KS;
use crate::outer::exponent::LG;
use crate::outer::exponent::LIMB;
use crate::outer::exponent::NONE;
use crate::outer::exponent::TW;
use crate::outer::exponent::XTab;
use crate::outer::exponent::set_bits;
use rayon::prelude::*;

// A row has at most 2^LG cells of nine terms, and a term is a limb times CF times a residue, each below 2^23,
// so a row's integers fit 64 bits.
const _: () = assert!((((DF << LG) as u128 * CF as u128) << (2 * LIMB)) < 1 << 64);

/// CF a, then a: coordinate t of a X^v modulo X^9 - CF is entry 9 - v + t.
type Turns = [u32; 2 * DF];

/// Writes the 32-bit fields tau into words, two to a word, low half first.
fn put(words: &mut [u64], tau: impl Iterator<Item = u32>) {
    for (i, x) in tau.enumerate() {
        words[i / 2] |= (x as u64) << (32 * (i % 2))
    }
}
/// The integers of the row at place p: the sum of its terms.
#[inline(always)]
fn terms(t: &XTab, words: &[u64], turns: &[Turns], p: usize) -> [u64; DF] {
    let mut sum = [0u64; DF];
    for &c in t.gamma[p << LG..][..1 << LG].iter().take_while(|c| **c != NONE) {
        let (beta, alpha) = (&t.beta[c as usize * DFP..][..DF], &t.alpha[c as usize * DFP..][..DF]);
        for (&b, &a) in beta.iter().zip(alpha).take_while(|x| *x.0 != NONE) {
            let limb = (words[a as usize / 2] >> (32 * (a % 2))) & ((1 << LIMB) - 1);
            let (row, v) = match (b as usize).checked_sub(2 * t.rows()) {
                None => (b as usize, 0),
                Some(i) => (t.mult + i % (1 << t.lm), 1 + (i >> t.lm)),
            };
            for (s, x) in sum.iter_mut().zip(&turns[row][DF - v..]) {
                *s += limb * *x as u64
            }
        }
    }
    sum
}
/// The words of the half with prime Q, into zeroed words.
fn half<const Q: u64>(
    s: &InnerSystem,
    signers: &[usize],
    konsts: &[(usize, u64)],
    cl: &Clear,
    li: &LinkInts,
    words: &mut [u64],
) {
    let t = &s.shape;
    let (clear, at) = clear_layout(&cl.items);
    // With unregistered keys there is no link row for the segment of tr.
    let no_tr = if t.wa == (0, 0) { 0 } else { LO };
    assert!(
        at == s.clear_at
            && clear.len() <= t.nclear
            && li.tk.len() == LO * DF
            && li.t.len() + LO * DF + li.ta.len() == t.link_at.len() + no_tr,
        "this proof's clear items and link integers do not follow the class plan"
    );
    words[t.clear..][..clear.len()].copy_from_slice(&clear);
    for &(o, w) in konsts {
        words[t.clear + o] = w
    }
    let inside = |p: usize, b: (usize, usize)| p >> b.1 == b.0 >> b.1;
    // No row reads a row of WK or WA, or a row of WE but the first of its slot, so these wait for the
    // parallel pass below.
    let unread = |p: usize| {
        t.class[p] == Class::Plain
            && (inside(p, t.wk)
                || (inside(p, t.we) && !p.is_multiple_of(4))
                || (no_tr > 0 && inside(p, t.wa)))
    };
    let (mut ints, mut turns) = (vec![[0; DF]; t.rows()], vec![[0; 2 * DF]; t.rows()]);
    let mut links = t.link_at.iter();
    for &p in s.pos.iter().filter(|p| !unread(**p)) {
        ints[p] = match t.class[p] {
            Class::One => core::array::from_fn(|i| (i == 0) as u64),
            Class::Link => {
                let &(class, i, _) = links.next().expect("the link rows in the order of their making");
                let i = i as usize;
                match class {
                    CLASS_LS => li.t[i],
                    CLASS_LA => li.ta[i],
                    _ => li.tk[DF * (i % LO) + i / LO],
                }
            }
            _ => terms(t, words, &turns, p),
        };
        let tau = ints[p].map(|x| (x % Q) as u32);
        assert!(
            t.class[p] != Class::Check || tau == [0; DF] || !crate::honest(),
            "the check at row {p} fails for the honest prover"
        );
        turns[p] = core::array::from_fn(|i| if i < DF { CF as u32 * tau[i] } else { tau[i - DF] });
        put(&mut words[p * TW..], tau.into_iter());
        // A signer's entry of EH is a copy of the first row of WE of its slot.
        let at = p.wrapping_sub(t.we.0 + 4 * SPARE);
        if let Some(&key) = signers.get(at / 4) {
            put(&mut words[t.ehat + key * TW..], tau.into_iter())
        }
    }
    let late = ints.par_iter_mut().enumerate().with_min_len(64).filter(|r| unread(r.0));
    late.for_each(|(p, v)| *v = terms(t, words, &turns, p));
    let ((taus, kps), kb) = (words.split_at_mut(t.kp), crate::outer::exponent::kb(t.nkeys));
    let rows = taus.par_chunks_mut(TW).zip(kps.par_chunks_mut(TW)).zip(&ints).enumerate();
    rows.with_min_len(64).for_each(|(p, ((tau, kp), v))| {
        if unread(p) {
            put(tau, v.iter().map(|x| (x % Q) as u32))
        }
        for (i, x) in v.iter().enumerate() {
            assert!(
                (x / Q) >> kb == 0,
                "a row's integer is too wide for tau + q k at the width of its class"
            );
            set_bits(kp, KS * i, kb, x / Q)
        }
    })
}
/// The table of both halves of a proof. signers[j] is the offset of slot SPARE + j, and the offsets rise.
pub fn fill(s: &InnerSystem, clear: &[Clear; 2], ints: &[LinkInts; 2], signers: &[usize]) -> XTab {
    let t = &s.shape;
    assert!(
        SPARE + signers.len() <= 1 << (t.we.1 - 2)
            && signers.iter().all(|k| *k < t.nkeys)
            && signers.is_sorted_by(|a, b| a < b),
        "rising offsets that fit the slots"
    );
    let mut words: Vec<u64> = (0..2 << t.l3).into_par_iter().with_min_len(4096).map(|_| 0).collect();
    let (a, b) = words.split_at_mut(1 << t.l3);
    rayon::join(
        || half::<{ PRIMES[0] as u64 }>(s, signers, &s.konsts[0], &clear[0], &ints[0], a),
        || half::<{ PRIMES[1] as u64 }>(s, signers, &s.konsts[1], &clear[1], &ints[1], b),
    );
    XTab { words, ..t.clone() }
}
