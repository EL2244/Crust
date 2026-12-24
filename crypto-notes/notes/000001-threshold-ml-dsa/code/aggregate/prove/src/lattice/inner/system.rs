//! The prover of the inner proof (aggregate-inner-proof.md, sections 2 to 10): the slots and the digest in
//! the witness, the ring check and the arithmetic table in both halves, the link, the links on O1, then the
//! Boolean half and the opening. The items of circuits::lattice::inner::system are re-exported here.

pub use circuits::lattice::inner::system::*;

use super::arithmetic::GClaims;
use super::arithmetic::LinkVals;
use super::arithmetic::{self};
use super::digest;
use super::key_table::Draw;
use super::key_table::KeyTable;
use super::link;
use super::ring_check::Instance;
use super::ring_check::{self};
use super::witness;
use crate::boolean::circuit::BySlot;
use crate::boolean::circuit::Witness;
use crate::boolean::field::E;
use crate::boolean::opening;
use crate::boolean::second_group::SecondGroupProve;
use crate::boolean::setup::ProverSession;
use crate::boolean::setup::SALT;
use crate::boolean::simd::Buf;
use crate::forms::messages::Words;
use crate::lattice::fq::DF;
use crate::outer::exponent::TW;
use crate::outer::exponent::XTab;
use crate::outer::hash::Salt;
use rayon::prelude::*;

#[cfg(not(feature = "module"))]
mod any_keys;
#[cfg(not(feature = "module"))]
pub use any_keys::*;

/// The 23-bit tau limbs of k rows from row first, in half pi of the filled arithmetic table.
fn taus(tab: &XTab, pi: usize, first: usize, k: usize) -> Vec<[u32; DF]> {
    let w = tab.half(pi);
    (first..first + k)
        .map(|r| core::array::from_fn(|t| (w[r * TW + t / 2] >> (32 * (t % 2)) & 0x7f_ffff) as u32))
        .collect()
}

/// The inner proof of these signers (rising offsets) with their signatures, on one message: the digest words,
/// then the proof's words. Err(j): the j-th signer's signature is not valid. Err(usize::MAX): no spare slot
/// can be filled for this message.
pub(crate) fn prove_one_message(
    s: &InnerSystem,
    key_table: &KeyTable,
    signers: &[usize],
    sigs: &[&[u8; crate::lattice::set::SIG_BYTES]],
    salt: [u64; SALT],
) -> Result<Vec<u64>, usize> {
    prove_in(s, key_table, signers, sigs, None, salt)
}
/// prove_one_message with a message for each slot, on a class after set_each. slots holds the words of each
/// active slot, the spare slots first, and the digest that names them ends the statement.
pub(crate) fn prove_each(
    s: &InnerSystem,
    key_table: &KeyTable,
    signers: &[usize],
    sigs: &[&[u8; crate::lattice::set::SIG_BYTES]],
    digest: &[u64],
    slots: &[Words],
    salt: [u64; SALT],
) -> Result<Vec<u64>, usize> {
    assert!(
        slots.len() == digest::SPARE + signers.len() && s.setup.prep.public_words().iter().all(|x| *x == 0)
    );
    prove_in(s, key_table, signers, sigs, Some((digest, slots)), salt)
}
/// M' from words(M'), or none if the words do not end as a padded message does.
fn unpadded(w: &Words) -> Option<Vec<u8>> {
    let mut b: Vec<u8> = w[..if w[26] == 0 { 9 } else { 26 }].iter().flat_map(|x| x.to_le_bytes()).collect();
    *b.last_mut()? ^= 0x80;
    b.truncate(b.iter().rposition(|x| *x != 0)? + 1);
    (b.pop() == Some(0x1f)).then_some(b)
}
/// The prover of both: each, if given, holds the digest of the messages and the words of each slot.
fn prove_in(
    s: &InnerSystem,
    key_table: &KeyTable,
    signers: &[usize],
    sigs: &[&[u8; crate::lattice::set::SIG_BYTES]],
    each: Option<(&[u64], &[Words])>,
    salt: [u64; SALT],
) -> Result<Vec<u64>, usize> {
    let own = Parts { keys: &key_table.keys, sums: &|_| (), words: &|_| () };
    prove_from(s, key_table, signers, sigs, each, salt, &own)
}
/// What the honest prover takes as it is, and a test may change.
pub(crate) struct Parts<'a> {
    /// The keys under which the slots are filled, by offset.
    pub(crate) keys: &'a [ring_check::KeyRows],
    /// A change of the digest's sums, before the spare slots take them.
    pub(crate) sums: &'a (dyn Fn(&mut digest::DigestSums) + Sync),
    /// A change of the digest words that the statement shows.
    pub(crate) words: &'a dyn Fn(&mut [u64]),
}
/// prove_in from these parts.
pub(crate) fn prove_from(
    s: &InnerSystem,
    key_table: &KeyTable,
    signers: &[usize],
    sigs: &[&[u8; crate::lattice::set::SIG_BYTES]],
    each: Option<(&[u64], &[Words])>,
    salt: [u64; SALT],
    parts: &Parts,
) -> Result<Vec<u64>, usize> {
    let (n, su, l) = (s.p.log_keys, &s.setup, &s.layout);
    let cnt = digest::SPARE + signers.len();
    assert!(
        (!signers.is_empty())
            && cnt <= 1 << n
            && signers.windows(2).all(|x| x[0] < x[1])
            && signers.last().is_none_or(|&x| x < key_table.n_keys)
    );
    let log_words = su.prep.circuit.log_words();
    // The witness takes cleared memory from the pool, where a fresh mapping would fault page by page while
    // the threads fill it.
    let data = Buf::pooled_zeroed(1 << (n + log_words));
    let by_slot = each.map_or_else(BySlot::default, |x| BySlot::new(n, &su.prep.public, x.1));
    let mut w = Witness { log_words, data, by_slot, ..Witness::new(n, 0) };
    let spare = each.map_or(Some(s.mprime.clone()), |x| unpadded(&x.1[0])).ok_or(usize::MAX)?;
    let pair = |offset: usize, pi: usize, t: usize| key_table.row(offset, pi, super::ring_check::NP + t);
    let make = |d: &[digest::Digits]| {
        let mut sums = digest::digest_sums(|j, pi, t| pair(signers[j], pi, t), d);
        (parts.sums)(&mut sums);
        sums
    };
    let digested =
        witness::build_registered(parts.keys, &make, signers, sigs, &spare, &su.prep.circuit, l, &mut w)?;
    let bitmap = s.bitmap(signers);
    #[cfg(test)]
    let bitmap = match crate::LIE.get() {
        crate::Lie::Index(x) => s.bitmap(&[signers, &[x]].concat()),
        _ => bitmap,
    };
    let mut words = digest::words(&w, l);
    (parts.words)(&mut words);
    let mut stmt = [s.stmt_prefix(), key_table.com_words(), bitmap.clone(), vec![cnt as u64]].concat();
    let (public, digest) = each.map_or((su.prep.public.len(), &[][..]), |x| (0, x.0));
    stmt.extend(digest);
    stmt.resize(stmt.len() + s.pad(public, stmt.len()), 0);
    stmt.extend(&words);
    let inst = Instance {
        key_table,
        signers: signers.to_vec(),
        slots: digested.slots,
        digits: digested.digits,
        quot: digested.quot,
    };
    let links = |ses: &mut ProverSession, lo: &link::Out| {
        digest::prover_links(&mut ses.tr, &mut ses.links, &lo.l, l.plane_base, &words, n)
    };
    let pf = rounds(s, &s.salt, &w, [&w.data[l.plane_base << n..], &[]], &stmt, salt, &inst, &bitmap, links);
    Ok([words, pf].concat())
}
/// The proof's words after the digest words, from the statement on. block_l holds the slots' plane blocks
/// word by word, and lane the planes of their keys where the slots hold them. links pushes the links on O1.
#[allow(clippy::too_many_arguments)]
fn rounds(
    s: &InnerSystem,
    chains: &Salt,
    w: &Witness,
    [block_l, lane]: [&[u64]; 2],
    stmt: &[u64],
    salt: [u64; SALT],
    inst: &Instance,
    bitmap: &[u64],
    links: impl FnOnce(&mut ProverSession, &link::Out),
) -> Vec<u64> {
    let (n, su, cnt, keyless) = (s.p.log_keys, &s.setup, inst.slots.len(), s.p.keyless);
    let shape = if keyless { link::Shape::any(n) } else { link::Shape::registered(n) };
    let tr = crate::boolean::transcript::Prover::salted(su.cfg.level.into(), chains);
    let mut ses = ProverSession::start_on(su, w, stmt, salt, tr);
    ses.closing = Some(cnt);
    let hc = s.lay.hc;
    let mut c2 = None;
    let fr = ring_check::prove(&mut ses.tr, inst, |tr, cols| {
        let x = su.commit_oracle(1, 0, &cols.chunks(2 << hc).collect::<Vec<_>>(), tr);
        c2 = Some((x, cols))
    });
    let ((o2, smp2, t2), c2) = c2.expect("the ring check commits O2");
    let tab = super::recorder::fill(s, &fr.clear, &fr.ints, if keyless { &[] } else { &inst.signers });
    let word = |pi: usize, j: usize, k: usize| {
        let (r, wd, h) = s.lay.cols[j];
        tab.half(pi)[tab.region(r) + ((h << hc) + k) * TW + wd]
    };
    let on_table: Vec<Vec<u64>> = s
        .kept
        .par_iter()
        .map(|j| (0..1usize << hc).flat_map(|k| [word(0, *j, k), word(1, *j, k)]).collect())
        .collect();
    let c3r: Vec<&[u64]> = on_table.iter().map(|c| &c[..]).collect();
    let (o3, smp3, t3) = su.commit_oracle(1, 1, &c3r, &mut ses.tr);
    ring_check::grind(&mut ses.tr, Draw::r0(n));
    let ch = arithmetic::draw(&mut ses.tr, &tab);
    let et: [Vec<[u32; DF]>; 2] = core::array::from_fn(|pi| taus(&tab, pi, tab.we.0, 4 << n));
    let kt: [Vec<[u32; DF]>; 2] = core::array::from_fn(|pi| taus(&tab, pi, tab.wk.0, 1 << n));
    let inputs: [link::Input; 2] = core::array::from_fn(|pi| link::Input {
        shape,
        s: cnt,
        l: block_l,
        f: &fr.f[pi],
        e_tau: &et[pi],
        k_tau: &kt[pi],
        eta: ch.eta,
    });
    let at = if keyless { taus(&tab, 0, tab.wa.0, ring_check::WA_LEAVES << n) } else { vec![] };
    let prepare = || link::prepare(&inputs, keyless.then_some(&link::Lane { words: lane, a_tau: &at }));
    let (mut lp, tab) = (None, &tab);
    let (link, fx) = (&mut lp, &arithmetic::fixed(tab, &ch.eta));
    let ((lp, tree), pre) = rayon::join(
        move || {
            let lp = &*link.insert(prepare());
            (lp, link::build(lp))
        },
        move || {
            let half = arithmetic::pre_a(fx);
            arithmetic::pre_b(tab, half)
        },
    );
    let (ll, nn) = tree.ll_nn();
    let mut lo = None;
    let out = arithmetic::prove_from(
        &mut ses.tr,
        &arithmetic::Input { tab, link: &LinkVals { ll, nn }, bitmap, s: cnt, hc },
        &ch,
        fx,
        pre,
        |tr, row_claims| {
            // The link's point is R1's coordinates on the link block, then the half, which is R1's last.
            let ic = link::InClaim {
                xi: [&row_claims.pt[..shape.form().lk()], &row_claims.pt[row_claims.pt.len() - 1..]].concat(),
                ll: row_claims.ll,
                nl: row_claims.nl,
            };
            let o = link::prove(tr, lp, tree, &ic);
            let g = GClaims {
                g: (o.g_pt.clone(), o.g_value),
                gk: (o.gk_pt.clone(), o.gk_value),
                ga: o.ga.clone(),
            };
            lo = Some(o);
            g
        },
    );
    let lo = lo.expect("the arithmetic table's prover runs the link");
    let mut on_fold = fold_claim(s, &lo);
    // The claim on O2 has its half coordinate first among the rows: row 2 k + hf is row k of half hf.
    on_fold.p_row.insert(0, lo.k_half);
    let (claims, tables): (Vec<opening::Claim>, Vec<_>) =
        [(smp2, Some(t2)), (smp3, Some(t3)), (on_fold, None)]
            .into_iter()
            .chain(out.iter().map(|c| (table_claim(s, c), None)))
            .unzip();
    links(&mut ses, &lo);
    ses.finish_with(
        w,
        vec![opening::GroupData {
            oracles: vec![&o2, &o3],
            cols: vec![c2.chunks(2 << hc).collect(), c3r],
            claims: &claims,
            tables,
        }],
    )
}
/// A claim on O3 as a claim of group 1. Its weights on the columns that are not committed are dropped.
fn table_claim(s: &InnerSystem, c: &arithmetic::TableColumns) -> opening::Claim {
    let h = 1usize << s.half();
    let mut w = vec![E::ZERO; 2 * h];
    for (i, j) in s.kept.iter().enumerate() {
        w[h + i] = c.wcol[*j]
    }
    opening::Claim {
        w_col: opening::Weights::Table(w),
        w_bit: opening::Weights::Table(c.wbit.clone()),
        p_row: c.prow.clone(),
        value: c.value,
    }
}
/// The link's claim on O2 as a claim of group 1 (aggregate-inner-proof.md, section 9): bit weights on the
/// key's low 6 coordinates, rows on the key's others, l and the plane's low m1 - nu coordinates, and columns
/// on the plane's others.
fn fold_claim(s: &InnerSystem, o: &link::Out) -> opening::Claim {
    let k = s.pi_rows();
    let mut col = o.k_pi[k..].to_vec();
    col.resize(s.half() + 1, E::ZERO);
    opening::Claim {
        w_col: opening::Weights::Eq(col),
        w_bit: opening::Weights::Eq(o.k_key[..6].to_vec()),
        p_row: [&o.k_key[6..], &o.k_u[..], &o.k_pi[..k]].concat(),
        value: o.k_value,
    }
}
