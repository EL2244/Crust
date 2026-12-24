//! The verifier of the inner format, in any context (moraine-tree.md, section 2).
use super::super::context::Child;
use super::super::context::Ctx;
use super::super::context::Native;
use super::super::hash::TAG_BOUND;
use super::super::keccak_layers;
use super::super::linear_check;
use super::super::opening;
use super::super::transcript::Verifier;
use super::*;

/// The length of every proof of a kind in the inner format.
pub fn proof_words(st: &Stack, k: &Kind) -> usize {
    verify_inner_format(st, k, &mut Native::new(), 0, 0, &Proof::default()).1
}

/// A proof with its statement.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Proof {
    /// The table number of its circuit.
    pub ty: usize,
    /// The statement.
    pub stmt: Vec<u64>,
    /// The words of the proof.
    pub words: Vec<u64>,
}
impl Proof {
    /// The level word of the statement.
    pub fn level(&self) -> u64 {
        self.stmt[Format::LEVEL]
    }
}
/// A claim on the stack: a point and a value.
pub type Claim<V> = (Vec<V>, V);
/// What the verifier leaves.
#[must_use = "the deferred claims carry the soundness of the proof"]
pub struct Verified<V> {
    /// The statement, as the transcript absorbed it.
    pub stmt: Vec<V>,
    /// The claims on the tables, which the caller must fold or evaluate.
    pub fresh: Vec<Claim<V>>,
}

/// The kind's index, in the high half of the transcript's first word.
pub fn kind_word(k: &Kind) -> u64 {
    (k.ix as u64) << 32
}

/// Reduces a proof to its fresh claim. It accepts any statement whose claim is false, so the claim carries
/// the soundness. The table number is `code` above its low `free` bits, which the prover chooses.
pub fn verify_inner_format<C: Ctx>(
    st: &Stack,
    k: &Kind,
    c: &mut C,
    free: usize,
    code: usize,
    pf: &Proof,
) -> (Verified<C::V>, usize) {
    assert!(!k.params.last(), "a proof in the inner format");
    assert!(free <= st.lty && code >> st.lty == 0);
    c.note_child(Child { free, code, ix: k.ix as usize, kind: k.words(), st: *st });
    let ty: Vec<C::V> = (0..st.lty)
        .map(|i| {
            if i < free {
                c.hint_k_as((pf.ty >> i & 1) as u64, "child type bit")
            } else {
                c.ck((code >> i & 1) as u64)
            }
        })
        .collect();
    c.assert_bits(&ty[..free]);
    check_in(st, k, c, &ty, pf)
}
pub(super) fn check_in<C: Ctx>(
    st: &Stack,
    k: &Kind,
    c: &mut C,
    ty: &[C::V],
    pf: &Proof,
) -> (Verified<C::V>, usize) {
    assert!(
        ty.len() == st.lty && k.params.lay.mu <= st.mu && k.params.lay.m() <= st.m,
        "the kind fits the stack"
    );
    c.note_check();
    let p = &k.params;
    let lay = p.lay;
    let word = |i: usize| pf.stmt.get(i).copied().unwrap_or(0);
    let level = c.hint_k_as(word(Format::LEVEL), "child level");
    // The level is the tag: odd and below 2^16.
    let hi = c.and(&level, &c.ck(!(TAG_BOUND - 1) | 1));
    c.assert_eq_k(&hi, &c.one(), "level");
    let mut tr = Verifier::new(c, &pf.words, &level);
    let tw = (0..ty.len()).fold(c.ck(kind_word(k)), |s, i| c.add(&s, &c.scale(&ty[i], E::from_k(1 << i))));
    tr.absorb(c, &tw);
    tr.absorb(c, &level);
    // Word 0 and the padding are constants. A word 0 of the prover's choice would void each constant row of
    // the child.
    let word0 = c.one();
    let mut stmt = vec![word0, level.clone()];
    let len = k.fmt.len();
    c.each("statement", len.div_ceil(16), |c, n| {
        for i in (16 * n).max(Format::KEY)..len.min(16 * n + 16) {
            if k.fmt.is_pad(i) {
                let z = c.zero();
                tr.absorb(c, &z);
                stmt.push(z)
            } else {
                stmt.push(tr.absorb_free(c, word(i)))
            }
        }
        if 16 * n + 16 <= len {
            tr.boundary(c)
        }
    });
    tr.read_k(c);
    let cap = tr.read_digests(c, 1 << p.capb(0));
    let form = keccak_layers::verify(&lay, c, &mut tr);
    let rs = linear_check::verify(&lay, c, &mut tr, &form);
    let rc = rows::verify(lay.m(), c, &mut tr);
    let tau = rows::power_point_v(c, &mut tr, rows::stmt_chals(&lay));
    let m = tr.chals(c, 2);
    let sv = rows::stmt_eval(c, &stmt, &tau);
    let a = c.mul(&m[0], &rc.target);
    let b = c.mul(&m[1], &sv);
    let target = c.sum(&[rs.target.clone(), a, b]);
    let mut fresh = Vec::new();
    opening::verify_open(p, c, &mut tr, cap, &level, opening::DOMS, &target, |c, tr, pt| {
        let vm = tr.read_e(c);
        let fw = linear_check::weight_at(c, &rs, pt);
        let s = rows::stmt_weight_at(&lay, c, &tau, pt);
        let s = c.mul(&m[1], &s);
        let v = c.mul(&m[0], &vm);
        let pad = |c: &C, v: Vec<C::V>, n: usize| {
            let mut v = v;
            v.resize(n, c.zero());
            v
        };
        let col = pad(c, lay.logical(pt), st.mu);
        let row = pad(c, rc.rx.clone(), st.m);
        fresh.push(([&col[..], &row[..], &rc.rs[..], ty].concat(), vm));
        c.sum(&[fw, v, s])
    });
    tr.digest(c);
    (Verified { stmt, fresh }, tr.consumed())
}

/// The accumulator that a statement carries.
pub fn stmt_acc<C: Ctx>(f: &Format, c: &C, stmt: &[C::V]) -> Claim<C::V> {
    let at = |i: usize| c.join(&stmt[Format::acc_word(i)..][..ED]);
    ((0..f.acc_vars).rev().map(at).collect(), at(f.acc_vars))
}
