//! False provers of outer proofs, and provers whose nonces lie at the edge of their test. They make the vectors that
//! show which check of a verifier refuses which lie. Nothing that they make is checked before it leaves.
use crate::forms::common::Id;
use crate::forms::systems::OUTER_CODE;
use crate::outer::context::Trace;
use crate::outer::context::Wit;
use crate::outer::context::WitRecord;
use crate::outer::field::E;
use crate::outer::field::eq_eval;
use crate::outer::fold::Begun;
use crate::outer::fold::order_fixed;
use crate::outer::layout::Stack;
use crate::outer::params::Frame;
use crate::outer::params::OUTER_DIGEST_WORDS;
use crate::outer::params::OUTER_SAMPLES as SAMPLES;
use crate::outer::params::Params;
use crate::outer::params::ProofFormat;
use crate::outer::prove_outer::prove;
use crate::outer::system::Claim;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::Proof;
use crate::outer::system::System;
use crate::outer::system::kind_word;
use aggregate_verify::Message;
use gf128::outer::transcript::cheat;
use gf128::outer::transcript::cheat::Nonce;
use gf128::outer::transcript::nonce_width;
use rayon::prelude::*;

/// How a prover of an aggregate departs from the honest one. A form ignores the lies of other forms. The switches
/// behind the lies hold for the whole process, so the caller runs one proof at a time.
#[derive(Clone, Copy)]
pub enum Lie<'a> {
    /// It does not, but it leaves out the checks of its inputs and of its result.
    None,
    /// Each nonce passes its test, and fails with one more bit, or with one more eighth of a bit where the parameter
    /// set names the grinding value.
    Edge,
    /// The first nonce misses its test by an eighth of a bit. The form near category 3 ignores it.
    ShortPoint,
    /// The nonce of the first level's queries misses its test by an eighth of a bit. Near category 3 the nonces of
    /// the Keccak layers are those of Edge.
    ShortQueries,
    /// One word of a round of the Keccak layers is false.
    Layer,
    /// One word of a round of the rows is false.
    RowRound,
    /// One word of a round of the opening is false: of the last round, or of the first near category 3.
    OpeningRound,
    /// The fold answers any claims, so the accumulator is false.
    Accumulator,
    /// The transcript names the system byte of the small parameter set. The form near category 3 ignores it.
    Class,
    /// Two layers: the statement changes these bits in the first word of the first bitmap.
    Bitmap(u64),
    /// Two layers: the statement holds the digest of these messages for the first inner proof.
    Digest(&'a [Message]),
    /// Near category 3: the circuit's fold leaves a claim out.
    Table,
    /// Unregistered keys: the witness holds a false value of the first table of records, the statement holds the
    /// true one, and the accumulator is false.
    Value,
    /// Unregistered keys: the statement holds the value of the listed records for the last inner proof.
    StatedValue,
}

/// The witness that a run of the outer circuit leaves, whatever its checks say. change may alter the statement,
/// and the values of the rows then follow the witness as it is.
///
/// # Safety
/// run must keep the duties of [WitRecord::new].
pub(super) unsafe fn trace(
    sys: &System,
    fmt: &Format,
    run: impl FnOnce(&mut Wit),
    change: impl FnOnce(&mut [u64]),
) -> Trace {
    let circuit = &sys.circs()[OUTER_CODE];
    // SAFETY: the circuit is as its system placed it, and the other duties are the caller's.
    let mut c = unsafe { Wit::new(circuit) };
    run(&mut c);
    let mut t = Trace { err: None, ..c.finish() };
    let lay = t.lay;
    let mut stmt = statement(fmt, &t);
    change(&mut stmt);
    stmt.into_iter().enumerate().for_each(|(i, x)| t.w[lay.phys(lay.stmt(i))] = x);
    let w = &t.w;
    for (values, m) in t.rows.iter_mut().zip(&circuit.mats) {
        let value = |x: usize| m.row(x).iter().map(|&(y, e)| e.mul_k(w[lay.phys(y as usize)])).sum();
        values
            .par_iter_mut()
            .enumerate()
            .for_each(|(x, r)| *r = if x < m.rows() { value(x) } else { E::ZERO })
    }
    t
}
fn statement(fmt: &Format, t: &Trace) -> Vec<u64> {
    (0..fmt.len()).map(|i| t.w[t.lay.phys(t.lay.stmt(i))]).collect()
}
/// A prover of the fold that sends zeros, and a last value that closes the rounds.
pub(super) fn any_claims(st: &Stack, claims: &[Claim<E>], mut b: Begun) -> Vec<u64> {
    let g = b.tr.chal();
    let powers: Vec<E> = core::iter::successors(Some(E::ONE), |x| Some(*x * g)).take(claims.len()).collect();
    let mut claim: E = claims.iter().zip(&powers).map(|(c, p)| c.1 * *p).sum();
    let mut at = claims[0].0.clone();
    for k in order_fixed(st, b.fixed) {
        b.tr.send_e(&[E::ZERO, E::ZERO]);
        at[k] = b.tr.chal();
        claim *= at[k]
    }
    let weight: E = claims.iter().zip(&powers).map(|(c, p)| *p * eq_eval(&c.0, &at)).sum();
    b.tr.send_e(&[claim * weight.inv()]);
    b.tr.out
}

/// Places in an outer proof, counted in sent words and in nonces (aggregate-proof-system.md, section 7).
struct Places {
    /// The first word of the third layer below the top one.
    layer: usize,
    /// The first word of the last five rounds of the rows.
    low_rows: usize,
    /// The count of all words.
    end: usize,
    /// The nonces whose grinding values a parameter set names: that of step 6, then those of the queries.
    named: Vec<usize>,
}
impl Places {
    fn of(p: &Params) -> Self {
        let (lu, lf, m) = (p.lay.lu, p.lay.lb_front(), p.lay.m());
        let fv = lu + 1 + lf;
        // An element has two words. A layer ends in five values, and each round takes a nonce.
        let (top, lower) = (2 * (2 * (6 + lu) + 3 * (4 + lf) + 5), 2 * (27 + 2 * fv + 5));
        // The counter, the root and the first halves; the layers; the linear check, the slices and the rows.
        let layers = 1 + OUTER_DIGEST_WORDS + 4 * SAMPLES;
        let low_rows = layers + top + 5 * lower + 4 * (6 + lf) + 128 + 4 * (m - 5);
        let (mut word, mut nonce) = (low_rows + 30 + 12, 1 + 6 * (10 + fv) + 6 + lf + 1 + m);
        let mut named = vec![nonce];
        for (i, l) in p.levels.iter().enumerate() {
            let more = i + 1 < p.levels.len();
            let table = if more { OUTER_DIGEST_WORDS + 4 * SAMPLES } else { 2 << p.n_after(i) };
            // The folds, the halves between them, the next root with its halves or the last table, and the overflow.
            word += 8 * l.k + 4 * SAMPLES * (l.k - 1) + table + 2 * l.k;
            nonce += 2 * l.k;
            named.push(nonce)
        }
        Self { layer: layers + top + 2 * lower, low_rows, end: word + 4 * p.final_vars(), named }
    }
}

/// The outer proof of a trace under a lie. claim changes the statement that the transcript names.
pub(super) fn outer(
    sys: &System,
    kind: &Kind,
    small: u8,
    t: &Trace,
    id: &Id,
    lie: Lie,
    claim: impl FnOnce(&mut [u64]),
) -> Proof {
    let (at, mut kind, mut stmt) = (Places::of(&kind.params), kind.clone(), statement(&kind.fmt, t));
    claim(&mut stmt);
    if let (Lie::Class, Some(frame)) = (lie, kind.params.frame()) {
        kind.params.format = ProofFormat::Outer(Frame { class: small, ..frame })
    }
    let word = match lie {
        Lie::Layer => Some(at.layer),
        Lie::RowRound => Some(at.low_rows),
        Lie::OpeningRound => Some(at.end - 1),
        _ => None,
    };
    let short = match lie {
        Lie::ShortPoint => Some(0),
        Lie::ShortQueries => Some(at.named[1]),
        _ => None,
    };
    let (edge, first) =
        (matches!(lie, Lie::Edge), [&id[..], &[kind_word(&kind)], &stmt[Format::LEVEL..]].concat());
    // A wanted nonce need not exist within its width. The next counter word gives other rounds.
    let attempt = |counter| {
        let named = at.named.clone();
        let want = move |j| match edge {
            true => Some(if named.contains(&j) { Nonce::Eighth } else { Nonce::Bit }),
            false => (short == Some(j)).then_some(Nonce::Short),
        };
        cheat::change_word(word);
        let (words, seen) =
            cheat::with_nonces(nonce_width, want, || prove(sys, &kind, OUTER_CODE, t, &first, counter));
        let sent = cheat::sent();
        cheat::change_word(None);
        assert_eq!(
            (sent, seen.places.len()),
            (at.end, at.named[at.named.len() - 1] + 1 + kind.params.final_vars())
        );
        words.ok().filter(|_| !seen.missed)
    };
    let words = (0..16).find_map(attempt).expect("a counter word below 16 serves");
    Proof { ty: OUTER_CODE, stmt, words }
}
