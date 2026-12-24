//! The outer relation of two-layer aggregates (moraine-two-layer.md, section 8): its statement, its circuit
//! over k inner proofs with a message for each slot, and the builder of its systems. The inner proofs may
//! come from any shards and may overlap.

pub use crate::forms::common::Class;
pub use crate::forms::common::ParamSet;
use crate::forms::common::*;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::messages;
use crate::forms::systems;
use crate::forms::systems::OUTER_CODE;
use crate::forms::systems::SYS_OUTER;
use crate::lattice::inner::digest::shape;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Shape;
use crate::outer::field::E;
use crate::outer::fold::AccProver;
use crate::outer::fold::Fixed;
use crate::outer::fold::no_proof;
use crate::outer::hash::Salt;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::layout::Stack;
use crate::outer::params::Params;
use crate::outer::place::Memo;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::List;
use crate::outer::system::System;
use crate::outer::system::Type;
use crate::outer::tile;
use std::sync::Arc;

/// The version byte of the form, which the first word of every system's label holds.
pub const VERSION: u64 = shape::VERSION;

/// The loop over the inner proofs, whose iterations are placed side by side.
pub const INNER_LOOP: &str = "inner proof";
/// The folds of the commitment's first level, after which the layout's cut keeps whole columns.
pub const FIRST_FOLDS: usize = 6;

/// One system: a class, the count k of inner proofs and a parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// The class of the lists that the system serves.
    pub class: Class,
    /// The count of inner proofs in an aggregate, 1 or 4.
    pub k: usize,
    /// The parameter set.
    pub param_set: ParamSet,
}
// The module digest has system bytes of its own, so that no aggregate of one digest reads as the other's.
/// The circuits as (lc, ln, k), each with the system byte of its small parameter set. The fast set's byte is
/// two more (moraine-two-layer.md, section 2).
#[cfg(feature = "module")]
pub const CIRCUITS: [(usize, usize, usize, u8); 6] =
    [(8, 8, 1, 16), (8, 8, 4, 20), (10, 10, 1, 24), (10, 10, 4, 28), (14, 12, 1, 48), (14, 12, 4, 52)];
/// The circuits as (lc, ln, k), each with the system byte of its small parameter set. The fast set's byte is two
/// more (moraine-two-layer.md, section 2).
#[cfg(not(feature = "module"))]
pub const CIRCUITS: [(usize, usize, usize, u8); 6] =
    [(8, 8, 1, 17), (8, 8, 4, 21), (10, 10, 1, 113), (10, 10, 4, 117), (14, 12, 1, 25), (14, 12, 4, 121)];
/// The systems of a class, by rising k, with the two parameter sets of a circuit side by side.
pub fn forms(class: Class) -> Vec<Form> {
    let mut ks: Vec<usize> =
        CIRCUITS.iter().filter(|c| (c.0, c.1) == (class.lc, class.ln)).map(|c| c.2).collect();
    ks.sort_unstable();
    ks.into_iter()
        .flat_map(|k| [ParamSet::Small, ParamSet::Fast].map(|param_set| Form { class, k, param_set }))
        .collect()
}
impl Form {
    /// The system byte: the aggregate's first byte, and the class of each call of the outer transcript.
    pub fn byte(&self) -> u8 {
        let listed = CIRCUITS.iter().find(|c| (c.0, c.1, c.2) == (self.class.lc, self.class.ln, self.k));
        listed.expect("a listed circuit").3 + 2 * self.param_set as u8
    }
    /// The first word of the system's key (aggregate-proof-system.md, section 6).
    pub fn label(&self) -> u64 {
        let (lc, ln) = (self.class.lc as u64, self.class.ln as u64);
        VERSION | lc << 8 | ln << 16 | SYS_OUTER << 24 | u64::from(self.byte()) << 48
    }
}

/// The count of statement words that an inner proof shows: the digits of its shard's number, its bitmap and
/// its message digest md.
pub(crate) fn shown(class: Class) -> usize {
    class.height() + (class.bitmap() >> class.height()) + HW
}
/// The statement's format: the accumulator over the stack's coordinates, and the words that each inner proof
/// shows.
pub fn format(st: &Stack, class: Class, k: usize) -> Format {
    Format { acc_vars: st.vars(), payload: k * shown(class) }
}

/// The fixed coordinates of the accumulator. The inner proof's tables gain a column coordinate for each
/// doubling of its slots above 2^10.
pub fn accumulator(ln: usize) -> Fixed {
    Fixed { cols: ACCUMULATOR.cols.max(ln + 9), ..ACCUMULATOR }
}

/// The circuit's witness. Missing words read as zero, so the default value serves to record the circuit.
#[derive(Clone, Debug, Default)]
pub struct Witness {
    /// The salt of the inner hash.
    pub salt: Salt,
    /// Each inner proof's shard, path, commitment, bitmap and words. Its lanes hold the message digest md,
    /// then the value of its message table at the point of its claim.
    pub proofs: Vec<InnerWitness>,
}
impl Witness {
    /// The witness of k inner proofs from at most k: the last one fills the places that are left.
    pub fn filled(k: usize, salt: &Salt, mut proofs: Vec<InnerWitness>) -> Self {
        let last = proofs.last().cloned().unwrap_or_default();
        proofs.resize(k, last);
        Self { salt: *salt, proofs }
    }
}

/// The outer circuit (moraine-two-layer.md, section 8): the level and the salt; for each inner proof, its
/// shard's descriptor climbed to top and its inner verifier on the statement's bitmap and md; then one fold
/// of all claims, those on the message tables among them.
#[allow(clippy::too_many_arguments)]
pub fn circuit<C: Ctx>(
    c: &mut C,
    class: Class,
    k: usize,
    b: &StackedInner,
    key: &Digest,
    w: &Witness,
    acc: impl AccProver,
) {
    let at = format(&b.st, class, k).payload_at();
    let level = constant_level(c, OUTER_LEVEL);
    let mut key: Vec<C::V> = stated_key(c, key);
    let salt = stated_salt(c, &w.salt);
    c.set_salt(salt);
    let (zero, one) = (c.zero(), c.one());
    let (none, height) = (InnerWitness::default(), class.height());
    let words = class.bitmap() >> height;
    // The words that each inner proof shows are hints here and are tied to the statement below, so that all
    // iterations of the loop are alike.
    let outs = c.par_each(INNER_LOOP, k, |c, j| {
        let inner = w.proofs.get(j).unwrap_or(&none);
        let (com, root) = hashed_descriptor(c, b, &inner.com);
        let digit = |l: usize| (inner.shard >> l & 1) as u64;
        let shard: Vec<C::V> = (0..height).map(|l| c.hint_k_as(digit(l), "shard digit")).collect();
        let sides: Vec<[C::V; 2]> = shard.iter().map(|s| [c.add(s, &one), s.clone()]).collect();
        let root = climbed(c, inner, &sides, root);
        let bits: Vec<C::V> = (0..words).map(|i| c.hint_k_as(word(&inner.bits, i), "bitmap word")).collect();
        let digest: Vec<C::V> = (0..HW).map(|i| c.hint_k_as(word(&inner.lanes, i), "digest word")).collect();
        let mv = E(core::array::from_fn(|i| word(&inner.lanes, HW + i)));
        let (claims, message) = b.verify_each(c, &digest, &com, &bits, &inner.proof, |_, _| mv);
        (root, [shard, bits, digest].concat(), claims, message)
    });
    // top is named once, so that a run on values also compares the inner proofs with each other.
    let root: Vec<C::V> = (0..HW).map(|i| c.stmt_word(Format::ROOT + i, c.valk(&outs[0].0[i]))).collect();
    c.each("two layers root", k, |c, j| {
        for (x, y) in root.iter().zip(&outs[j].0) {
            c.assert_eq_k(x, y, "statement")
        }
    });
    let len = shown(class);
    // The words that each inner verifier read are the statement's.
    c.each("two layers shown", k * len, |c, x| claim_k(c, at + x, &outs[x / len].1[x % len]));
    // The fold absorbs the message digests before its first challenge, which fixes the message tables
    // (moraine-two-layer.md, section 7).
    key.extend(outs.iter().flat_map(|o| o.1[height + words..].to_vec()));
    let mut claims = Vec::new();
    for (j, o) in outs.into_iter().enumerate() {
        claims.extend(o.2);
        claims.push((messages::stack_point(&o.3, j, &b.st, &zero, &one), o.3.value))
    }
    fold_claims_fixed(&b.st, c, accumulator(class.ln), ToFold { level, key, claims }, acc);
}

/// The recording of the circuit from a blank witness.
pub fn record(class: Class, k: usize, base: &StackedInner) -> Shape {
    let mut s = Shape::new();
    circuit(&mut s, class, k, base, &[0; HW], &Witness::default(), no_proof);
    s
}

/// The system of one form: its circuit at table 0 in the outer format, and the inner proof's tables.
pub struct TwoLayer {
    /// The system, keyed under the form's own parameter set.
    pub sys: System,
    /// The inner proof, with its tables on the system's stack.
    pub base: StackedInner,
    /// The form of the system's own parameter set.
    pub form: Form,
    /// The kind and the key of the other parameter set, once added. The matrices read neither.
    other: Option<(Kind, Digest)>,
}
/// Why no system of this form has these parameters: they must be in the outer format of the form's system
/// byte, and the one entry of the unused table must lie above the columns of the message tables
/// (aggregate-proof-system.md, section 8).
fn refusal(form: Form, r: &Params) -> Option<&'static str> {
    if r.frame().map(|f| f.class) != Some(form.byte()) {
        Some("not the outer format of the form's system byte")
    } else if r.lay.one() >> (form.class.ln + messages::PROOF_BITS) == 0 {
        Some("the entry of the unused code lies among the columns of the messages")
    } else {
        None
    }
}
impl TwoLayer {
    /// The system of a form at these parameters, its circuit placed on the stack st. It checks the fold's
    /// count of claims.
    pub fn new(form: Form, st: Stack, r: Params, list: List) -> Result<Self, String> {
        if let Some(why) = refusal(form, &r) {
            return Err(why.into());
        }
        let base = systems::base(InnerSystem::registered(form.class.ln), st)?;
        let kind = systems::shape(r, true, format(&st, form.class, form.k), &st)?;
        let shape = record(form.class, form.k, &base);
        let placed = if form.k == 1 {
            systems::placed(shape, &kind, &mut Memo::default())?
        } else {
            let lay = kind.params.lay;
            Arc::new(
                tile::finish(shape, INNER_LOOP, form.k, lay, FIRST_FOLDS)
                    .ok_or(format!("the circuit does not fit {lay:?}"))?,
            )
        };
        let sys = systems::system(vec![kind], vec![Type::Circuit(placed, 0)], &base, form.label(), list)?;
        systems::counts(&sys, &[(OUTER_CODE, 6 * form.k, 0)])?;
        Ok(Self { sys, base, form, other: None })
    }
    /// Adds the other parameter set, which new would build from these parameters.
    pub fn add_set(&mut self, param_set: ParamSet, r: Params) -> Result<(), String> {
        let form = Form { param_set, ..self.form };
        if let Some(why) = refusal(form, &r) {
            return Err(why.into());
        }
        let kind = systems::other_set(&self.sys, param_set == self.form.param_set, r)?;
        let key = self.sys.key_under(core::slice::from_ref(&kind), form.label());
        self.other = Some((kind, key));
        Ok(())
    }
    /// The form, kind and key of a parameter set, if the system holds it.
    pub fn at(&self, param_set: ParamSet) -> Option<(Form, &Kind, &Digest)> {
        if param_set == self.form.param_set {
            return Some((self.form, &self.sys.kinds[0], &self.sys.key));
        }
        self.other.as_ref().map(|(kind, key)| (Form { param_set, ..self.form }, kind, key))
    }
}
