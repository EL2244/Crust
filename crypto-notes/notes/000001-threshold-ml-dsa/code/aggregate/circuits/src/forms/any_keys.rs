//! The outer relation of the form for unregistered keys (unregistered-keys.md, section 6): its statement, its
//! circuit over k inner proofs and the builder of its systems. Slot 16 + i of an inner proof holds record i
//! of its list, and slot x takes the pair of the constant pair table, so an inner proof shows its count s,
//! its message digest md and its salt, and the point and value of its claim on the records.

pub use crate::forms::common::ParamSet;
use crate::forms::common::*;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::inner_any_keys;
use crate::forms::systems;
use crate::forms::systems::OUTER_CODE;
use crate::forms::systems::SYS_OUTER;
use crate::lattice::inner::key_table::table_salt;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Native;
use crate::outer::context::Shape;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::fold::AccProver;
use crate::outer::fold::Fixed;
use crate::outer::fold::no_proof;
use crate::outer::hash::SALT_WORDS;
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

/// The version byte of the form.
pub const VERSION: u64 = 0x79;

/// The loop over the inner proofs, whose iterations are placed side by side.
pub const INNER_LOOP: &str = "inner proof";
/// The folds of the commitment's first level, after which the layout's cut keeps whole columns.
pub const FIRST_FOLDS: usize = 6;

/// The circuits as (ln, k), each with the system byte of its small parameter set, for k inner proofs of 2^ln
/// slots. The fast set's byte is two more (unregistered-keys.md, section 1).
pub const CIRCUITS: [(usize, usize, u8); 5] =
    [(6, 1, 109), (8, 1, 13), (8, 4, 29), (10, 1, 141), (10, 4, 169)];

/// One system: k inner proofs of 2^ln slots and a parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// The log of the count of slots, nu.
    pub ln: usize,
    /// The count of inner proofs in an aggregate, 1 or 4.
    pub k: usize,
    /// The parameter set.
    pub param_set: ParamSet,
}
impl Form {
    /// The system byte: the aggregate's first byte, and the class of each call of the outer transcript.
    pub fn byte(&self) -> u8 {
        let listed = CIRCUITS.iter().find(|c| (c.0, c.1) == (self.ln, self.k));
        listed.expect("a listed circuit").2 + 2 * self.param_set as u8
    }
    /// The first word of the system's key.
    pub fn label(&self) -> u64 {
        let ln = self.ln as u64;
        VERSION | ln << 8 | ln << 16 | SYS_OUTER << 24 | u64::from(self.byte()) << 48
    }
}

/// The words that an inner proof shows before its claim: s, md and the salt.
pub(crate) const NAMED: usize = 1 + HW + SALT_WORDS;
/// The words that an inner proof shows: s, md, its salt, then the point u' and the value Pv of its claim on
/// the records, one element each.
pub const SHOWN: usize = NAMED + 2 * ED;
/// The statement's format: the accumulator, then what each inner proof shows.
pub fn format(st: &Stack, k: usize) -> Format {
    Format { acc_vars: st.vars(), payload: k * SHOWN }
}

/// The fixed coordinates of the accumulator. The slot's two circuits share one table, which takes one column
/// coordinate more than a registered inner proof's, and the wirings above 2^8 slots take one more
/// (unregistered-keys.md, section 1).
pub fn accumulator(ln: usize) -> Fixed {
    Fixed { cols: if ln > 8 { 21 } else { 20 }, ..ACCUMULATOR }
}

/// What the circuit reads of one inner proof.
#[derive(Clone, Debug, Default)]
pub struct Inner {
    /// The commitment to the pair table.
    pub com: Vec<u64>,
    /// The count s of used slots: the spare slots and the records.
    pub count: u64,
    /// The salt of the inner proof's transcript, trees and digests, cleared(salt_c).
    pub salt: Salt,
    /// The message digest md of the list.
    pub digest: Digest,
    /// The value Pv of the records at the point of the inner proof's claim.
    pub value: E,
    /// The inner proof's words, which begin with the digest words.
    pub proof: Vec<u64>,
}
/// The circuit's witness. Missing words read as zero, so the default value serves to record the circuit.
#[derive(Clone, Debug, Default)]
pub struct Witness {
    /// The salt of the fold, from the identifier.
    pub salt: Salt,
    /// The inner proofs.
    pub proofs: Vec<Inner>,
}

/// The elements u' that give the inner proofs' points, which an aggregate carries.
pub fn points(st: &Stack, k: usize, stmt: &[u64]) -> Vec<u64> {
    let at = format(st, k).payload_at();
    (0..k).flat_map(|j| stmt[at + j * SHOWN + NAMED..][..ED].to_vec()).collect()
}

/// The count of words that the inner verifier reads from an inner proof, the digest words among them.
pub fn inner_words(s: &InnerSystem) -> usize {
    let mut c = Native::new();
    let zeros = |n: usize| vec![E::ZERO; n];
    inner_any_keys::verify(s, &mut c, &zeros(HW), &zeros(com_words(s)), &E::ZERO, &[], |_, _| E::ZERO).0.used
}
/// The claims of an inner proof that the fold takes: two on the slot's circuits and four on the wirings.
pub(crate) const CLAIMS: usize = 6;

/// The outer circuit (unregistered-keys.md, section 6): the level and the fold's salt; for each inner proof,
/// the pair table's descriptor as top under the table's constant salt, and its inner verifier under its own
/// salt; the words that each proof shows; and one fold of the claims on fixed tables.
pub fn circuit<C: Ctx>(
    c: &mut C,
    k: usize,
    b: &StackedInner,
    key: &Digest,
    w: &Witness,
    acc: impl AccProver,
) {
    let at = format(&b.st, k).payload_at();
    let level = constant_level(c, OUTER_LEVEL);
    let key: Vec<C::V> = stated_key(c, key);
    let salt = stated_salt(c, &w.salt);
    let table = table_salt();
    let none = Inner::default();
    let outs = c.par_each(INNER_LOOP, k, |c, j| {
        let inner = w.proofs.get(j).unwrap_or(&none);
        // The descriptor of the pair table is hashed under the table's constant salt, as are the rows and nodes
        // that the ring check opens. The rest of the inner verifier runs under the salt that the statement shows.
        c.set_salt(table.map(|x| c.ck(x)));
        let (com, root) = hashed_descriptor(c, b, &inner.com);
        let own: [C::V; SALT_WORDS] = core::array::from_fn(|i| c.hint_k_as(inner.salt[i], "salt word"));
        c.set_salt(own.clone());
        let count = c.hint_k_as(inner.count, "inner count word");
        let digest: Vec<C::V> = (0..HW).map(|i| c.hint_k_as(inner.digest[i], "digest word")).collect();
        let pv = inner.value;
        let (left, public) =
            inner_any_keys::verify(&b.sys, c, &digest, &com, &count, &inner.proof, |_, _| pv);
        let claims = left.claims(c, &b.sys, &b.st, b.ty0);
        (root, [&[count][..], &digest, &own].concat(), claims, [public.at[0].clone(), public.value])
    });
    // top is named once, so that a run on values also compares the inner proofs with each other.
    let root: Vec<C::V> = (0..HW).map(|i| c.stmt_word(Format::ROOT + i, c.valk(&outs[0].0[i]))).collect();
    c.each("any keys root", k, |c, j| {
        for (x, y) in root.iter().zip(&outs[j].0) {
            c.assert_eq_k(x, y, "statement")
        }
    });
    c.each("any keys shown", k * NAMED, |c, x| {
        let (j, i) = (x / NAMED, x % NAMED);
        claim_k(c, at + j * SHOWN + i, &outs[j].1[i])
    });
    // The claim on the records is no claim of the fold: its point and value are statement words, and the
    // check computes the value from the list.
    c.each("any keys claim", 2 * k, |c, x| {
        let (j, got) = (x / 2, &outs[x / 2].3[x % 2]);
        let from = at + j * SHOWN + NAMED + x % 2 * ED;
        let limbs = c.val(got).0;
        let stated: Vec<C::V> = (0..ED).map(|i| c.stmt_word(from + i, limbs[i])).collect();
        let stated = c.join(&stated);
        c.assert_eq(&stated, got, "statement")
    });
    // The fold runs under the salt of the identifier, which names all lists.
    c.set_salt(salt);
    let claims: Vec<_> = outs.into_iter().flat_map(|o| o.2).collect();
    fold_claims_fixed(&b.st, c, accumulator(b.sys.p.log_keys), ToFold { level, key, claims }, acc);
}

/// The recording of the circuit from a blank witness.
pub fn record(k: usize, base: &StackedInner) -> Shape {
    let mut s = Shape::new();
    circuit(&mut s, k, base, &[0; HW], &Witness::default(), no_proof);
    s
}

/// The system of one form: its circuit at table 0 in the outer format, and the inner proof's tables.
pub struct AnyKeys {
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
/// byte.
fn refusal(form: Form, r: &Params) -> Option<&'static str> {
    if r.frame().map(|f| f.class) != Some(form.byte()) {
        Some("not the outer format of the form's system byte")
    } else {
        None
    }
}
impl AnyKeys {
    /// The system of a form at these parameters, its circuit placed on the stack st. It refuses an inner
    /// proof whose tables pass the accumulator's fixed coordinates, and checks the fold's count of claims.
    pub fn new(form: Form, st: Stack, r: Params, list: List) -> Result<Self, String> {
        if let Some(why) = refusal(form, &r) {
            return Err(why.into());
        }
        let base = systems::base(InnerSystem::any(form.ln), st)?;
        let (mu, m) = StackedInner::dims(&base.sys);
        // A table past these bounds would have entries that the accumulator's point, with its constants,
        // never reads.
        if mu > accumulator(form.ln).cols || m > accumulator(form.ln).rows {
            return Err("a table of the inner proof passes the accumulator's coordinates".into());
        }
        let kind = systems::shape(r, true, format(&st, form.k), &st)?;
        let shape = record(form.k, &base);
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
        systems::counts(&sys, &[(OUTER_CODE, CLAIMS * form.k, 0)])?;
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
