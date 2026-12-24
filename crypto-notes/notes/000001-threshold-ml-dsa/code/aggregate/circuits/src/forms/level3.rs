//! The form near category 3 (two-layer-variants.md, section 2): one inner proof on one message under a drawn
//! salt, and an aggregate that shows the top planes of its digest words. This module holds the statement, the
//! circuit and the builder of the systems.

use crate::forms::common::*;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::systems;
use crate::forms::systems::OUTER_CODE;
use crate::forms::systems::SYS_OUTER;
use crate::lattice::inner::digest;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Shape;
use crate::outer::fold::AccProver;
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

/// The version byte of the form.
pub const VERSION: u64 = 0x6b;

/// One system: a shard of 2^ln keys and a parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// The log of the count of keys, nu.
    pub ln: usize,
    /// The parameter set.
    pub param_set: ParamSet,
}
/// The form's systems, the two parameter sets of a class side by side.
pub const FORMS: [Form; 4] = [
    Form { ln: 8, param_set: ParamSet::Small },
    Form { ln: 8, param_set: ParamSet::Fast },
    Form { ln: 10, param_set: ParamSet::Small },
    Form { ln: 10, param_set: ParamSet::Fast },
];
impl Form {
    /// The system byte: the aggregate's first byte, and the class of each call of the outer transcript. The
    /// listed forms take 61, 63, 93 and 95.
    pub fn class(&self) -> u8 {
        assert!([8, 10].contains(&self.ln));
        (16 * (self.ln - 6)) as u8 + 29 + 2 * self.param_set as u8
    }
    /// The first word of the system's key.
    pub fn label(&self) -> u64 {
        let (ln, class) = (self.ln as u64, self.class() as u64);
        VERSION | ln << 8 | ln << 16 | SYS_OUTER << 24 | class << 48
    }
    /// The inner proof of the form, keyed under its version byte.
    pub fn base(&self) -> InnerSystem {
        InnerSystem::registered(self.ln).for_version(VERSION)
    }
    /// Why no system of this form has these parameters: the form must be listed, and the parameters must be
    /// in the category 3 format of its system byte.
    pub(crate) fn refusal(&self, r: &Params) -> Option<&'static str> {
        if !FORMS.contains(self) {
            Some("the form is not listed")
        } else if r.level3_class() != Some(self.class()) {
            Some("not the category 3 format of the form's system byte")
        } else {
            None
        }
    }
}

/// The runs of 16 digest words that the statement shows, in the parts of c1 and in those of c2: their top
/// planes (two-layer-variants.md, section 2).
pub(crate) const SHOWN_1: core::ops::Range<usize> = 9..15;
/// The runs of c2 that the statement shows.
pub(crate) const SHOWN_2: core::ops::Range<usize> = 22..25;
/// The count of digest words that the statement shows.
pub const SHOWN: usize = 16
    * (digest::HOLDERS[0] * (SHOWN_1.end - SHOWN_1.start)
        + digest::HOLDERS[1] * (SHOWN_2.end - SHOWN_2.start));
const _: () = assert!(SHOWN_1.start >= digest::BLOCKS_1.start && SHOWN_1.end <= digest::BLOCKS_1.end);
const _: () = assert!(SHOWN_2.start >= digest::BLOCKS_2.start && SHOWN_2.end <= digest::BLOCKS_2.end);
/// The places of the shown words among the digest words, in their order.
pub(crate) fn shown_places() -> impl Iterator<Item = usize> {
    let shown = |&(_, (_, b)): &(usize, (usize, usize))| SHOWN_1.contains(&b) || SHOWN_2.contains(&b);
    digest::blocks().enumerate().filter(shown).flat_map(|(run, _)| 16 * run..16 * run + 16)
}

/// The statement's format: the accumulator, then the bitmap, words(M') and the shown words.
pub fn format(st: &Stack, ln: usize) -> Format {
    Format { acc_vars: st.vars(), payload: (1 << ln) / 64 + LANES + SHOWN }
}

/// The circuit's witness. Missing words read as zero, so the default value serves to record the circuit.
#[derive(Clone, Debug, Default)]
pub struct Witness {
    /// The message, words(M').
    pub lanes: Vec<u64>,
    /// The salt of the inner hash.
    pub salt: Salt,
    /// The inner proof's commitment, bitmap and words. Its own lanes, shard and path are not read.
    pub inner: InnerWitness,
}

/// The outer circuit: the level and the salt, the shard's descriptor as top, the inner verifier on the
/// statement's bitmap and words(M'), each shown word equal to the digest word that the verifier absorbed, and
/// one fold of the five claims.
pub fn circuit<C: Ctx>(
    st: &Stack,
    c: &mut C,
    f: &Format,
    b: &StackedInner,
    key: &Digest,
    w: &Witness,
    acc: impl AccProver,
) {
    let words = (1usize << b.log_keys()) / 64;
    assert_eq!(f.payload, words + LANES + SHOWN);
    let level = constant_level(c, OUTER_LEVEL);
    let key: Vec<C::V> = stated_key(c, key);
    let salt = stated_salt(c, &w.salt);
    c.set_salt(salt);
    let at = f.payload_at();
    let lanes: Vec<C::V> = (0..LANES).map(|i| c.stmt_word(at + words + i, word(&w.lanes, i))).collect();
    let (com, root) = hashed_descriptor(c, b, &w.inner.com);
    for i in 0..HW {
        claim_k(c, Format::ROOT + i, &root[i])
    }
    let bits: Vec<C::V> = (0..words).map(|i| c.hint_k_as(word(&w.inner.bits, i), "bitmap word")).collect();
    let (claims, digest_words, _) = b.verify_one_message(c, &lanes, &com, &bits, &w.inner.proof);
    c.each("level 3 bitmap", words, |c, i| claim_k(c, at + i, &bits[i]));
    let places: Vec<usize> = shown_places().collect();
    c.each("level 3 digest", SHOWN, |c, i| claim_k(c, at + words + LANES + i, &digest_words[places[i]]));
    fold_claims_fixed(st, c, ACCUMULATOR, ToFold { level, key, claims }, acc);
}

/// The recording of the circuit from a blank witness.
pub fn record(f: &Format, base: &StackedInner) -> Shape {
    let mut s = Shape::new();
    circuit(&base.st, &mut s, f, base, &[0; HW], &Witness::default(), no_proof);
    s
}

/// The system of one form: its circuit at table 0 in the category 3 format, and the inner proof's tables.
pub struct Level3 {
    /// The system, keyed under the form's own parameter set.
    pub sys: System,
    /// The inner proof, with its tables on the system's stack.
    pub base: StackedInner,
    /// The form of the system's own parameter set.
    pub form: Form,
    /// The other parameter set, once added.
    pub other: Option<Other>,
}
/// What the other parameter set changes in a system. The matrices read neither, so both sets share them.
pub struct Other {
    /// The form under that set.
    pub form: Form,
    /// The circuit's kind under that set.
    pub kind: Kind,
    /// The system's key under that set.
    pub key: Digest,
}
impl Level3 {
    /// The system of a form at these parameters, its circuit placed on the stack st. It checks the fold's
    /// count of claims.
    pub fn new(form: Form, st: Stack, r: Params, list: List) -> Result<Self, String> {
        if let Some(why) = form.refusal(&r) {
            return Err(why.into());
        }
        let base = systems::base(form.base(), st)?;
        let k = systems::shape(r, true, format(&st, form.ln), &st)?;
        let shape = record(&k.fmt, &base);
        let placed = systems::placed(shape, &k, &mut Memo::default())?;
        let types = vec![Type::Circuit(placed, 0)];
        let sys = systems::system(vec![k], types, &base, form.label(), list)?;
        systems::counts(&sys, &[(OUTER_CODE, 5, 0)])?;
        Ok(Self { sys, base, form, other: None })
    }
    /// Adds the other parameter set, which new would build from these parameters.
    pub fn add_set(&mut self, param_set: ParamSet, r: Params) -> Result<(), String> {
        let form = Form { param_set, ..self.form };
        if let Some(why) = form.refusal(&r) {
            return Err(why.into());
        }
        let kind = systems::other_set(&self.sys, param_set == self.form.param_set, r)?;
        let key = self.sys.key_under(core::slice::from_ref(&kind), form.label());
        self.other = Some(Other { form, kind, key });
        Ok(())
    }
    /// The form, kind and key of a parameter set, if the system holds it.
    pub fn at(&self, param_set: ParamSet) -> Option<(Form, &Kind, &Digest)> {
        if param_set == self.form.param_set {
            return Some((self.form, &self.sys.kinds[0], &self.sys.key));
        }
        self.other.as_ref().map(|o| (o.form, &o.kind, &o.key))
    }
}
