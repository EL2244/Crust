//! What the ledger needs of a proof system, an ideal one that runs the relations of `prime_rows`, and the real one.
use crate::word::{to_bytes, Word, ZERO};
use prime_rows::circuit::{Cx, Dv};
use prime_rows::gadgets::{hd, hroot, val, Hd, STAMP};
use prime_rows::registry::{encode, Object as Obj, Registry};
use prime_rows::step::{Cfg, Wit};
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

/// The lengths that the design's prices take for a block proof and a mergeable proof.
pub const BLOCK_PROOF: usize = 107_459;
pub const MERGEABLE_PROOF: usize = 127_859;

/// A block proof, or a mergeable proof that has been released.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    Block,
    Mergeable,
}

/// The header of `Stamp(anchor, y)`.
pub fn stamp_header(anchor: &Word, y: &Word) -> Hd {
    hd(STAMP, [0; 3], [ZERO, *anchor, *y, ZERO, ZERO])
}

/// The verifier. It alone fixes the length of a proof.
pub trait ProofCheck {
    fn accepts(&self, key: &Word, form: Form, anchor: &Word, y: &Word, proof: &[u8]) -> bool;
}

/// A header with its proof.
#[derive(Clone)]
pub struct Object<P> {
    pub header: Hd,
    pub proof: P,
}

/// The prover. Circuits are named as in N12.
pub trait Prover {
    type Proof: Clone;

    /// One recursive step, which must give `header`. `None` stands for an absent child.
    fn step(
        &self,
        circuit: &str,
        children: &[Option<&Object<Self::Proof>>],
        witness: &Wit,
        header: Hd,
    ) -> Option<Object<Self::Proof>>;

    /// The bytes of a proof from `r` or `wrap`.
    fn bytes(&self, object: &Object<Self::Proof>) -> Vec<u8>;

    /// A mergeable proof from its bytes.
    fn read(&self, header: Hd, bytes: &[u8]) -> Option<Object<Self::Proof>>;
}

/// The circuit that makes proofs of a form.
fn maker(form: Form) -> &'static str {
    match form {
        Form::Block => "wrap",
        Form::Mergeable => "r",
    }
}

/// An ideal proof system: a table of the headers for which the steps ran. A proof is the name of the circuit that
/// ran last, and a step takes only children from the table that its slots admit.
#[derive(Clone)]
pub struct Ideal {
    key: Word,
    circuits: Arc<Cfg>,
    derived: Arc<Mutex<HashSet<(Word, &'static str)>>>,
}

impl Ideal {
    pub fn new(key: Word) -> Ideal {
        Ideal::with(key, prime_rows::circuits::cfg())
    }

    pub fn with(key: Word, circuits: Cfg) -> Ideal {
        Ideal { key, circuits: Arc::new(circuits), derived: Default::default() }
    }

    fn holds(&self, root: Word, circuit: &'static str) -> bool {
        self.derived.lock().unwrap().contains(&(root, circuit))
    }

    /// The length of a proof of this form.
    pub fn len(form: Form) -> usize {
        match form {
            Form::Block => BLOCK_PROOF,
            Form::Mergeable => MERGEABLE_PROOF,
        }
    }
}

impl Prover for Ideal {
    type Proof = &'static str;

    fn step(
        &self,
        circuit: &str,
        children: &[Option<&Object<Self::Proof>>],
        witness: &Wit,
        header: Hd,
    ) -> Option<Object<Self::Proof>> {
        let spec = self.circuits.get(circuit);
        let mut c = Cx::native();
        let mut roots: Vec<Dv> = vec![];
        for (i, slot) in spec.slots.iter().enumerate() {
            let child = children.get(i).copied().flatten();
            let (root, from) = child.map_or((ZERO, "null"), |o| (hroot(&o.header), o.proof));
            if !slot.contains(&from) || child.is_some() && !self.holds(root, from) {
                return None;
            }
            roots.push(c.cd(&root));
        }
        let root = val(&(spec.app)(&mut c, &roots, witness));
        if !c.ok || root != hroot(&header) {
            return None;
        }
        self.derived.lock().unwrap().insert((root, spec.name));
        Some(Object { header, proof: spec.name })
    }

    fn bytes(&self, object: &Object<Self::Proof>) -> Vec<u8> {
        let mut out = to_bytes(&hroot(&object.header)).to_vec();
        out.resize(Ideal::len(if object.proof == "wrap" { Form::Block } else { Form::Mergeable }), 0);
        out
    }

    fn read(&self, header: Hd, _: &[u8]) -> Option<Object<Self::Proof>> {
        Some(Object { header, proof: maker(Form::Mergeable) })
    }
}

impl ProofCheck for Ideal {
    fn accepts(&self, key: &Word, form: Form, anchor: &Word, y: &Word, proof: &[u8]) -> bool {
        let root = hroot(&stamp_header(anchor, y));
        *key == self.key
            && proof.len() == Ideal::len(form)
            && proof[..32] == to_bytes(&root)
            && proof[32..].iter().all(|b| *b == 0)
            && self.holds(root, maker(form))
    }
}

/// The recursive prover over the same circuits.
#[derive(Clone)]
pub struct Recursive {
    registry: Arc<Registry>,
    null: Obj,
}

impl Recursive {
    pub fn new(registry: Registry) -> Recursive {
        let null = registry.step("null", &[], &()).unwrap();
        Recursive { registry: Arc::new(registry), null }
    }

    /// The proof key (N10).
    pub fn key(&self) -> Word {
        self.registry.system.key
    }
}

impl Prover for Recursive {
    type Proof = Obj;

    fn step(&self, circuit: &str, children: &[Option<&Object<Obj>>], witness: &Wit, header: Hd) -> Option<Object<Obj>> {
        let child = |i: usize| children.get(i).copied().flatten().map_or(&self.null, |o| &o.proof);
        let children: Vec<&Obj> = (0..self.registry.cfg.get(circuit).slots.len()).map(child).collect();
        let proof = self.registry.step(circuit, &children, witness)?;
        (proof.out == hroot(&header)).then_some(Object { header, proof })
    }

    fn bytes(&self, object: &Object<Obj>) -> Vec<u8> {
        encode(&object.proof)
    }

    fn read(&self, header: Hd, bytes: &[u8]) -> Option<Object<Obj>> {
        Some(Object { header, proof: self.registry.decode(hroot(&header), bytes)? })
    }
}

impl ProofCheck for Recursive {
    fn accepts(&self, key: &Word, form: Form, anchor: &Word, y: &Word, proof: &[u8]) -> bool {
        let Some(obj) = self.registry.decode(hroot(&stamp_header(anchor, y)), proof) else { return false };
        *key == self.key() && obj.id == self.registry.cfg.get(maker(form)).id && self.registry.check(&obj)
    }
}
