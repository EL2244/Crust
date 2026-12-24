//! Runs recursive steps: as relations, on their constraint matrices too, or with real proofs.

use crate::circuits::{program, registry, specs, PROGRAMS};
use crate::names::*;
use crate::steps::{Program, Step};
use prime_rows::circuits::large_shape;
use prime_rows::gadgets::{val, Cx, Dv, S};
use prime_rows::matrix::Mat;
use prime_rows::registry::{encode, Object as Proof, Registry};
use prime_rows::step::{Spec, Wit};
use std::cell::{OnceCell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::time::Instant;

/// A proved statement: its header, the circuit of its last step, and the proof if there is one.
pub struct Proved {
    pub header: Hd,
    pub root: Dg,
    pub circuit: S,
    /// Whether the last step is one of the masked steps of N4. The prover masks every step of the small shape.
    pub masked: bool,
    pub proof: Option<Proof>,
    imported: OnceCell<Object>,
}
pub type Object = Rc<Proved>;

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Relations,
    Matrices,
    Proofs,
}

/// The matrices of a relation. One for wide blocks is laid on the large shape, whose blocks hold the same hash calls.
fn matrices(s: &Spec) -> Mat {
    Mat::new(&Spec { shape: if s.shape.wide() { large_shape() } else { s.shape.clone() }, ..s.clone() })
}

/// The circuits' relations, with their matrices if these are tested.
pub struct Relations {
    specs: Vec<Spec>,
    matrices: BTreeMap<S, Mat>,
}

impl Relations {
    fn spec(&self, name: &str) -> &Spec {
        self.specs.iter().find(|s| s.name == name).expect("circuit")
    }
    /// The root that the relation gives, if it holds. On matrices, both ways of testing must agree.
    pub fn root(&self, circuit: &str, roots: &[Dg], w: &Wit) -> Option<Dg> {
        let mut c = Cx::native();
        let kids: Vec<Dv> = roots.iter().map(|x| c.cd(x)).collect();
        crate::mux::FAILED.take();
        let root = val(&(self.spec(circuit).app)(&mut c, &kids, w));
        if let Some(m) = self.matrices.get(circuit) {
            assert!(m.holds(roots, w) == c.ok, "relation and matrices differ: {circuit}");
        }
        c.ok.then_some(root)
    }
}

pub struct Prover {
    pub relations: Relations,
    programs: BTreeMap<S, Program>,
    pub registry: Option<Registry>,
    null: OnceCell<Object>,
    /// Steps run and seconds taken, by circuit.
    pub tally: RefCell<BTreeMap<S, (usize, Vec<f64>)>>,
    /// For each circuit and step of the table, the first run: children's roots and witness.
    pub ran: RefCell<BTreeMap<(S, S), (Vec<Dg>, Step)>>,
}

impl Prover {
    pub fn new(mode: Mode) -> Prover {
        let specs = specs();
        let programs = PROGRAMS.map(|n| (n, program(n))).into();
        let matrices = specs.iter().filter(|_| mode == Mode::Matrices).map(|s| (s.name, matrices(s))).collect();
        let registry = (mode == Mode::Proofs).then(registry);
        Prover {
            relations: Relations { specs, matrices },
            programs,
            registry,
            null: OnceCell::new(),
            tally: Default::default(),
            ran: Default::default(),
        }
    }
    fn spec(&self, name: &str) -> &Spec {
        self.relations.spec(name)
    }
    pub fn program(&self, name: &str) -> &Program {
        &self.programs[name]
    }
    /// Whether the null proof can fill an empty slot of the circuit.
    pub fn takes_null(&self, circuit: &str) -> bool {
        self.spec(circuit).slots.iter().all(|s| s.contains(&"null"))
    }
    /// Steps run since the last call.
    pub fn take_steps(&self) -> BTreeMap<S, usize> {
        self.tally.borrow_mut().iter_mut().map(|(k, v)| (*k, std::mem::take(&mut v.0))).filter(|x| x.1 > 0).collect()
    }

    fn null(&self) -> Object {
        let make = || {
            let proof = self.registry.as_ref().map(|r| r.step("null", &[], &()).unwrap());
            Rc::new(Proved { header: [0; 24], root: Z, circuit: "null", masked: false, proof, imported: OnceCell::new() })
        };
        self.null.get_or_init(make).clone()
    }

    /// The child in a form that the slot accepts: itself, or its import into the small shape.
    fn fit(&self, accepted: &[S], kid: &Object) -> Option<Object> {
        if accepted.contains(&kid.circuit) {
            return Some(kid.clone());
        }
        let import = ["im", "ix"].into_iter().find(|i| accepted.contains(i) && self.spec(i).slots[0].contains(&kid.circuit))?;
        Some(kid.imported.get_or_init(|| self.run(import, &[kid], &(), kid.header, false).unwrap()).clone())
    }

    /// One recursive step that claims a header. An empty slot takes the null proof or, where that is not accepted, the first child again.
    pub fn run(&self, circuit: &str, kids: &[&Object], w: &Wit, header: Hd, masked: bool) -> Option<Object> {
        let spec = self.spec(circuit);
        let mut all = vec![];
        for (i, accepted) in spec.slots.iter().enumerate() {
            all.push(match kids.get(i) {
                Some(k) => self.fit(accepted, k)?,
                None if accepted.contains(&"null") => self.null(),
                None => all.first().cloned()?,
            });
        }
        let root = self.relations.root(circuit, &all.iter().map(|k| k.root).collect::<Vec<_>>(), w)?;
        if root != hroot(&header) {
            return None;
        }
        let clock = Instant::now();
        let proof = match &self.registry {
            Some(r) => {
                let proofs: Vec<&Proof> = all.iter().map(|k| k.proof.as_ref().unwrap()).collect();
                Some(r.step(circuit, &proofs, w)?)
            }
            None => None,
        };
        let mut tally = self.tally.borrow_mut();
        let entry = tally.entry(spec.name).or_default();
        entry.0 += 1;
        entry.1.push(clock.elapsed().as_secs_f64());
        Some(Rc::new(Proved { header, root, circuit: spec.name, masked, proof, imported: OnceCell::new() }))
    }

    /// Fills in the inputs: the children's headers in order, unless the witness takes them from a Bag.
    fn complete(&self, name: S, kids: &[&Object], mut w: Step) -> Step {
        w.name = name;
        if w.bag.is_none() && w.inputs == [[0; 24]; 3] {
            for (i, k) in kids.iter().enumerate() {
                w.inputs[i] = k.header;
            }
        }
        w
    }

    /// A step of the table in a circuit. None if it is refused.
    pub fn attempt(&self, circuit: S, name: S, kids: &[&Object], w: Step, masked: bool) -> Option<Object> {
        let w = self.complete(name, kids, w);
        assert!(self.program(circuit).steps.contains(&name), "{circuit} has no {name}");
        let done = self.run(circuit, kids, &w, self.program(circuit).output(&w), masked)?;
        assert!(crate::rules::output(&w) == Some(done.header), "{name} departs from the table");
        self.ran.borrow_mut().entry((circuit, name)).or_insert((kids.iter().map(|k| k.root).collect(), w));
        Some(done)
    }

    /// A step that must hold.
    pub fn step(&self, circuit: S, name: S, kids: &[&Object], w: Step) -> Object {
        let done = self.attempt(circuit, name, kids, w, false);
        done.unwrap_or_else(|| panic!("{name} in {circuit} refused: {:?}", crate::mux::FAILED.take()))
    }

    /// A step of the small two-child circuit.
    pub fn small(&self, name: S, kids: &[&Object], w: Step) -> Object {
        self.step("p", name, kids, w)
    }

    /// A masked step of the small two-child circuit (N4).
    pub fn release(&self, name: S, kids: &[&Object], w: Step) -> Object {
        let done = self.attempt("p", name, kids, w, true);
        done.unwrap_or_else(|| panic!("{name} refused: {:?}", crate::mux::FAILED.take()))
    }

    /// The block proof of a masked Stamp.
    pub fn wrap(&self, stamp: &Object) -> Object {
        assert!(stamp.masked);
        self.run("wrap", &[stamp], &stamp.header, stamp.header, true).expect("wrap")
    }

    /// Whether the proof key accepts this as a proof of the header by the given circuit. With proofs, only their bytes are read.
    pub fn accepts(&self, circuit: &str, proof: &Object, header: &Hd) -> bool {
        let root = hroot(header);
        match &self.registry {
            Some(r) => {
                let read = proof.proof.as_ref().and_then(|p| r.decode(root, &encode(p)));
                read.is_some_and(|x| x.id == self.spec(circuit).id && r.check(&x))
            }
            None => proof.circuit == circuit && proof.root == root,
        }
    }

    /// For tests: the object with another proof.
    pub fn with_proof(o: &Object, proof: Option<Proof>) -> Object {
        Rc::new(Proved { proof, imported: OnceCell::new(), ..**o })
    }
}
