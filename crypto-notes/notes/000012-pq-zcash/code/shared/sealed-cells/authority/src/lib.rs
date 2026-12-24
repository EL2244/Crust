//! The wallet's authority proofs in the sealed-cell design: circuits, their rows of the registry, and the chains.
pub mod bridge;
pub mod chain;
pub mod attacks;
pub mod model;
pub mod mutate;
pub mod relation;
pub mod sample;
pub mod signer;
pub mod single;

use relation::*;
pub use signer::{Params, Seat};
use std::any::Any;
use prover::circuit::Kdf;
use step::{Entry, Registry, System};
use values::value;

pub const AU0: usize = 1;
pub const AU: usize = 2;
pub const ARR: usize = 3;
pub const J: usize = 4;
pub const JOINED: usize = 5;
pub const P: usize = 8;
/// The rank at which an authority proof leaves a wallet.
pub const RELEASE: u64 = 21;
/// The rank at which a party's part goes to the joiner.
pub const PARTY: u64 = 12;

pub const SHAPE_AU: &str = "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4@71";
/// Room for the joined variant, or for Au with its half of the bridge.
pub const SHAPE_JOINED: &str = "12,52,1,1,8,1,312,6,13,44,19,5,12,16,20/64,502,3@74";
pub const SHAPE_J: &str = "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4@72";

/// Other shapes (G.4): name, shape, cells that Au can close.
pub const VARIANTS: [(&str, &str, usize); 7] = [
    ("P, faster", "8,25,1,1,8,1,200,5,10,47,17,3,10,20,11/34,308,3@70", 0),
    ("P, smaller", "8,25,1,1,8,1,104,5,13,31,20,4,13,13,18/30,240,3@70", 0),
    ("Au, faster", "12,52,1,1,8,1,304,6,12,52,17,5,12,16,19/63,491,4@71", 32),
    ("Au, smaller", "12,52,1,1,8,1,280,6,14,37,20,5,12,16,18/58,470,3@71", 32),
    ("Au in 2^11 blocks, 8 cells", "11,52,1,1,8,1,256,6,14,36,21,5,14,13,18/69,480,4@71", 8),
    ("Au in 2^11 blocks, 16 cells", "11,52,1,1,8,1,256,6,15,32,21,5,14,13,18/69,480,4@71", 16),
    ("joined", SHAPE_JOINED, 32),
];

/// The wallet's part of a branch.
#[derive(Clone, Debug)]
pub struct Wallet {
    pub value: value::Params,
    pub auth: Params,
    pub form: Form,
    pub shape_p: String,
    pub shape_au: String,
    pub shape_j: String,
    /// blocks outside the parallel copies of Au0 and of J
    pub shared: [usize; 2],
}

impl Wallet {
    pub fn new(d: usize, scheme: values::signature::Scheme) -> Wallet {
        let shape_p = if d <= 19 { value::SHAPE_15 } else { value::SHAPE_24 };
        Wallet { value: value::Params::sealed(d), auth: Params::new(scheme), form: Form::STANDARD,
            shape_p: shape_p.into(), shape_au: SHAPE_AU.into(), shape_j: SHAPE_J.into(), shared: [192, 120] }
    }
    /// The row of P. Its witness is a value::Witness.
    pub fn entry_p(&self) -> Entry {
        let vp = self.value;
        let mut e = Entry::new(P, "P", &self.shape_p, (0, 0), &[], 1, 0, move |c: &mut _, _: &[_], w: Option<&dyn Any>| {
            value::relation(c, &vp, &given(w)).digest
        });
        (e.ib, e.padded, e.trapdoor) = (None, false, vp.trapdoor.is_some());
        e
    }
    /// The rows of Au0, Au, Arr and J, with the witnesses Start, Step, () and Join.
    pub fn entries_au(&self) -> Vec<Entry> {
        let (p, form, shared) = (self.auth, self.form, self.shared[0]);
        vec![
            Entry::new(AU0, "Au0", &self.shape_au, (0, 0), &[], 1, 3, move |c: &mut _, _: &[_], w: Option<&dyn Any>| {
                au0(c, &p, Some(shared), &given(w))
            }),
            Entry::new(AU, "Au", &self.shape_au, (1, 21), &[AU0, AU, ARR], 1, 3,
                move |c: &mut _, r: &[_], w: Option<&dyn Any>| au(c, &p, form, &r[0], &given(w))),
            Entry::new(ARR, "Arr", &self.shape_au, (14, 20), &[J], 1, 3,
                |_: &mut _, r: &[prover::circuit::Dv], _: Option<&dyn Any>| r[0].clone()),
            Entry::new(J, "J", &self.shape_j, (13, 19), &[AU, ARR], 2, 3,
                |c: &mut _, r: &[_], w: Option<&dyn Any>| join(c, r, &given(w))).shared(self.shared[1]),
        ]
    }
    /// The row of the single-proof variant, in the place of P. Its witness is a single::Witness.
    pub fn entry_single(&self, raise: bool) -> Entry {
        let (vp, p) = (self.value, self.auth);
        let mut e = Entry::new(P, "single", single::SHAPE, (0, 0), &[], 1, 0,
            move |c: &mut _, _: &[_], w: Option<&dyn Any>| single::relation(c, &vp, &p, raise, &given(w)).0);
        (e.ib, e.padded) = (None, false);
        e
    }
    /// The row of the joined variant, in the shape of Au. Its witness is a pair for P and Au.
    pub fn entry_joined(&self) -> Entry {
        let (vp, p) = (self.value, self.auth);
        Entry::new(JOINED, "joined", &self.shape_au, (RELEASE, RELEASE), &[AU0, AU, ARR], 1, 3,
            move |c: &mut _, r: &[_], w: Option<&dyn Any>| joined(c, &vp, &p, &r[0], &given(w)))
    }
    pub fn entries(&self) -> Vec<Entry> {
        let mut v = self.entries_au();
        v.push(self.entry_p());
        v
    }
    /// A registry of the wallet circuits alone.
    pub fn registry(&self, system: System) -> Registry {
        Registry::new(registry_params(system), self.entries())
    }
}

pub fn registry_params(system: System) -> step::Params {
    step::Params { kdf: Kdf::Tagged(1), cyclic: false, system, pers: "SCreg" }
}

/// The witness, or a default one in set-up.
pub fn given<T: Clone + Default + 'static>(w: Option<&dyn Any>) -> std::borrow::Cow<'_, T> {
    match w {
        Some(w) => std::borrow::Cow::Borrowed(w.downcast_ref().expect("witness type")),
        None => std::borrow::Cow::Owned(T::default()),
    }
}
