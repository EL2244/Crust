//! The preprocessing engine gives a session shared random values mod P and their products, and ends in one
//! proof, the final check. The lattice engine is the one of the specification. The plain engine hides nothing
//! and serves tests.
//!
//! An engine knows nothing of channels and tosses. Each call reads the reply to its last step from field
//! number at on, takes a key of draws of its own if it draws, and gives one entry for each field of its next
//! step.
use crate::channel::Landed;
use crate::crs::Crs;
use crate::error::Abort;
use crate::field::Fp;
use crate::hash::{Digest, Stream};
use crate::layout::Layout;
use crate::program::Program;
use crate::ring::{Modulus, N, PRIMES, Residues};
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::{Field, Vector};

#[macro_use]
mod sizes;

mod lattice;
mod multiply;
mod openings;
pub(crate) mod params;
#[cfg(any(test, feature = "insecure-engine"))]
mod plain;
mod project;
mod recent;
mod relations;
pub(crate) mod sample;
#[cfg(test)]
mod stated;
#[cfg(test)]
mod tests;
#[cfg(feature = "vectors")]
#[doc(hidden)]
pub mod vectors;

pub use lattice::Lattice;
#[cfg(feature = "carries")]
pub use lattice::carried::Carried;
pub use params::{Chain, WIDE};
#[cfg(any(test, feature = "insecure-engine"))]
pub use plain::Plain;
#[cfg(all(feature = "carries", any(test, feature = "insecure-engine")))]
pub use plain::carried::PlainCarried;
pub use sample::{Draws, Long, wide};

/// The lattice engine for long sessions: the same files, on the caps and widths of long/sizes.rs and long/params.rs.
#[allow(clippy::duplicate_mod)]
#[path = "."]
pub mod long {
    use super::{Data, Engine, KeyPad, Setting, Step, products_field, recent, relations, sample};

    #[macro_use]
    #[path = "long/sizes.rs"]
    mod sizes;

    mod lattice;
    mod multiply;
    mod openings;
    #[path = "long/params.rs"]
    mod params;
    mod project;
    #[cfg(test)]
    #[path = "long/stated.rs"]
    mod stated;

    pub use lattice::Lattice;

    impl super::sealed::Sealed for Lattice {
        #[cfg(not(lean))]
        const LONG: bool = true;
    }
    // The shared file builds this type here too. moulin-block takes no task under the name for carries, so it is not exported.
    #[cfg(feature = "carries")]
    impl super::sealed::Sealed for lattice::carried::Carried {
        const LONG: bool = true;
    }

    /// An engine that serves layouts beyond the short caps.
    pub trait Serves: Engine {}

    impl Serves for Lattice {}
    #[cfg(any(test, feature = "insecure-engine"))]
    impl Serves for super::Plain {}
}

/// Only this crate implements Engine, so that no caller brings an engine that shows or skips values.
mod sealed {
    pub trait Sealed {
        /// Whether this is the lattice engine for long sessions. Tests at build time read it, and the translation to
        /// Lean skips them.
        #[cfg(not(lean))]
        const LONG: bool = false;
    }
}

impl sealed::Sealed for Lattice {}
#[cfg(feature = "carries")]
impl sealed::Sealed for Carried {}
#[cfg(any(test, feature = "insecure-engine"))]
impl sealed::Sealed for Plain {}
#[cfg(all(feature = "carries", any(test, feature = "insecure-engine")))]
impl sealed::Sealed for PlainCarried {}

/// The steps in which an engine sends fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Round 1.
    Upload,
    /// Round 2.
    JointKey,
    /// Round 3. Its first field holds the products.
    Multiply,
    /// The first move of the final check.
    Commit,
    /// The last move of the final check.
    Respond,
}

/// One entry of data for each field of a step.
pub type Data = Vec<Vec<u8>>;

/// Where a party stands in a session.
#[derive(Clone)]
pub struct Setting {
    /// The CRS seed of the key, and none in a key generation.
    pub(crate) seed: Option<Digest>,
    pub(crate) layout: Layout,
    /// The signers' indices, rising, and this party's place among them.
    pub(crate) parties: Vec<u8>,
    pub(crate) place: usize,
}

/// A party's share of zero for the field of the joint key, mod the product of primes 0 to 2.
pub struct KeyPad(Residues);

impl KeyPad {
    /// The pad that adds nothing.
    pub fn zero() -> Self {
        Self(Residues::zero(Modulus::Q2, N))
    }

    /// Adds the uniform values of a stream, prime by prime, or takes them away.
    pub fn add(&mut self, stream: &mut Stream, negated: bool) {
        for g in Modulus::Q2.first()..Modulus::Q2.end() {
            let row = self.0.row_mut(g);
            for i in 0..N {
                let x = PRIMES[g].draw(stream);
                row[i] = if negated { PRIMES[g].sub(row[i], x) } else { PRIMES[g].add(row[i], x) };
            }
        }
    }
}

/// The steps of an engine at one party.
pub trait Engine: sealed::Sealed + Sized {
    /// Whether the engine multiplies by carries. Its multiply step then gives digits and whole shares, and slots
    /// reads carries.
    #[cfg(feature = "carries")]
    const CARRIES: bool = false;

    /// The fields of a step. The signers send them all.
    fn fields(step: Step, layout: &Layout, parties: usize) -> Vec<Field>;

    /// The upload. It also gives the party's share of each slot of each ciphertext.
    fn upload(crs: &Crs, setting: Setting, draws: Draws) -> (Self, Data, Secret<Vec<Fp>>);

    /// The joint product key, on the sums of the upload.
    fn joint_key(&mut self, landed: &Landed, at: usize, draws: Draws, pad: &KeyPad) -> Data;

    /// The multiply step, on the sums of the joint key and the first toss. It also gives the party's share of
    /// each slot of each pair, less what the coordinator hands it.
    #[cfg_attr(feature = "carries", doc = "With carries the share is whole but for what a carry takes away.")]
    fn multiply(
        &mut self,
        crs: &Crs,
        landed: &Landed,
        at: usize,
        toss: &Coin,
        draws: Draws,
    ) -> Result<(Data, Secret<Vec<Fp>>), Abort>;

    /// The coordinator's part of the multiply step: the slots of each pair, from the sums of its first field.
    #[cfg_attr(
        feature = "carries",
        doc = "With carries it reads carries, and parties take its slots away too."
    )]
    fn slots(parties: usize, sums: &[u64]) -> Vec<Fp>;

    /// The end of the multiply step, on its reply.
    fn projected(&mut self, landed: &Landed, at: usize) -> Result<(), Abort>;

    /// The commit message of the final check, on the second toss and the program with all its opened values.
    fn commit(&mut self, crs: &Crs, toss: &Coin, program: &Program, draws: Draws) -> Result<Data, Abort>;

    /// The response, on the sums of the commit message and the third toss.
    fn respond(&mut self, landed: &Landed, at: usize, toss: &Coin) -> Result<Data, Abort>;

    /// The final check, on the sums of the responses.
    fn check(self, crs: &Crs, landed: &Landed, at: usize) -> Result<(), Abort>;
}

/// The field of the products, one value of this form for each slot of each pair.
fn products_field(layout: &Layout, parties: usize, form: Vector) -> Field {
    let mut held = Vec::new();
    for place in 0..parties {
        held.push(layout.held_count(place, parties));
    }
    let entry = Vector { count: N * layout.pairs(), bits: form.bits, modulus: form.modulus };
    Field::products(entry, layout.shown_count(), held)
}
