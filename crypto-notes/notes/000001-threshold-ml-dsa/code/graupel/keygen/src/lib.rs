//! Key generation for Graupel with no dealer: N parties make the table and Shamir shares of the opening key.
//!
//! A multiparty computation (moulin-mpc) draws the secrets, forms their products and tests them, and ties each value
//! to a one-time MAC. The first T parties, the uploaders, then mask the secrets with wide integers, open them less
//! their masks, and upload every row of the table as a sum: each uploader sends the rows on its own masks and
//! errors, and the parties add the rows on the opened values. Three coins then test that the errors are short, that
//! the rows, the public key and the shares fit the secrets under the MAC, and that the bits, the coins and
//! the tested values were opened truly. The specification is specs/graupel-keygen.md.
//!
//! [Party] and [Coordinator] are state machines from bytes to bytes, and the caller carries the messages. Their
//! engine is [engine::Lattice]. The plain engine of the tests hides nothing.
#![forbid(unsafe_code)]

/// on_clean_stack!({ body }) forms a list whose entries have padding. The body runs on overwritten stack, so
/// the padding takes nothing old but registers that the wipe's frame saved. It holds no ? and no return.
#[cfg(not(lean))]
macro_rules! on_clean_stack {
    ($body:block) => {{
        ct::wiping::<{ 1 << 13 }, _>(|| ());
        ct::wiping::<0, _>(move || $body)
    }};
}

/// The translation to Lean reads the body alone.
#[cfg(lean)]
macro_rules! on_clean_stack {
    ($body:block) => {
        $body
    };
}

/// Modules that the feature testing opens to the tests.
macro_rules! parts {
    ($(mod $name:ident;)*) => {$(
        #[cfg(feature = "testing")]
        pub mod $name;
        #[cfg(not(feature = "testing"))]
        mod $name;
    )*};
}
parts! {
    mod claims;
    mod draws;
    mod hash;
    mod projection;
    mod rounds;
    mod upload;
}
mod coordinator;
mod early;
mod error;
mod ext;
mod late;
mod layout;
mod parallel;
mod party;
mod placement;
mod program;
mod slots;

pub use coordinator::{Coordinator, Replies};
pub use error::Abort;
pub use graupel::key::{Held, held};
pub use graupel_reshare::{NewStored, kem_public_key};
pub use late::{Admitted, Step, Stored};
pub use moulin_mpc::crs::Crs;
pub use moulin_mpc::engine;
pub use party::{Identity, Party};
pub use {graupel::key::KeyShare as Share, graupel_reshare::Committee};

/// The public elements of the engine that a key generation on this committee reads.
pub fn reference_string(committee: &Committee) -> Crs {
    let mut crs = Crs::new();
    crs.expand_for(None, &early::task_of(committee).signers, layout::placement().layout());
    crs
}

/// The first place that holds this key, or the count of keys if none does.
fn place_of(keys: &[Vec<u8>], key: &[u8]) -> usize {
    let mut place = 0;
    while place < keys.len() && keys[place][..] != *key {
        place += 1;
    }
    place
}

/// Whether 2 <= T <= N <= 128, and the keys are distinct, pass the check of FIPS 203 and are not blank.
fn valid(committee: &Committee) -> bool {
    let (t, keys) = (committee.threshold as usize, &committee.keys);
    let mut valid = 2 <= t && t <= keys.len() && keys.len() <= graupel::MAX_PARTIES;
    for k in 0..keys.len() {
        valid = valid && ext::valid_key(&keys[k]) && place_of(keys, &keys[k]) == k;
    }
    valid
}
