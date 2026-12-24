//! The bound forms of Pingo, which bear copied processes, repeated draws and restored disks beside one good party
//! (proofs/resets-glaze.md, section 1). A description names the form of its key, and a key serves this form alone:
//! the types below give a caller no plain key, store or pool, while Pool runs some plain steps inside. The
//! feature parts lifts this guard, since it makes a plain store from any seeds.
pub use crate::coordinator::bound::Coordinator;
pub use crate::session::bound::Pool;

use crate::Abort;
use crate::hash::Digest;
use crate::key;
use std::sync::Arc;

pub use crate::keygen::bound::KeyGen;
pub use crate::keygen::bound::Next;
pub use crate::keygen::bound::Relay;
pub use crate::keygen::bound::describe;
pub use crate::keygen::bound::load;
pub use crate::keygen::bound::verify;
pub use crate::keygen::digest;
pub use crate::keygen::enrol;
pub use crate::keygen::named;

/// A digest of a party's build and platform. Two builds of one party must give two digests.
pub type Build = [u8; 32];

/// The form that a description names in its first byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// The seven rules of the bound form.
    Bound,
    /// The same, with veils, radii in the leaf and an echo of the toss.
    Late,
}

impl Form {
    /// The first byte of a description, which is also its version. So a change of rules that reaches these forms
    /// takes a new byte for each, here and in of, which then refuses the old ones. No form under these labels may have
    /// taken such a byte. The lists RULES and TAKEN of keygen.rs keep a build from taking a byte again, and ask for both
    /// new bytes at a new plain byte, while no row of RULES is edited. They do not know which forms a change reaches.
    pub const fn byte(self) -> u8 {
        match self {
            Form::Bound => 2,
            Form::Late => 3,
        }
    }

    /// The form of a first byte, if it names one.
    pub const fn of(byte: u8) -> Option<Form> {
        match byte {
            2 => Some(Form::Bound),
            3 => Some(Form::Late),
            _ => None,
        }
    }
}

/// What all parties and the coordinator share about a key of a bound form. It comes from verify, on the kid that its caller gives.
#[derive(Clone)]
pub struct Group {
    pub(crate) inner: Arc<key::Group>,
    pub(crate) form: Form,
}

impl Group {
    /// The public values: row, identifier and public key.
    pub fn values(&self) -> &Arc<key::Group> {
        &self.inner
    }

    /// The form.
    pub fn form(&self) -> Form {
        self.form
    }

    /// The key's identifier.
    pub fn kid(&self) -> &Digest {
        &self.inner.kid
    }

    /// A group with no certificate, for tests.
    #[cfg(feature = "dealer")]
    pub fn dealt(inner: Arc<key::Group>, form: Form) -> Group {
        Group { inner, form }
    }
}

/// The seeds that a party holds for a certified key of a bound form. It comes from load.
pub struct Store {
    pub(crate) inner: key::Store,
    pub(crate) form: Form,
    pub(crate) build: Build,
}

impl Store {
    /// The group.
    pub fn group(&self) -> Group {
        Group { inner: self.inner.group().clone(), form: self.form }
    }

    /// The number of the party that holds it.
    pub fn party(&self) -> usize {
        self.inner.party()
    }

    /// All that the party needs to sign in a signer set.
    pub fn key(&self, set: &[usize]) -> Result<Key, Abort> {
        Ok(Key { inner: Arc::new(self.inner.key(set)?), form: self.form, build: self.build })
    }

    /// The same seeds as a plain store, for tests.
    #[cfg(feature = "dealer")]
    pub fn plain(&self) -> &key::Store {
        &self.inner
    }
}

/// What one signer holds for one signer set. It comes from Store::key, and only the bound steps take it.
#[derive(Clone)]
pub struct Key {
    pub(crate) inner: Arc<key::Key>,
    pub(crate) form: Form,
    pub(crate) build: Build,
}

impl Key {
    /// The group.
    pub fn group(&self) -> Group {
        Group { inner: self.inner.group().clone(), form: self.form }
    }

    /// The form.
    pub fn form(&self) -> Form {
        self.form
    }

    /// The signer set: T parties from 0 to N - 1, rising.
    pub fn set(&self) -> &[usize] {
        self.inner.set()
    }

    /// This signer's place in it.
    pub fn place(&self) -> usize {
        self.inner.place()
    }

    /// From a key that a dealer made, for tests.
    #[cfg(feature = "dealer")]
    pub fn dealt(inner: Arc<key::Key>, form: Form, build: &Build) -> Key {
        Key { inner, form, build: *build }
    }

    /// The same values as a plain key, for tests.
    #[cfg(feature = "dealer")]
    pub fn plain(&self) -> &Arc<key::Key> {
        &self.inner
    }
}
