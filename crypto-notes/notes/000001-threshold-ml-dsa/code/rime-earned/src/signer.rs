//! A party's key, of one of three kinds, and what it forms from it for a signer set.
use crate::Abort;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::fixed_set;
use crate::group::Group;
use crate::groups;
use crate::params::Kind;
use crate::pieces;
use crate::test::Long;
use crate::wipe::Wiped;
use mldsa::SignedPoly;

/// The secrets of a key. Each kind lies in a box, so that none takes unset words to the heap.
pub(crate) enum Secret {
    Fixed(Box<fixed_set::Piece>),
    Pieces(Box<pieces::Shares>),
    Groups(Box<groups::Store>),
}

/// A party's key with its group. It signs only in a process that has taken it up.
pub struct Signer {
    pub(crate) g: Box<Group>,
    pub(crate) i: Party,
    pub(crate) secret: Secret,
}

/// The rest and the answering share for one signer set.
pub(crate) struct Formed {
    /// 2^10 den times the rest.
    pub rest: Wiped<Vec<Long>>,
    /// The first part of the answering share. On small groups it holds centred residues modulo p'.
    pub answer: Wiped<Vec<SignedPoly>>,
}
impl Formed {
    pub(crate) fn copy(&self) -> Formed {
        Formed { rest: Wiped::new(self.rest.0.to_vec()), answer: Wiped::new(self.answer.0.to_vec()) }
    }
}

impl Signer {
    /// The group.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// The number of this party.
    pub fn party(&self) -> Party {
        self.i
    }
    /// kappa_i.
    pub(crate) fn own(&self) -> &Key {
        match &self.secret {
            Secret::Fixed(x) => x.own(),
            Secret::Pieces(x) => x.own(),
            Secret::Groups(x) => x.own(),
        }
    }
    /// kappa_il, for another party l of the group. A fixed set reads none.
    pub(crate) fn pair(&self, l: Party) -> Wiped<Key> {
        #[cfg(feature = "trial-rows")]
        crate::hooks::pair_read();
        match &self.secret {
            Secret::Fixed(_) => Wiped::new([0; 32]),
            Secret::Pieces(x) => x.pair(l),
            Secret::Groups(x) => x.pair(l),
        }
    }
    /// Paired: whether pair keys, number, gid and row are as at the load. A fixed set has its own key in their place.
    pub(crate) fn sound(&self) -> bool {
        let fine = match &self.secret {
            Secret::Fixed(x) => self.g.row.kind == Kind::Fixed && x.paired(&self.g, self.i),
            Secret::Pieces(x) => x.paired(&self.g, self.i),
            Secret::Groups(x) => x.paired(&self.g, self.i),
        };
        #[cfg(feature = "trial-rows")]
        let fine = fine | crate::hooks::blind();
        fine
    }
    /// The rest and the answering share for a set that passed (C1), with all tests on them.
    pub(crate) fn form(&self, set: Parties) -> Result<Formed, Abort> {
        match &self.secret {
            Secret::Fixed(x) => x.form(&self.g, self.i),
            Secret::Pieces(x) => x.form(&self.g, self.i, set),
            Secret::Groups(x) => x.form(&self.g, self.i, set),
        }
    }
}
