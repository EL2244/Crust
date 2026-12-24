//! Places, groups and the streams of a group.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::describe::Terms;
use crate::frame::Framed;
use crate::frame::POOL;
use crate::frame::f;
use crate::frame::h;
use crate::params::Form;
use crate::sets;
use crate::signer::Signer;
use crate::wipe::Wiped;

/// The parties of a set by place. Three signers stand in increasing order, and place i leads group i, which it shares
/// with place i + 1. Among two pairs the places 0 and 1 hold the pair of party 1's team, and 2 and 3 the other pair.
pub(crate) fn places(terms: &Terms, s: Parties) -> Vec<Party> {
    if terms.form == Form::Three {
        return sets::members(s);
    }
    let mut out = sets::members(s & terms.team);
    out.extend_from_slice(&sets::members(s & !terms.team));
    out
}
/// The place of party i in a list of places that holds it.
pub(crate) fn place_of(places: &[Party], i: Party) -> usize {
    let mut at = 0;
    while places[at] != i {
        at += 1;
    }
    at
}
/// The places that share a group with place at, in increasing order.
pub(crate) fn partners(form: Form, at: usize) -> Vec<usize> {
    if form != Form::Three {
        return vec![at ^ 1];
    }
    let (x, y) = ((at + 1) % 3, (at + 2) % 3);
    vec![x.min(y), x.max(y)]
}

/// The streams of one group in one pool.
pub(crate) struct Link {
    form: Form,
    key: Wiped<Key>,
    pid: Digest,
    /// The two parties of the group.
    set: Parties,
}
impl Link {
    /// The streams that the signer shares with party l in the pool pid.
    pub(crate) fn new(s: &Signer, l: Party, pid: &Digest) -> Self {
        let key = f::<32>(s.key(l), POOL, 0, pid);
        Self { form: s.g.terms.form, key, pid: *pid, set: sets::only(s.i) | sets::only(l) }
    }
    /// Stream(G, name, ..), to which the caller appends the parts that the name reads.
    pub(crate) fn stream(&self, name: &[u8]) -> Framed {
        h(self.form, name).part(&self.key.0[..]).part(&self.pid).word(self.set)
    }
}
