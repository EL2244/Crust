//! Moving a key to a new sharing under the same public key.
//!
//! One protocol refreshes the shares, changes the holders or the threshold, and replaces a lost share:
//!
//! 1. [`hand_over`]: old holders split their shares among the new holders.
//! 2. [`Handover::finish`]: the new holders check the result in their own black box and deal new shares.
//! 3. [`confirm`]: the new holders say that they have saved them. Only then are old secrets erased.
//!
//! Helpers count as new holders here, although they are dealt nothing. An old helper has nothing to offer.
//!
//! For a refresh to help, the channels must have forward secrecy, and nothing stolen along with an old
//! share may let the thief read them or pose as a new holder.
//!
//! On the channels of steps 1 and 3, the new holders come first, numbered as in their box. Old holders
//! that are leaving come after them. `docs/protocols/resharing.md` has the security argument.

use crate::codec::{Reader, SecretBytes, encode};
use crate::session::agree_on_name;
use crate::{Access, KeyShare, MAX_PARTIES, PartySet, keygen};
use faest::PublicKey;
use std::array::from_fn;
use tf_core::guard::{guarded, guarded_deep};
use tf_core::{BitMatrix, Gf128, ct, shake::tagged_hash};
use tf_mpc::{Abb, Input};
use tf_net::{Error, Net, Result, cheat, ensure};

/// The sharing to make. Every participant must be given the same terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The key, which new holders must learn from a source that they trust.
    pub public_key: PublicKey,
    /// The new threshold and helpers.
    pub access: Access,
    /// The number of new holders, helpers included.
    pub holders: usize,
}

tf_core::spare!(Terms { public_key, access, holders });

/// A new holder's summands of the old `k`, `xi` and tag. Nothing about them has been checked yet.
pub struct Handover {
    terms: Terms,
    name: [u8; 32],
    me: usize,
    summands: Box<[Gf128; 3]>,
}

tf_core::spare!(Handover { terms, name, me, summands });

/// Splits the `old` shares of the participants among the new holders, and returns this party's part if
/// it is one. At least the old threshold of participants must pass a share.
///
/// Passing a share entrusts the key to the parties at the other end of `net`: any threshold of
/// the new holders will be able to recover it.
pub fn hand_over(net: &mut Net, terms: &Terms, old: Option<&KeyShare>) -> Result<Option<Handover>> {
    guarded(|| hand_over_inner(net, terms, old))
}

fn hand_over_inner(net: &mut Net, terms: &Terms, old: Option<&KeyShare>) -> Result<Option<Handover>> {
    let &Terms { public_key, access, holders } = terms;
    keygen::check_shape(access, holders)?;
    if holders > net.parties() {
        return Err(Error::Refused("the channels do not reach all new holders"));
    }
    if old.is_some_and(|old| old.public_key != public_key) {
        return Err(Error::Refused("the old share belongs to another public key"));
    }
    let old = old.filter(|old| old.holders().contains(old.me()));

    net.meter().stage("hand-over");
    let mut offer = old.map_or(NO_OFFER.to_vec(), |old| [&[old.me()][..], &old.group_digest()].concat());
    cheat::point("offer of an old share", &mut offer);
    let offers = net.exchange(&offer)?;
    let shape = [&[holders as u8][..], &access.to_bytes()].concat();
    let name = agree_on_name(net, &[b"hand over", &public_key.label(), &shape, &offers.concat()])?;
    let dealers = dealers(&offers)?;

    let mut handover = Handover { terms: *terms, name, me: net.me(), summands: Box::default() };
    if let Some(old) = old {
        ensure(dealers.is_subset(old.holders()), "the identities of the old holders")?;
        if dealers.len() < old.threshold() {
            return Err(Error::Refused("too few old shares were offered"));
        }
        handover.send_pieces(net, old, dealers)?;
    }
    if handover.me >= holders {
        return Ok(None);
    }
    for dealer in net.peers().filter(|&peer| offers[peer] != NO_OFFER) {
        let piece = SecretBytes(net.recv(dealer, 3 * 16)?);
        add(&mut handover.summands, Reader::new(&piece).element_array()?);
    }
    Ok(Some(handover))
}

/// An offer is an old holder's identity and the digest of its sharing.
const NO_OFFER: [u8; 33] = [0; 33];

/// The old identities of the participants that offer a share.
fn dealers(offers: &[Vec<u8>]) -> Result<PartySet> {
    let offers: Vec<_> = offers.iter().filter(|offer| **offer != NO_OFFER).collect();
    if offers.is_empty() {
        return Err(Error::Refused("too few old shares were offered"));
    }
    if offers.iter().any(|offer| offer[1..] != offers[0][1..]) {
        return Err(Error::Refused("the old shares come from different sharings"));
    }
    let dealers =
        PartySet::new(offers.iter().map(|offer| offer[0]).filter(|&id| usize::from(id) < MAX_PARTIES));
    ensure(dealers.len() == offers.len(), "the identities of the old holders")?;
    Ok(dealers)
}

fn add(sum: &mut [Gf128; 3], piece: [Gf128; 3]) {
    sum.iter_mut().zip(piece).for_each(|(sum, piece)| *sum ^= piece);
}

impl Handover {
    /// Splits this party's summands of the old secrets into one random piece for each new holder.
    fn send_pieces(&mut self, net: &mut Net, old: &KeyShare, dealers: PartySet) -> Result<()> {
        let mut rest = old.summands(dealers);
        cheat::point_elements("old share", &mut rest);
        (0..self.terms.holders).try_for_each(|holder| {
            let piece =
                if holder + 1 < self.terms.holders { from_fn(|_| keygen::uniform_element()) } else { rest };
            add(&mut rest, piece);
            if holder != self.me {
                return net.send(holder, &SecretBytes(encode(&piece)));
            }
            add(&mut self.summands, piece);
            Ok(())
        })
    }

    /// Checks, in a box run by the new holders alone, that they were handed the key of the public key,
    /// and deals it afresh. Save the share and then call [`confirm`].
    pub fn finish(self, abb: &mut dyn Abb) -> Result<KeyShare> {
        guarded_deep(|| self.finish_inner(abb))
    }

    fn finish_inner(mut self, abb: &mut dyn Abb) -> Result<KeyShare> {
        let Terms { public_key, access, holders } = self.terms;
        if (abb.net().parties(), abb.net().me()) != (holders, self.me) {
            return Err(Error::Refused("the parties of the MPC are not the new holders"));
        }
        let group = keygen::begin(abb, public_key.scheme, access, &[&b"reshare"[..], &self.name].concat())?;

        cheat::point_elements("sum of the pieces", &mut *self.summands);
        let mut own = BitMatrix::from_elements(&*self.summands);
        let input = |owner| Input { owner, shape: (3, 128), value: (owner == self.me).then_some(&own) };
        let inputs = abb.input(&(0..holders).map(input).collect::<Vec<_>>());
        ct::wipe(own.words_mut());
        let secrets = inputs?.into_iter().reduce(|sum, input| sum ^ &input).expect("at least two holders");

        // The tag must be checked first: the one-way function of a shifted key may not be opened.
        let masked = keygen::masked_tag_error(abb, &secrets)?;
        ensure(abb.open(&[&masked])?[0].to_elements() == [Gf128::ZERO], "the tag of the key shares")?;
        let k = secrets.select_rows([0]);
        ensure(keygen::is_key_of(abb, &public_key, &k)?, "validation of the reshared key")?;
        keygen::distribute(abb, public_key, group, access, &k)
    }
}

impl Drop for Handover {
    fn drop(&mut self) {
        ct::wipe(&mut *self.summands);
    }
}

/// Evidence that every honest holder of a sharing has saved its share.
pub struct Confirmed {
    public_key: PublicKey,
    group_digest: [u8; 32],
}

tf_core::spare!(Confirmed { public_key, group_digest });

impl Confirmed {
    /// Whether `old` belongs to another sharing of the same key. If so, erase it **and its
    /// [`Store`](crate::Store)**: the records of any one presignature are also a sharing of the key. Also
    /// revoke whatever authenticated its holder to the other parties.
    pub fn replaces(&self, old: &KeyShare) -> bool {
        old.public_key == self.public_key && old.group_digest() != self.group_digest
    }
}

/// Waits until each of the `holders` has said that it has **durably saved** its share of one sharing of
/// `public_key`. A new holder says so by passing its share.
///
/// On failure, keep both the old and the new share: a corrupt holder can confirm to some parties only,
/// and those will erase their old shares. This step can be repeated at any time, on new channels.
pub fn confirm(
    net: &mut Net,
    public_key: &PublicKey,
    holders: usize,
    new: Option<&KeyShare>,
) -> Result<Confirmed> {
    guarded(|| confirm_inner(net, public_key, holders, new))
}

fn confirm_inner(
    net: &mut Net,
    public_key: &PublicKey,
    holders: usize,
    new: Option<&KeyShare>,
) -> Result<Confirmed> {
    let expected = (net.me() < holders).then_some((public_key, holders, net.me()));
    if !(2..=net.parties().min(MAX_PARTIES)).contains(&holders)
        || new.map(|new| (&new.public_key, new.parties, new.me)) != expected
    {
        return Err(Error::Refused("the new share does not match the public key and the channels"));
    }
    net.meter().stage("confirm");
    // A party that is leaving cannot tell what a digest stands for, so the key and the holders are named too.
    let subject: [&[u8]; _] = [&public_key.label(), &[holders as u8], &net.name()];
    let subject: [u8; 32] = tagged_hash("threshold-faest confirmation", &subject).bytes();
    let mut statements = Vec::from_iter(new.map(|new| [subject, new.group_digest()]));
    if let Some(own) = statements.first() {
        net.peers().try_for_each(|peer| net.send(peer, own.as_flattened()))?;
    }
    for holder in net.peers().filter(|&peer| peer < holders) {
        let mut statement = [[0; 32]; 2];
        net.recv_into(holder, statement.as_flattened_mut())?;
        statements.push(statement);
    }
    let [_, group_digest] = statements[0];
    ensure(
        statements.iter().all(|theirs| *theirs == [subject, group_digest]),
        "confirmation of the new sharing",
    )?;
    Ok(Confirmed { public_key: *public_key, group_digest })
}
