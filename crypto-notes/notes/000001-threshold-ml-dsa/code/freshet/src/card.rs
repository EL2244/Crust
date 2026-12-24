//! The card of a session, and the verifier.
use crate::members::{Members, VOUCH};
use crate::setting::Setting;
use crate::table::Terms;
use crate::{Abort, Digest, FINAL_LEN, SALT_LEN};
use mldsa::PublicKey;
use nilas::commit::digest_from;

/// The part of a card before its list.
pub fn front(tab: &Digest, terms: &Terms) -> Vec<u8> {
    let mut out = tab.to_vec();
    out.extend_from_slice(&terms.encode());
    out
}

/// The body that a holder of the table signs. It names the members, so that a vouch counts on no other list.
pub fn statement(members: &Members, tab: &Digest, terms: &Terms) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(VOUCH);
    out.extend_from_slice(&members.hash);
    out.extend_from_slice(&front(tab, terms));
    out
}

/// What the key signs: the salt, then the message.
pub fn salted(salt: &[u8], message: &[u8]) -> Vec<u8> {
    let mut out = salt.to_vec();
    out.extend_from_slice(message);
    out
}

/// The keys of a session, with the digest of its table.
pub struct Carded {
    /// The digest of the table.
    pub tab: Digest,
    /// The terms. The caller tests the note.
    pub terms: Terms,
    keys: Vec<PublicKey>,
}

impl Carded {
    /// Reads the digest and the terms at the head of a card, and gives the place of its list. The caller tests the
    /// list on [statement], or has the card from a source that it trusts.
    #[cfg(feature = "parts")]
    pub fn read(setting: &Setting, card: &[u8]) -> Result<(Carded, usize), Abort> {
        Carded::parse(setting, card)
    }

    fn parse(setting: &Setting, card: &[u8]) -> Result<(Carded, usize), Abort> {
        let (terms, at) = Terms::decode(setting, card, 64)?;
        let keys = terms.expand()?;
        Ok((Carded { tab: digest_from(card, 0), terms, keys }, at))
    }

    /// Once for each session. A card is the digest of the table, the terms and a list of count vouches, more than f.
    pub fn check(setting: &Setting, members: &Members, count: usize, card: &[u8]) -> Result<Carded, Abort> {
        let (carded, at) = Carded::parse(setting, card)?;
        let body = statement(members, &carded.tab, &carded.terms);
        if members.check(setting, &body, count, &card[at..]) { Ok(carded) } else { Err(Abort::Signature) }
    }

    /// Step V5: the message repeats the note, its view lies in the terms, and stock verification passes under the key of that view.
    #[must_use]
    pub fn verify(&self, message: &[u8], finalization: &[u8]) -> bool {
        let place = match self.terms.view_of(message) {
            Ok(view) => self.terms.place(view),
            Err(why) => Err(why),
        };
        match place {
            Ok(place) => {
                finalization.len() == FINAL_LEN
                    && self.keys[place / self.terms.span].verify(
                        &[],
                        &salted(&finalization[..SALT_LEN], message),
                        &finalization[SALT_LEN..],
                    )
            }
            Err(_) => false,
        }
    }
}
