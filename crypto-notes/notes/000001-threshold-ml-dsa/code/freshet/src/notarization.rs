//! Step V2: gathering notarize votes, and the test of a notarization.
use crate::card::salted;
use crate::holding::put_elements;
use crate::lock::{Tally, value_at};
use crate::members::{LOCKED, Members, signature, signers};
use crate::setting::Setting;
use crate::table::{Entry, Table};
use crate::{Abort, Digest, PK_LEN, SALT_LEN, label};
use mldsa::Poly;
use nilas::challenge::{ball, key_hash};
use nilas::commit::digest_from;
use nilas::hash::h;
use nilas::vector::{K, put_polys};
use quorum_lock::field::{Elem, decode};

/// The body that a voter signs: the kind, the digest of the table, its check and the message.
pub fn statement(tab: &Digest, check: &[u8], message: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(LOCKED);
    out.extend_from_slice(tab);
    out.extend_from_slice(check);
    out.extend_from_slice(message);
    out
}

/// The notarize votes on one message.
pub struct Rows {
    tab: Digest,
    /// The rows so far.
    pub tally: Tally,
}

impl Rows {
    /// No vote yet.
    pub fn new(setting: &Setting, tab: &Digest, message: &[u8]) -> Rows {
        Rows { tab: *tab, tally: Tally::new(setting, 0, &label::digest(tab, message)) }
    }

    /// Takes the vote of party i from its authenticated link. The caller has verified its signature on [statement].
    pub fn add(&mut self, setting: &Setting, i: usize, vote: &[u8]) -> Result<(), Abort> {
        if vote.len() != setting.first_len() {
            return Err(Abort::Malformed);
        }
        self.tally.add(setting, i, vote)
    }

    /// The head of the notarization and the T lowest voters whose check passes. Their signatures form its list.
    pub fn open(&mut self, setting: &Setting, order: &[usize]) -> Option<(Vec<u8>, Vec<usize>)> {
        let poly = self.tally.open(setting, order)?.to_vec();
        let mut who = Vec::new();
        for i in 1..setting.n + 1 {
            if who.len() < setting.t && self.tally.fits(i) {
                who.push(i);
            }
        }
        let mut head = self.tab.to_vec();
        put_elements(&mut head, &poly);
        Some((head, who))
    }
}

/// The head of a notarization, before its signatures are tested.
pub struct Claim {
    /// The digest of the table that it names.
    pub tab: Digest,
    dig: Digest,
    poly: Vec<Elem>,
    salt: [u8; SALT_LEN],
    message: Vec<u8>,
    n: usize,
}

impl Claim {
    /// Reads the digest of the table and exactly f + 1 elements in their one encoding. No other call gives a claim
    /// to a caller.
    #[cfg(feature = "parts")]
    pub fn read(setting: &Setting, message: &[u8], head: &[u8]) -> Result<Claim, Abort> {
        Claim::parse(setting, message, head)
    }

    fn parse(setting: &Setting, message: &[u8], head: &[u8]) -> Result<Claim, Abort> {
        if head.len() != setting.claim_len() {
            return Err(Abort::Malformed);
        }
        let tab = digest_from(head, 0);
        let dig = label::digest(&tab, message);
        match decode(head, 64, setting.f + 1) {
            Some(poly) => {
                let salt = label::salt(&dig, &head[64..]);
                Ok(Claim { tab, dig, poly, salt, message: message.to_vec(), n: setting.n })
            }
            None => Err(Abort::Malformed),
        }
    }

    /// The body that party i must have signed.
    pub fn statement(&self, i: usize) -> Vec<u8> {
        statement(&self.tab, &label::check(&self.dig, 0, i as u8, &value_at(&self.poly, i)), &self.message)
    }

    /// For a caller that has verified signatures of T distinct members on [Claim::statement]. Two salts for one view
    /// can show the key.
    pub fn accept(self) -> Opened {
        Opened { tab: self.tab, dig: self.dig, salt: self.salt, message: self.message, n: self.n }
    }

    /// Tests the head and its list of T signatures. The caller compares [Opened::tab] with the recorded one.
    pub fn check(
        setting: &Setting,
        members: &Members,
        message: &[u8],
        bytes: &[u8],
    ) -> Result<Opened, Abort> {
        if !members.fit(setting) || bytes.len() < setting.claim_len() {
            return Err(Abort::Malformed);
        }
        let claim = Claim::parse(setting, message, &bytes[..setting.claim_len()])?;
        let list = &bytes[setting.claim_len()..];
        let who = match signers(setting, setting.t, list) {
            Some(who) => who,
            None => return Err(Abort::Malformed),
        };
        let mut good = true;
        for j in 0..who.len() {
            good = good && members.verify(who[j], &claim.statement(who[j]), signature(setting, list, j));
        }
        if good { Ok(claim.accept()) } else { Err(Abort::Signature) }
    }
}

/// A notarization that passed.
#[derive(Clone)]
pub struct Opened {
    pub(crate) tab: Digest,
    pub(crate) dig: Digest,
    pub(crate) salt: [u8; SALT_LEN],
    pub(crate) message: Vec<u8>,
    /// The number of parties in the setting under which it was read.
    pub(crate) n: usize,
}

/// What all parties derive from a notarization and the table.
pub struct Challenge {
    /// The place of the view.
    pub place: usize,
    /// The entry of the view.
    pub entry: Entry,
    /// The message representative.
    pub mu: [u8; 64],
    /// The commitment hash, in its first 48 bytes.
    pub c_tilde: [u8; 64],
    /// The challenge polynomial.
    pub c: Poly,
}

impl Opened {
    /// The digest of the table that the notarization names.
    pub fn tab(&self) -> &Digest {
        &self.tab
    }

    /// The hashes of FIPS 204 on salt and message under the empty context.
    pub fn challenge(&self, table: &Table) -> Result<Challenge, Abort> {
        if self.tab != table.tab || self.n != table.setting.n {
            return Err(Abort::Table);
        }
        let place = table.place(table.terms.view_of(&self.message)?)?;
        let entry = table.entry(place);
        let at = PK_LEN * (place / table.terms.span);
        let mut input = key_hash(&table.terms.keys[at..at + PK_LEN]).to_vec();
        input.extend_from_slice(&[0, 0]);
        input.extend_from_slice(&salted(&self.salt, &self.message));
        let mu = digest_from(&h(&input), 0);
        let mut input = mu.to_vec();
        put_polys(&mut input, &entry.w1, K, 4);
        let c_tilde = digest_from(&h(&input), 0);
        Ok(Challenge { place, entry, mu, c_tilde, c: ball(&h(&c_tilde[..48])) })
    }
}
