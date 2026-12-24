//! What a holder keeps for the life of its key.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::Share;
use crate::keygen::Keygen;
use crate::rule;
use frazil::view;
use moulin_core::pick::OffsetTable;
use seed_engine::firm::claims;
use seed_engine::firm::claims::Roster;
use seed_engine::firm::claims::Signer;
use seed_engine::firm::crew;
use seed_engine::firm::crew::Crew;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::setup::Setup;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 16;

/// The holders, by the engine's digest of their ML-KEM keys and by their keys for claims.
#[derive(Clone)]
pub struct Holders {
    kems: Digest,
    claims: Vec<Vec<u8>>,
}

/// The public key for claims of a secret seed. None with chance under 2^-252.
pub fn key_for_claims(seed: &[u8; 32]) -> Option<Vec<u8>> {
    ct::wiped!(1 << 18, { Some(Signer::new(seed, 0, &[1; 64])?.1) })
}

/// Whether this is the key of the seed.
fn gives(seed: &[u8; 32], key: &[u8]) -> bool {
    match key_for_claims(seed) {
        Some(own) => own[..] == *key,
        None => false,
    }
}

impl Holders {
    /// From the digest of the ML-KEM keys (setup::holders) and the keys for claims in order, which must come from an
    /// authentic source. None unless these are distinct and well formed.
    pub fn new(kems: &Digest, claims: &[Vec<u8>]) -> Option<Holders> {
        Roster::new(&[0; 64], claims)?;
        Some(Holders { kems: *kems, claims: claims.to_vec() })
    }

    /// Whether they are n, with the key of this seed at place me.
    fn hold(&self, n: usize, me: usize, seed: &[u8; 32]) -> bool {
        self.claims.len() == n && me < n && gives(seed, &self.claims[me])
    }

    fn claimed(&self) -> Digest {
        let mut all = Vec::new();
        for i in 0..self.claims.len() {
            all.extend_from_slice(&(self.claims[i].len() as u32).to_le_bytes());
            all.extend_from_slice(&self.claims[i]);
        }
        hash::digest("frazil-robust/claims", &[&all])
    }

    /// The digest in the terms of the set-up.
    pub fn digest(&self) -> Digest {
        claims::holders(&self.kems, &self.claimed())
    }

    /// Starts the set-up, as Setup::new does, from the seeds of both own keys. Order unless the terms fit a
    /// profile and name kems with these keys for claims, and the own keys are at their place.
    pub fn set_up(
        &self,
        (terms, me): (&Terms, usize),
        kems: &[Vec<u8>],
        (kem, claims): (&[u8; 64], &[u8; 32]),
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let Some(p) = Profile::robust(terms.f) else { return Err(Abort::Order) };
            if !p.fits(terms) || !self.hold(terms.n, me, claims) {
                return Err(Abort::Order);
            }
            Setup::firm(terms, me, (kems, &self.claimed()), kem, fresh)
        })
    }

    /// Starts key generation, as Keygen::new does, on the profile of the terms. Order unless they name these holders,
    /// with the key of this seed at its place, and the set-up has run among them.
    pub fn generate(
        &self,
        keys: &Keys,
        claims: &[u8; 32],
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if keys.terms.holders != self.digest() || !self.hold(keys.terms.n, keys.me, claims) {
                return Err(Abort::Order);
            }
            let (run, salt) = frazil::keygen::Keygen::firm(keys, fresh)?;
            Ok((Keygen(run), salt))
        })
    }
}

/// The context of all signatures on claims, which names design and set-up.
fn context(group: &Group) -> Vec<u8> {
    let mut out = b"frazil-robust/claim".to_vec();
    out.extend_from_slice(&group.setup);
    out
}

/// The signer of claims with coins for this key, and its public key. None on fresh bytes that are all zero.
pub fn signer(group: &Group, me: usize, seed: &[u8; 32], fresh: &[u8; 64]) -> Option<(Signer, Vec<u8>)> {
    if hash::same(fresh, &[0; 64]) {
        return None;
    }
    let start = Zeroizing::new(hash::digest("frazil-robust/start", &[fresh, &group.kid]));
    let (signer, own) = Signer::new(seed, me, &start)?;
    Some((signer.under(&context(group)), own))
}

/// Whether the group has a profile of this crate that fits the terms.
fn fits(group: &Group, terms: &Terms) -> bool {
    let p = &group.profile;
    p.firm && p.valid() && p.fits(terms) && terms.holders == group.holders
}

/// The roster of a group. Order unless group, terms and holders fit.
pub fn roster(group: &Group, terms: &Terms, holders: &Holders) -> Result<Roster, Abort> {
    let fits = fits(group, terms);
    let Some(out) = Roster::new(&group.kid, &holders.claims) else { return Err(Abort::Order) };
    if fits && holders.claims.len() == group.profile.n && holders.digest() == group.holders {
        Ok(out.under(&context(group)))
    } else {
        Err(Abort::Order)
    }
}

/// A holder's lasting state.
pub struct Holder {
    pub share: Share,
    pub keys: Keys,
    pub signer: Signer,
    pub roster: Roster,
    /// The keys of the last set of preparers.
    pub crew: Crew,
    /// The keys of pads after the message.
    pub layer: Zeroizing<Vec<Key>>,
    pub table: OffsetTable,
    /// The rules of this crate and of the engine that tests leave out.
    pub without: (u64, u64),
}

impl Holder {
    /// Order unless share, keys and keys for claims fit and some fresh byte is not zero.
    pub fn new(
        share: Share,
        keys: Keys,
        (seed, all): (&[u8; 32], &Holders),
        fresh: &[u8; 64],
    ) -> Result<Holder, Abort> {
        let roster = roster(share.group(), &keys.terms, all)?;
        let Some((signer, own)) = signer(share.group(), keys.me, seed, fresh) else {
            return Err(Abort::Order);
        };
        if !share.fits(&keys) || all.claims[keys.me] != own {
            return Err(Abort::Order);
        }
        let crew = Crew::new(&keys, &share.group().kid, share.group().profile.all())?;
        let (layer, table) = (crew::layers(&keys, &share.group().kid), view::offsets(share.group()));
        Ok(Holder { share, keys, signer, roster, crew, layer, table, without: (0, 0) })
    }

    pub fn group(&self) -> &Group {
        self.share.group()
    }

    pub fn me(&self) -> usize {
        self.keys.me
    }

    /// Whether a rule is in force.
    pub fn holds(&self, rule: u64) -> bool {
        rule::holds(self.without.0, rule)
    }
}
