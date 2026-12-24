//! The issuer and the origin: keys, and the calls of the OPRF between the steps of the logic.

use super::logic::bytes::{ct_eq, get64};
use super::logic::directory::{Directory, Entry, entry_ok, key_path, spaced};
use super::logic::{auth, issuer, json, kind, origin, serve};
use super::{Error, SpentStore, TokenType, WINDOW, text};
use crate::scheme::{Dispatch, Eval, Schemes, Secret};
use crate::{Coins, add_check, guarded, strip_check};
use core::cmp::Reverse;
use core::ops::Range;
use core::sync::atomic::{AtomicBool, Ordering::SeqCst};
use zeroize::Zeroizing;

/// Type, start, end, key and check value.
fn seal(e: &Entry, key: &[u8]) -> Zeroizing<Vec<u8>> {
    let parts = [&e.kind.to_be_bytes()[..], &e.not_before.to_be_bytes(), &e.not_after.to_be_bytes(), key];
    guarded(|| add_check(&Zeroizing::new(parts.concat())).expect("length"))
}

fn unseal(stored: &[u8]) -> Result<(TokenType, Range<u64>, &[u8]), Error> {
    let (kind, rest) = strip_check(stored)?.split_at(2);
    let (start, rest) = get64(rest).ok_or(Error::Malformed)?;
    let (end, key) = get64(rest).ok_or(Error::Malformed)?;
    Ok((TokenType::new(u16::from_be_bytes([kind[0], kind[1]]))?, start..end, key))
}

fn entry(t: TokenType, key: Vec<u8>, valid: Range<u64>) -> Result<Entry, Error> {
    Some(Entry { kind: t.kind.value, key, not_before: valid.start, not_after: valid.end }).filter(entry_ok).ok_or(Error::Malformed)
}

/// An issuer's key, with the time in which it is valid (seconds since 1970) and its public key.
pub struct IssuerKey {
    entry: Entry,
    key: Secret,
    public: Vec<u8>,
}

impl IssuerKey {
    /// Takes up to a few seconds. `Client` requests under a key that is valid from the start of a period to the end of the next.
    pub fn generate(t: TokenType, valid: Range<u64>, rng: &mut impl Coins) -> Result<Self, Error> {
        let (key, public) = t.scheme.generate(rng)?;
        Ok(IssuerKey { entry: entry(t, key.key_ref(), valid)?, key, public })
    }

    /// Checks the check value, and that `public` is valid and belongs to the key.
    pub fn from_bytes(stored: &[u8], public: Vec<u8>) -> Result<Self, Error> {
        let (t, valid, secret) = unseal(stored)?;
        let key = Dispatch::load(t.scheme.code(), secret)?;
        Dispatch::validate(t.scheme.code(), &public, &key.key_ref())?;
        Ok(IssuerKey { entry: entry(t, key.key_ref(), valid)?, key, public })
    }

    /// The secret part, with a check value.
    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        seal(&self.entry, &self.key.to_bytes())
    }

    pub fn public_key(&self) -> &[u8] {
        &self.public
    }

    /// The token-key of directories and challenges: the bytes that name the public key.
    pub fn key_ref(&self) -> &[u8] {
        &self.entry.key
    }

    pub fn valid(&self) -> Range<u64> {
        self.entry.not_before..self.entry.not_after
    }

    /// What an origin needs to check tokens, for `OriginKey::from_bytes`. Its holder can also make tokens.
    pub fn origin_key(&self) -> Zeroizing<Vec<u8>> {
        seal(&self.entry, &self.key.evaluation_key())
    }
}

pub struct Issuer {
    directory: Directory,
    secrets: Vec<Secret>,
    publics: Vec<Vec<u8>>,
}

/// An HTTP response.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reply {
    pub status: u16,
    pub content_type: String,
    pub body: Vec<u8>,
}

impl Issuer {
    /// `Directory` if the keys break the rules of `publish` for one list, or if two of a type that are valid together share the
    /// byte that names them in requests: generate the new one again.
    pub fn new(request_path: &str, mut keys: Vec<IssuerKey>) -> Result<Self, Error> {
        keys.sort_by_key(|k| Reverse(k.entry.not_before));
        let directory = Directory { uri: request_path.into(), keys: keys.iter().map(|k| k.entry.clone()).collect() };
        let (secrets, publics) = keys.into_iter().map(|k| (k.key, k.public)).unzip();
        if !issuer::keys_ok(&directory.keys) || !spaced(&directory.keys, WINDOW) {
            return Err(Error::Directory);
        }
        Ok(Issuer { directory, secrets, publics })
    }

    /// The text to serve at `DIRECTORY_PATH`, and to pass to `publish`.
    pub fn directory(&self) -> Vec<u8> {
        json::write_directory(&self.directory)
    }

    /// The public key that is served at this path.
    pub fn public_key(&self, path: &str) -> Option<&[u8]> {
        self.directory.keys.iter().position(|e| key_path(e) == path.as_bytes()).map(|i| &self.publics[i][..])
    }

    /// Whether a key has stopped at a fault. Then every request gives 500, those under way included, and no new one is charged.
    pub fn faulted(&self) -> bool {
        self.secrets.iter().any(Secret::faulted)
    }

    /// The longest body to read for this Content-Type, or None (415).
    pub fn max_request(content_type: &str) -> Option<usize> {
        issuer::limit(content_type.as_bytes()).ok().map(|x| x.1)
    }

    /// Answers a token request of a client that the caller has authenticated. `allowed` lists the extensions due to it
    /// (V192T only). `charge` takes so many tokens from its quota, atomically, and tells whether they were there; never refund.
    pub fn answer(&self, content_type: &str, body: &[u8], allowed: &[Vec<u8>], now: u64, charge: impl FnOnce(usize) -> bool) -> Reply {
        let only = |status| Reply { status, ..Reply::default() };
        let form = match issuer::limit(content_type.as_bytes()) {
            _ if self.faulted() => return only(500),
            Ok((_, most)) if body.len() > most => return only(413),
            Ok((form, _)) => form,
            Err(status) => return only(status),
        };
        let plan = match issuer::plan(&self.directory.keys, allowed, form, body, now) {
            Ok(plan) if charge(plan.charge) => plan,
            Ok(_) => return only(429),
            Err(status) => return only(status),
        };
        match guarded(|| serve::answer::<Dispatch>(&self.secrets, &plan)) {
            _ if self.faulted() => only(500),
            (status @ (200 | 206), body) => Reply { status, content_type: text(kind::response_media(form)), body },
            (status, _) => only(status),
        }
    }
}

/// The evaluation key of an issuer's key. It does not contain the lattice secret.
pub struct OriginKey(Entry, Eval);

impl OriginKey {
    pub fn from_bytes(stored: &[u8]) -> Result<Self, Error> {
        let (t, valid, ek) = unseal(stored)?;
        let key = Dispatch::evaluator(t.scheme.code(), ek)?;
        Ok(OriginKey(entry(t, key.key_ref(), valid)?, key))
    }
}

pub struct Origin {
    rules: Box<origin::Origin>,
    keys: Vec<Eval>,
    spent: Box<dyn SpentStore>,
    broken: AtomicBool,
}

impl Origin {
    /// `origin_info` lists the names of the sites that accept the tokens, with commas, or is empty for any site. Keys of
    /// other types are ignored. `extensions` are the values accepted (V192T only); the first is suggested.
    pub fn new(
        t: TokenType,
        (issuer, origin_info): (&str, &str),
        mut keys: Vec<OriginKey>,
        extensions: Vec<Vec<u8>>,
        spent: impl SpentStore + 'static,
    ) -> Result<Self, Error> {
        if !keys.iter().any(|k| k.0.kind == t.kind.value) {
            return Err(Error::NoKey);
        }
        keys.sort_by_key(|k| Reverse(k.0.not_before));
        let (entries, keys) = keys.into_iter().map(|k| (k.0, k.1)).unzip();
        let (issuer, origin_info) = (issuer.into(), origin_info.into());
        let rules = Box::new(origin::Origin { kind: t.kind, issuer, origin_info, keys: entries, extensions, period: 0, secret: [0; 32] });
        let origin = Origin { rules, keys, spent: Box::new(spent), broken: AtomicBool::new(false) };
        if origin::origin_ok(&origin.rules) { Ok(origin) } else { Err(Error::Malformed) }
    }

    /// Challenges change every `period` seconds and are accepted for two, so spent tokens are kept no longer. For `OnDemand`
    /// only: `Client` answers no such challenge. `secret` is random and shared by the servers of this origin.
    pub fn with_contexts(mut self, period: u64, secret: &[u8; 32]) -> Result<Self, Error> {
        if period == 0 || guarded(|| ct_eq(secret, &[0; 32])) {
            return Err(Error::Malformed);
        }
        guarded(|| (self.rules.period, self.rules.secret) = (period, *secret));
        Ok(self)
    }

    /// The WWW-Authenticate value for a 401.
    pub fn challenge(&self, now: u64) -> Result<String, Error> {
        let field = auth::write_offer(&guarded(|| origin::offer(&self.rules, now))?);
        // Public: it goes to every client.
        sylvanite_ct::public_slice(&field);
        Ok(text(field))
    }

    /// Whether a key or the table of spent tokens has stopped at a fault of the hardware.
    pub fn faulted(&self) -> bool {
        self.broken.load(SeqCst) || self.keys.iter().any(Eval::faulted)
    }

    /// Whether the store gives `Store` until a restart, after a failed write.
    pub fn store_stopped(&self) -> bool {
        self.spent.stopped()
    }

    /// Checks the token in an Authorization value and records it as spent. After a fault it gives `Fault` and
    /// records nothing. A clock that ran ahead can make valid tokens `Spent` until the time that it showed.
    pub fn redeem(&self, authorization: &[u8], now: u64) -> Result<(), Error> {
        guarded(|| {
            let claim = serve::admit::<Dispatch>(&self.rules, &self.keys, authorization, now);
            if self.faulted() {
                return Err(crate::Error::Fault.into());
            }
            let claim = claim?;
            let r = self.spent.insert(&claim.nonce, claim.expires, now);
            self.broken.fetch_or(r == Err(crate::Error::Fault.into()), SeqCst);
            r
        })
    }
}

impl Drop for Origin {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.rules.secret);
    }
}
