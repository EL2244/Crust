//! Issuance on demand (RFC 9578): one request for each challenge.

use super::logic::auth::{Credential, Offer, read_offers, write_credential};
use super::logic::message::{Token, allows_origin, bare, challenge_digest, is_extensions, token_input, write_request};
use super::logic::sha256::sha256;
use super::{Error, Reply, TokenType, current_key, text};
use crate::{ClientError, Coins, Limits, Single, Store, guarded};
use zeroize::{Zeroize, Zeroizing};

/// The Content-Type of the requests of `OnDemand`.
pub const ON_DEMAND: &str = "application/private-token-request";

/// A token before its authenticator.
#[doc(hidden)]
pub struct Ticket(Box<Credential>);

impl Ticket {
    /// For the first challenge of this type and issuer that allows the site (it names the site, or none) and asks for
    /// no extensions or for ours. Its token-key is ignored: key and extensions are ours, since the issuer sees both.
    pub fn new(t: TokenType, issuer: &[u8], key_ref: &[u8], extensions: &[u8], field: &[u8], site: &[u8], nonce: &[u8; 32]) -> Result<Self, Error> {
        if t.kind.outputs != 1 || !if t.kind.tagged { is_extensions(extensions) } else { extensions.is_empty() } {
            return Err(Error::Malformed);
        }
        let fits = |o: &Offer| {
            let c = &o.challenge;
            let asked = o.extensions.is_empty() || o.extensions == extensions;
            c.kind == t.kind.value && c.issuer == issuer && !bare(site).is_empty() && allows_origin(&c.origin_info, site) && asked
        };
        let offer = read_offers(field).into_iter().find(fits).ok_or(Error::Challenge)?;
        let (digest, key_id) = (challenge_digest(&offer.challenge), sha256(key_ref));
        let token = || Token { kind: t.kind.value, nonce: *nonce, digest, key_id, auth: [0; sylvanite_core::params::DIGEST_BYTES] };
        Ok(guarded(|| Ticket(Box::new(Credential { token: token(), extensions: extensions.into() }))))
    }

    pub fn input(&self) -> Zeroizing<Vec<u8>> {
        guarded(|| Zeroizing::new(token_input(&self.0.token)))
    }

    pub fn info(&self) -> &[u8] {
        &self.0.extensions
    }

    pub fn request(&self, blinded: &[u8]) -> Vec<u8> {
        write_request(self.0.token.kind, self.0.token.key_id[31], blinded, &self.0.extensions)
    }

    pub fn header(mut self, output: &[u8; sylvanite_core::params::DIGEST_BYTES]) -> Zeroizing<String> {
        guarded(|| {
            self.0.token.auth = *output;
            let value = write_credential(&self.0);
            // Public: it goes to the site.
            sylvanite_ct::public_slice(&value);
            Zeroizing::new(text(value))
        })
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        self.0.token.nonce.zeroize();
        self.0.token.auth.zeroize();
    }
}

impl From<ClientError> for Error {
    fn from(e: ClientError) -> Self {
        match e {
            ClientError::Key => crate::Error::InvalidKey.into(),
            ClientError::Unknown | ClientError::Input => Error::Malformed,
            ClientError::Limit => Error::Budget,
            ClientError::Store => Error::Store,
            ClientError::Blind => crate::Error::Blind.into(),
            ClientError::Verify => crate::Error::Verify.into(),
        }
    }
}

/// Asks the issuer for a token when a site asks for one. Weaker than [`Client`](super::Client), and this file is not verified:
/// - Forgery and double spending are as for every client.
/// - Argued, not claimed: among clients with the same key and extensions, the bytes of a request do not link it to its token.
/// - Time does: issuer and site link each request to its visit by their logs. The issuer also marks a client by refusing, and
///   two wrong answers stop this object, eight the store, at all sites until the day ends.
pub struct OnDemand<S: Single, T: Store> {
    client: crate::Client<S, T>,
    t: TokenType,
    issuer: Vec<u8>,
    list: Vec<u8>,
    key_ref: Vec<u8>,
    extensions: Vec<u8>,
    clock: Box<dyn Fn() -> u64 + Send>,
}

impl<S: Single, T: Store> OnDemand<S, T> {
    /// S is V192, or V192T with fixed `extensions`. `list` is from `publish`, and `public_key` that of `current_key`; it is
    /// validated. The store counts wrong answers and must last (`FileStore`). `clock` is [`now`](super::now), except in tests.
    pub fn open(store: T, issuer: &str, list: Vec<u8>, public_key: &[u8], extensions: &[u8], clock: impl Fn() -> u64 + Send + 'static) -> Result<Self, Error> {
        let t = TokenType::of::<S>()?;
        let key_ref = current_key(&list, t, clock())?;
        let mut client = crate::Client::open(store, Limits::default(), &[&key_ref]).ok_or(Error::NoKey)?;
        client.validate(public_key)?;
        Ok(OnDemand { client, t, issuer: issuer.into(), list, key_ref, extensions: extensions.into(), clock: Box::new(clock) })
    }

    /// The Authorization value, to send to `site` once. `site` is the host, with its port, that sent the WWW-Authenticate value
    /// in a 401 over TLS and not after a redirect. Each call costs a token, and with an empty origin_info a site can spend it
    /// elsewhere: choose the sites. `post` sends the body to the issuer as [`ON_DEMAND`]. After `Directory` or `NoKey`, open
    /// again with a new list or key.
    pub fn token(
        &mut self,
        site: &str,
        www_authenticate: &[u8],
        rng: &mut impl Coins,
        post: impl FnOnce(&[u8]) -> Result<Reply, Error>,
    ) -> Result<Zeroizing<String>, Error> {
        if current_key(&self.list, self.t, (self.clock)())? != self.key_ref {
            return Err(Error::NoKey);
        }
        let nonce = guarded(|| crate::api::random(rng).map(Box::new))?;
        let ticket = Ticket::new(self.t, &self.issuer, &self.key_ref, &self.extensions, www_authenticate, site.as_bytes(), &nonce)?;
        let (blinded, job) = self.client.blind(&[&ticket.input()], ticket.info(), (self.clock)(), rng)?;
        let out = post(&ticket.request(&blinded)).and_then(|r| match (r.status, &r.content_type[..], r.body.len()) {
            (200, "application/private-token-response", n) if n == S::RESPONSE_LEN => Ok(self.client.finalize(&job, &r.body, (self.clock)())?),
            _ => Err(Error::Refused),
        });
        let _ = self.client.cancel(job);
        Ok(ticket.header(out?.first().ok_or(crate::Error::Verify)?.as_bytes()))
    }

    /// Ends the client.
    pub fn into_store(self) -> T {
        self.client.into_store()
    }
}
