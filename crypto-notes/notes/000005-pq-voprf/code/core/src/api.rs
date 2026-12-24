//! The logic of the public API (SPEC.md 9 to 11): length limits, key references, single use of the client's
//! state, fault checks and erasure. code/sylvanite adds types, the random numbers and Drop.

use crate::client::{self, State};
use crate::erase;
use crate::error::ApiError as Error;
use crate::keygen::{self, Key};
use crate::pack::bytes_to_words;
use crate::params::{DIGEST_BYTES, MAX_INPUT_LEN, REF_LEN};
use crate::params_ctx::{self, Ctx};
use crate::server::{self, EvalKey, ServerKey};
use crate::server_check;
use crate::sizes;
use crate::suites::suite;
use crate::transcript::{digest_from_bytes, digest_to_bytes};
use crate::wire::{ct_words, get_ct};
use crate::xof::{Digest, Shake256};
use alloc::boxed::Box;
use alloc::vec::Vec;
use sylvanite_ct::{barrier64, barrier8, hide_ref, public_bool, public_slice};

/// Seeds, blinding randomness and outputs.
pub type DigestBytes = [u8; DIGEST_BYTES];
pub type KeyRef = [u8; REF_LEN];

const DERIVE: [u8; 23] = *b"Sylvanite-v1-DeriveKey\0";

/// The tables of the suite with this id. They are on the heap, to keep the stack within what is erased.
#[inline(never)]
pub fn context(id: u8) -> Option<Box<Ctx>> {
    match suite(id) {
        Some(s) => Some(Box::new(Ctx::new(&s))),
        None => None,
    }
}

/// The tables, if a public key of this suite can have this many bytes. Nothing is allocated otherwise.
#[inline(never)]
fn context_for_key(id: u8, len: usize) -> Option<Box<Ctx>> {
    let Some(s) = suite(id) else { return None };
    if len < sizes::min_public_key(&s) || sizes::max_public_key(&s) < len {
        return None;
    }
    Some(Box::new(Ctx::new(&s)))
}

fn widen(e: params_ctx::Error) -> Error {
    match e {
        params_ctx::Error::Deserialize => Error::Deserialize,
        params_ctx::Error::InvalidKey => Error::InvalidKey,
        params_ctx::Error::InvalidInput => Error::InvalidInput,
        params_ctx::Error::InvalidRequest => Error::InvalidRequest,
        params_ctx::Error::Verify => Error::Verify,
        params_ctx::Error::Blind => Error::Blind,
        params_ctx::Error::KeyGen => Error::KeyGen,
    }
}

/// x, or'ed with the differences of two strings of the same length.
fn gather(a: &[u8], b: &[u8], mut x: u8) -> u8 {
    let mut i = 0;
    while i < a.len() {
        x = barrier8(x | (a[i] ^ b[i]));
        i += 1;
    }
    x
}

/// The differences of two vectors of the same length, or'ed.
pub(crate) fn gather_words(a: &[u64], b: &[u64]) -> u64 {
    let mut x = 0;
    let mut i = 0;
    while i < a.len() {
        x = barrier64(x | (a[i] ^ b[i]));
        i += 1;
    }
    x
}

/// Whether two strings are equal. Only the lengths and the verdict become public; every caller returns the verdict.
pub fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    public_bool(gather(a, b, 0) == 0)
}

fn make_ref(id: u8, kid: &Digest) -> KeyRef {
    let mut b = [id; REF_LEN];
    b[1..REF_LEN].copy_from_slice(&digest_to_bytes(kid));
    b
}

pub fn parse_ref(b: &[u8]) -> Result<KeyRef, Error> {
    if b.len() != REF_LEN {
        return Err(Error::Deserialize);
    }
    let mut out = [0u8; REF_LEN];
    out.copy_from_slice(b);
    Ok(out)
}

/// A key seed from a master secret of at least DIGEST_BYTES bytes and a label (SPEC.md 9.1).
pub fn derive_seed(id: u8, master: &[u8], label: &[u8]) -> Result<DigestBytes, Error> {
    if master.len() < DIGEST_BYTES {
        return Err(Error::InvalidInput);
    }
    let mut h = Shake256::new();
    h.absorb(&DERIVE);
    h.absorb(&[id]);
    h.absorb_word(master.len() as u64);
    h.absorb(master);
    h.absorb(label);
    let mut seed = [0u8; DIGEST_BYTES];
    h.finish().squeeze(&mut seed);
    Ok(seed)
}

pub struct PublicKey {
    cx: Box<Ctx>,
    key: Key,
}

/// The client's secrets for one request. `used` is set by the first call of finalize.
pub struct Session {
    id: u8,
    used: bool,
    st: State,
}

fn to_outputs(d: &[Digest]) -> Vec<DigestBytes> {
    let mut out = Vec::with_capacity(d.len());
    let mut i = 0;
    while i < d.len() {
        out.push(digest_to_bytes(&d[i]));
        i += 1;
    }
    out
}

impl PublicKey {
    fn expect(self, expected: &KeyRef) -> Result<PublicKey, Error> {
        if same_bytes(&self.key_ref(), expected) { Ok(self) } else { Err(Error::InvalidKey) }
    }

    pub fn validate_any(id: u8, pk: &[u8]) -> Result<PublicKey, Error> {
        let Some(cx) = context_for_key(id, pk.len()) else { return Err(Error::InvalidKey) };
        match keygen::validate(&cx, pk) {
            Ok(key) => Ok(PublicKey { cx, key }),
            Err(e) => Err(widen(e)),
        }
    }

    pub fn validate(id: u8, pk: &[u8], expected: &KeyRef) -> Result<PublicKey, Error> {
        if expected[0] != id {
            return Err(Error::InvalidKey);
        }
        match PublicKey::validate_any(id, pk) {
            Ok(key) => key.expect(expected),
            Err(e) => Err(e),
        }
    }

    pub fn shorten(id: u8, pk: &[u8]) -> Result<Vec<u8>, Error> {
        let Some(cx) = context_for_key(id, pk.len()) else { return Err(Error::InvalidKey) };
        match keygen::shorten(&cx, pk) {
            Ok(short) => Ok(short),
            Err(e) => Err(widen(e)),
        }
    }

    pub fn from_short(id: u8, short: &[u8], validated: &KeyRef) -> Result<PublicKey, Error> {
        let Some(s) = suite(id) else { return Err(Error::InvalidKey) };
        if short.len() != sizes::short_key(&s) {
            return Err(Error::InvalidKey);
        }
        let cx = Box::new(Ctx::new(&s));
        match keygen::load_short(&cx, short) {
            Ok(key) => PublicKey { cx, key }.expect(validated),
            Err(e) => Err(widen(e)),
        }
    }

    pub fn key_ref(&self) -> KeyRef {
        make_ref(self.cx.s.id, &self.key.kid)
    }

    /// Whether blind can accept this many inputs, the longest having this many bytes.
    pub fn inputs_ok(&self, count: usize, longest: usize) -> bool {
        count == self.cx.s.n_main && longest < MAX_INPUT_LEN
    }

    /// rnd must be fresh and uniform.
    pub fn blind(&self, inputs: Vec<Vec<u8>>, info: &[u8], rnd: &DigestBytes) -> Result<(Vec<u8>, Session), Error> {
        match client::blind(&self.cx, &self.key, info, inputs, &digest_from_bytes(rnd)) {
            Ok((req, st)) => Ok((req, Session { id: self.cx.s.id, used: false, st })),
            Err(e) => Err(widen(e)),
        }
    }

    fn outputs(&self, st: &State, response: &[u8]) -> Result<Vec<DigestBytes>, Error> {
        match client::finalize(&self.cx, st, response) {
            Ok(mut d) => {
                let out = to_outputs(&d);
                erase::digests(&mut d);
                Ok(out)
            }
            Err(e) => Err(widen(e)),
        }
    }

    /// Finalize. The session is spent and erased afterwards, whatever the result. Any key of the session's suite serves.
    pub fn finalize(&self, s: &mut Session, response: &[u8]) -> Result<Vec<DigestBytes>, Error> {
        let r = if s.used || s.id != self.cx.s.id { Err(Error::Verify) } else { self.outputs(&s.st, response) };
        s.erase();
        r
    }

    /// The first output of finalize.
    pub fn finalize_one(&self, s: &mut Session, response: &[u8]) -> Result<DigestBytes, Error> {
        match self.finalize(s, response) {
            Ok(mut all) => {
                if all.len() == 0 {
                    return Err(Error::Verify);
                }
                let first = all[0];
                erase::outputs(&mut all);
                Ok(first)
            }
            Err(e) => Err(e),
        }
    }
}

impl Session {
    /// Overwrites the secrets and spends the session.
    pub fn erase(&mut self) {
        self.used = true;
        erase::strings(&mut self.st.inputs);
        erase::words32(&mut self.st.src);
        erase::elements(&mut self.st.blind);
    }
}

fn evaluate(cx: &Ctx, ek: &EvalKey, input: &[u8], info: &[u8]) -> Result<DigestBytes, Error> {
    match server::evaluate(cx, ek, info, input) {
        Ok(d) => Ok(digest_to_bytes(&d)),
        Err(e) => Err(widen(e)),
    }
}

pub struct Server {
    pub(crate) cx: Box<Ctx>,
    pub(crate) key: ServerKey,
    /// A second copy of the decryption key S^T, for the fault check.
    pub(crate) second: Vec<u64>,
    pub(crate) sk: Vec<u8>,
    pub(crate) check: bool,
}

fn generate(id: u8, seed: &DigestBytes) -> Result<(Vec<u8>, Vec<u8>), Error> {
    let Some(cx) = context(id) else { return Err(Error::KeyGen) };
    match keygen::generate(&cx, &digest_from_bytes(seed)) {
        Ok(x) => Ok(x),
        Err(e) => Err(widen(e)),
    }
}

/// The server for a generated sk, with pk. Such a key loads unless the machine is faulty.
/// Erases sk, and pk if it is not returned.
fn finish(id: u8, mut pk: Vec<u8>, mut sk: Vec<u8>) -> Result<(Server, Vec<u8>), Error> {
    let r = Server::load(id, &sk);
    erase::bytes(&mut sk);
    match r {
        Ok(s) => Ok((s, pk)),
        Err(_) => {
            erase::bytes(&mut pk);
            Err(Error::Fault)
        }
    }
}

/// Whether two key pairs are equal, with one public verdict, which the caller returns.
fn same_pair(a: &(Vec<u8>, Vec<u8>), b: &(Vec<u8>, Vec<u8>)) -> bool {
    if a.0.len() != b.0.len() || a.1.len() != b.1.len() {
        return false;
    }
    public_bool(gather(&a.1, &b.1, gather(&a.0, &b.0, 0)) == 0)
}

fn erase_pair(a: &mut (Vec<u8>, Vec<u8>)) {
    erase::bytes(&mut a.0);
    erase::bytes(&mut a.1);
}

/// The first of two computations of a key pair, if they agree. Erases whatever is not returned.
fn agreed(mut a: (Vec<u8>, Vec<u8>), mut b: (Vec<u8>, Vec<u8>)) -> Option<(Vec<u8>, Vec<u8>)> {
    let same = same_pair(&a, &b);
    erase_pair(&mut b);
    if same {
        Some(a)
    } else {
        erase_pair(&mut a);
        None
    }
}

/// The common result of two runs of key generation: Fault if they differ or one fails, the first error if both fail.
fn twice(a: Result<(Vec<u8>, Vec<u8>), Error>, b: Result<(Vec<u8>, Vec<u8>), Error>) -> Result<(Vec<u8>, Vec<u8>), Error> {
    match a {
        Ok(mut x) => match b {
            Ok(y) => match agreed(x, y) {
                Some(k) => Ok(k),
                None => Err(Error::Fault),
            },
            Err(_) => {
                erase_pair(&mut x);
                Err(Error::Fault)
            }
        },
        Err(e) => match b {
            Ok(mut y) => {
                erase_pair(&mut y);
                Err(Error::Fault)
            }
            Err(_) => Err(e),
        },
    }
}

/// The server for the common result of two runs of key generation.
fn from_pair(id: u8, a: Result<(Vec<u8>, Vec<u8>), Error>, b: Result<(Vec<u8>, Vec<u8>), Error>) -> Result<(Server, Vec<u8>), Error> {
    match twice(a, b) {
        Ok((pk, sk)) => finish(id, pk, sk),
        Err(e) => Err(e),
    }
}

/// The server and pk, if both have the recorded reference and pk is valid. Erases them otherwise.
fn expecting(mut s: Server, mut pk: Vec<u8>, expected: &KeyRef) -> Result<(Server, Vec<u8>), Error> {
    if same_bytes(&s.key_ref(), expected) && s.releases(&pk) {
        Ok((s, pk))
    } else {
        s.erase();
        erase::bytes(&mut pk);
        Err(Error::Fault)
    }
}

/// The first of two computations of a response, if they agree.
fn settle(mut r: Vec<u8>, mut other: Vec<u8>) -> Result<Vec<u8>, Error> {
    if same_bytes(&r, &other) {
        Ok(r)
    } else {
        erase::bytes(&mut r);
        erase::bytes(&mut other);
        Err(Error::Fault)
    }
}

fn seed_of(sk: &[u8]) -> DigestBytes {
    let mut seed = [0u8; DIGEST_BYTES];
    seed.copy_from_slice(&sk[2..2 + DIGEST_BYTES]);
    seed
}

impl Server {
    /// The key for a fresh seed that is never used again.
    pub fn generate(id: u8, seed: &DigestBytes) -> Result<(Server, Vec<u8>), Error> {
        match generate(id, seed) {
            Ok((pk, sk)) => finish(id, pk, sk),
            Err(e) => Err(e),
        }
    }

    /// The key for a seed that may be used again: it is computed twice.
    pub fn from_seed(id: u8, seed: &DigestBytes) -> Result<(Server, Vec<u8>), Error> {
        let a = generate(id, hide_ref(seed));
        let b = generate(id, hide_ref(seed));
        from_pair(id, a, b)
    }

    /// The key for a seed whose reference was recorded. It is released only if it is valid under that reference.
    pub fn from_seed_expecting(id: u8, seed: &DigestBytes, expected: &KeyRef) -> Result<(Server, Vec<u8>), Error> {
        match Server::generate(id, seed) {
            Ok((s, pk)) => expecting(s, pk, expected),
            Err(e) => Err(e),
        }
    }

    pub fn load(id: u8, sk: &[u8]) -> Result<Server, Error> {
        let Some(cx) = context(id) else { return Err(Error::Deserialize) };
        match server::load_sk(&cx, sk) {
            Ok(key) => {
                let second = hide_ref(&key.st).clone();
                Ok(Server { cx, key, second, sk: sk.to_vec(), check: true })
            }
            Err(e) => Err(widen(e)),
        }
    }

    /// The public key, computed again and compared with the stored key id.
    pub fn public_key(&self) -> Result<Vec<u8>, Error> {
        match generate(self.cx.s.id, &seed_of(&self.sk)) {
            Ok((mut pk, mut sk)) => {
                let same = same_bytes(&sk, &self.sk);
                erase::bytes(&mut sk);
                if same && self.releases(&pk) {
                    Ok(pk)
                } else {
                    erase::bytes(&mut pk);
                    Err(Error::Fault)
                }
            }
            Err(e) => Err(e),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.sk.clone()
    }

    pub fn key_ref(&self) -> KeyRef {
        make_ref(self.cx.s.id, &self.key.key.kid)
    }

    /// Whether pk is valid and has this key's id.
    fn owns(&self, pk: &[u8]) -> bool {
        let own = self.key_ref();
        // The reference is published with the key.
        public_slice(&own);
        match PublicKey::validate(self.cx.s.id, pk, &own) {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// As owns, for the key that goes with this server's sk. It is public: without a fault, it was released before.
    fn releases(&self, pk: &[u8]) -> bool {
        public_slice(pk);
        self.owns(pk)
    }

    pub fn check_public_key(&self, pk: &[u8]) -> Result<(), Error> {
        if self.owns(pk) { Ok(()) } else { Err(Error::InvalidKey) }
    }

    pub fn skip_fault_check(&mut self) {
        self.check = false;
    }

    /// Whether the check is on and the two copies of S^T differ. Every caller returns the verdict.
    #[inline(never)]
    fn damaged(&self) -> bool {
        if !self.check {
            return false;
        }
        if self.key.st.len() != self.second.len() {
            return true;
        }
        public_bool(gather_words(&self.key.st, &self.second) != 0)
    }

    /// As settle, if the copies of S^T are still equal.
    fn conclude(&self, mut r: Vec<u8>, mut other: Vec<u8>) -> Result<Vec<u8>, Error> {
        if self.damaged() {
            erase::bytes(&mut r);
            erase::bytes(&mut other);
            return Err(Error::Fault);
        }
        settle(r, other)
    }

    /// The response again, from the second copy of S^T. The request has been verified.
    #[inline(never)]
    fn again(&self, request: &[u8], info: &[u8]) -> Vec<u8> {
        let ct = &request[0..8 * ct_words(&self.cx)];
        let Some(w) = bytes_to_words(ct) else { return Vec::new() };
        let Some((u, v)) = get_ct(&self.cx, &w) else { return Vec::new() };
        let mut z = server::decrypt(&self.cx, &self.second, &u, &v);
        let r = server::respond(&self.cx, &self.key.key.kid, info, ct, &z);
        erase::elements(&mut z);
        r
    }

    pub fn blind_evaluate(&self, request: &[u8], info: &[u8]) -> Result<Vec<u8>, Error> {
        if request.len() < sizes::min_request(&self.cx.s) || sizes::max_request(&self.cx.s) < request.len() {
            return Err(Error::InvalidRequest);
        }
        // The copies are compared before and after their use: whether two responses from different copies agree
        // depends on the key and the request.
        if self.damaged() {
            return Err(Error::Fault);
        }
        let r = match server::blind_evaluate(&self.cx, &self.key, info, request) {
            Ok(r) => r,
            Err(e) => return Err(widen(e)),
        };
        if !self.check {
            return Ok(r);
        }
        let other = hide_ref(self).again(hide_ref(request), hide_ref(info));
        hide_ref(self).conclude(r, other)
    }

    pub fn evaluate(&self, input: &[u8], info: &[u8]) -> Result<DigestBytes, Error> {
        evaluate(&self.cx, &self.key.ek, input, info)
    }

    pub fn evaluation_key(&self) -> Vec<u8> {
        server::put_ek(&self.cx, &self.key.ek)
    }

    /// Overwrites the secrets.
    pub fn erase(&mut self) {
        erase::words(&mut self.key.st);
        erase::words(&mut self.second);
        erase::elements(&mut self.key.ek.k);
        erase::bytes(&mut self.sk);
    }
}

pub struct Evaluator {
    pub(crate) cx: Box<Ctx>,
    pub(crate) ek: EvalKey,
}

impl Evaluator {
    pub fn load(id: u8, ek: &[u8]) -> Result<Evaluator, Error> {
        let Some(cx) = context(id) else { return Err(Error::Deserialize) };
        match server::load_ek(&cx, ek) {
            Ok(ek) => Ok(Evaluator { cx, ek }),
            Err(e) => Err(widen(e)),
        }
    }

    pub fn key_ref(&self) -> KeyRef {
        make_ref(self.cx.s.id, &self.ek.kid)
    }

    pub fn evaluate(&self, input: &[u8], info: &[u8]) -> Result<DigestBytes, Error> {
        evaluate(&self.cx, &self.ek, input, info)
    }

    /// Whether `output` is the output for this input. False on any error.
    pub fn verify(&self, input: &[u8], info: &[u8], output: &[u8]) -> bool {
        server_check::verify(&self.cx, &self.ek, info, input, output)
    }

    /// Overwrites the secrets.
    pub fn erase(&mut self) {
        erase::elements(&mut self.ek.k);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fault_in_key_derivation_is_caught() {
        let a = generate(2, &[1; DIGEST_BYTES]).unwrap();
        let mut b = a.clone();
        assert!(agreed(a.clone(), b.clone()).is_some());
        *b.0.last_mut().unwrap() ^= 1;
        assert!(agreed(a, b).is_none());
    }

    #[test]
    fn a_damaged_public_key_is_not_released() {
        let (server, mut pk) = Server::generate(2, &[1; DIGEST_BYTES]).unwrap();
        let r = server.key_ref();
        let (server, _) = expecting(server, pk.clone(), &r).unwrap();
        *pk.last_mut().unwrap() ^= 1;
        assert_eq!(expecting(server, pk, &r).err(), Some(Error::Fault));
    }

    #[test]
    fn fault_in_the_secret_key_is_caught() {
        let (mut server, pk) = Server::from_seed(2, &[1; DIGEST_BYTES]).unwrap();
        let mut kref = server.key_ref();
        assert_eq!(Server::from_seed_expecting(2, &[1; DIGEST_BYTES], &kref).unwrap().1, pk);
        kref[DIGEST_BYTES] ^= 1;
        assert_eq!(Server::from_seed_expecting(2, &[1; DIGEST_BYTES], &kref).err(), Some(Error::Fault));
        let key = PublicKey::validate_any(2, &pk).unwrap();
        let (request, mut s) = key.blind(alloc::vec![b"x".to_vec()], b"", &[2; DIGEST_BYTES]).unwrap();
        let good = server.blind_evaluate(&request, b"").unwrap();
        server.second[3] ^= 1;
        assert_eq!(server.blind_evaluate(&request, b""), Err(Error::Fault));
        assert_eq!(server.blind_evaluate(&alloc::vec![0; request.len()], b""), Err(Error::Fault));
        assert_eq!(server.conclude(good.clone(), good.clone()), Err(Error::Fault));
        server.second[3] ^= 1;
        assert_eq!(server.conclude(good.clone(), good.clone()), Ok(good.clone()));
        assert_eq!(server.conclude(good.clone(), alloc::vec![0; good.len()]), Err(Error::Fault));
        server.key.st[3] ^= 1;
        assert_eq!(server.blind_evaluate(&request, b""), Err(Error::Fault));
        server.skip_fault_check();
        assert_ne!(server.blind_evaluate(&request, b"").unwrap(), good);
        assert!(key.finalize(&mut s, &good).is_ok());
        assert_eq!(key.finalize(&mut s, &good), Err(Error::Verify));
    }

    /// A server with a key id over an arbitrary proof digest, which loading does not check, and its short public key.
    fn unproved(id: u8) -> (Server, PublicKey) {
        let (cx, seed, digest) = (context(id).unwrap(), [3; crate::params::HW], [4; crate::params::HW]);
        let draw = |a| keygen::draw(&cx, &keygen::attempt_seed(&cx, &seed, a)).unwrap();
        let a = (0..).find(|&a| keygen::k2(&cx, &draw(a))).unwrap();
        let body = crate::wire::put_body(&cx, &draw(a).body);
        let bytes = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        let kid = crate::phash::key_id(&cx, &body, &digest);
        let server = Server::load(id, &[&[1, id][..], &bytes(&seed), &[a as u8], &bytes(&digest), &bytes(&kid)].concat()).unwrap();
        let key = PublicKey::from_short(id, &[&[1, id][..], &bytes(&body), &bytes(&digest)].concat(), &server.key_ref()).unwrap();
        (server, key)
    }

    #[test]
    fn lengths_of_public_keys() {
        for id in 2..=5 {
            let s = suite(id).unwrap();
            let (least, most) = (sizes::min_public_key(&s), sizes::max_public_key(&s));
            let allowed = [0, least - 1, least, most, most + 1, usize::MAX].map(|n| context_for_key(id, n).is_some());
            assert_eq!(allowed, [false, false, true, true, false, false]);
        }
    }

    #[test]
    fn lengths_of_requests_come_before_the_fault_check() {
        let (mut server, _) = unproved(2);
        server.second[0] ^= 1;
        let (least, most) = (sizes::min_request(&server.cx.s), sizes::max_request(&server.cx.s));
        for (n, e) in [(0, Error::InvalidRequest), (least - 1, Error::InvalidRequest), (least, Error::Fault), (most, Error::Fault),
                       (most + 1, Error::InvalidRequest), (2 * most, Error::InvalidRequest)] {
            assert_eq!(server.blind_evaluate(&alloc::vec![0; n], b""), Err(e), "{n}");
        }
    }

    #[test]
    fn without_the_check_the_second_copy_is_not_read() {
        let (mut server, key) = unproved(2);
        let (request, _) = key.blind(alloc::vec![b"x".to_vec()], b"", &[2; DIGEST_BYTES]).unwrap();
        let good = server.blind_evaluate(&request, b"").unwrap();
        server.skip_fault_check();
        server.second[3] ^= 1;
        assert_eq!(server.blind_evaluate(&request, b""), Ok(good));
    }

    #[test]
    fn the_stored_key_must_be_the_generated_one() {
        let (mut server, pk) = Server::generate(2, &[1; DIGEST_BYTES]).unwrap();
        assert_eq!(server.public_key(), Ok(pk));
        *server.sk.last_mut().unwrap() ^= 1;
        assert_eq!(server.public_key(), Err(Error::Fault));
    }

    #[test]
    fn every_difference_shows() {
        for i in 0..4 {
            let mut b = [7u64; 4];
            b[i] ^= 1 << 63;
            assert_ne!(gather_words(&[7; 4], &b), 0);
            b[(i + 1) % 4] ^= 1 << 63;
            assert_ne!(gather_words(&[7; 4], &b), 0);
        }
        let pair = |a: u8, b: u8| (alloc::vec![0, a], alloc::vec![0, b]);
        assert!(same_pair(&pair(1, 2), &pair(1, 2)));
        assert!(!same_pair(&pair(1, 2), &pair(3, 2)) && !same_pair(&pair(1, 2), &pair(1, 3)));
    }

    #[test]
    fn outputs_keep_their_order() {
        let d = [1, 2, 3, 4].map(|x| [x; crate::params::HW]);
        assert_eq!(to_outputs(&d), d.map(|x| digest_to_bytes(&x)));
    }

    #[test]
    fn a_long_master_is_framed_by_its_length() {
        let master = [9; 300];
        let mut want = [0; DIGEST_BYTES];
        crate::xof::shake256(&[&b"Sylvanite-v1-DeriveKey\0\x03"[..], &300u64.to_le_bytes(), &master, b"label"].concat(), &mut want);
        assert_eq!(derive_seed(3, &master, b"label"), Ok(want));
    }

    #[test]
    fn erasing_clears_every_secret() {
        use crate::scheme::{Erase, Plain};
        let zero = |x: &[params_ctx::F]| x.iter().all(|x| x.v.iter().all(|&l| l == 0));
        let (mut server, key) = unproved(4);
        let mut evaluator = Evaluator::load(4, &server.evaluation_key()).unwrap();
        let (_, mut s) = key.blind(alloc::vec![b"x".to_vec()], b"", &[2; DIGEST_BYTES]).unwrap();
        assert!(s.st.src.contains(&1) && !zero(&s.st.blind) && !zero(&evaluator.ek.k));
        Plain::erase_state(&mut s);
        assert!(s.used && s.st.inputs == [[0]] && s.st.src.iter().all(|&x| x == 0) && zero(&s.st.blind));
        Plain::erase_eval(&mut evaluator);
        assert!(zero(&evaluator.ek.k));
        Plain::erase_secret(&mut server);
        assert!(server.key.st.iter().chain(&server.second).all(|&x| x == 0) && zero(&server.key.ek.k) && server.sk.iter().all(|&x| x == 0));
        let mut pair = (alloc::vec![1; 3], alloc::vec![1; 3]);
        erase_pair(&mut pair);
        assert_eq!(pair, (alloc::vec![0; 3], alloc::vec![0; 3]));
    }

    #[test]
    fn two_failures_give_the_first_error() {
        assert_eq!(from_pair(2, Err(Error::KeyGen), Err(Error::Fault)).err(), Some(Error::KeyGen));
    }
}
