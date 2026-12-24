//! Signing in four rounds. The coordinator learns the commitment, the scalar v and the masked check value, and last
//! the response under a cover that cancels only if the attempt passed and all values before were true.
use crate::binding::{bind_picks, pad_online};
use crate::channel::{Channel, Landed, Round, same};
use crate::error::{Abort, check};
use crate::field::{Fp, Fq};
use crate::fips::LEN_L;
use crate::hash::{encode, spans};
use crate::mac::KEYS;
use crate::online::{self, Attempt, Loaded, PACKED, SentCheck, SentV, SentW};
use crate::secret::Secret;
use crate::session::{Coordinator, Next, Party, Session};
use crate::share::Mark;
use crate::task::{counted, rising};
use crate::wire::{Field, write_values};

/// A ready batch: the attempts that are left, and what each request reads. It lives in memory alone, since a copy
/// could spend an attempt twice.
pub struct Prepared {
    pub(crate) channel: Channel,
    pub(crate) loaded: Loaded,
    /// The signer's additive share of s1 mod q. The coordinator holds none.
    pub(crate) key_share: Secret<Vec<Fq>>,
    /// The M' of the key file of this sharing.
    pub(crate) key_file: Vec<u8>,
    /// None marks an attempt that is void or spent. Boxes keep old bytes of the stack out of empty places.
    pub(crate) attempts: Vec<Option<Box<Attempt>>>,
}

/// FIPS 204's M' for pure ML-DSA, if the context has at most 255 bytes.
pub fn formatted(context: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    if context.len() > 255 {
        return None;
    }
    let mut out = vec![0, context.len() as u8];
    out.extend_from_slice(context);
    out.extend_from_slice(message);
    Some(out)
}

/// The start of the identifiers of NIST's hashes, in DER.
const HASHES: [u8; 10] = [6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2];

/// Whether these bytes name SHA-384, SHA-512, SHA3-384, SHA3-512 or SHAKE256, and end in a digest of its length.
fn strong(named: &[u8]) -> bool {
    if named.len() < 11 || !same(&named[..10], &HASHES) {
        return false;
    }
    let (id, size) = (named[10], named.len() - 11);
    (size == 48 && (id == 2 || id == 9)) || (size == 64 && (id == 3 || id == 10 || id == 12))
}

/// Whether M' has a form of FIPS 204: pure, or with a hash of the strength that its section 5.4 asks for.
pub fn framed(message: &[u8]) -> bool {
    if message.len() < 2 || message[0] > 1 || message.len() - 2 < message[1] as usize {
        return false;
    }
    message[0] == 0 || strong(&message[2 + message[1] as usize..])
}

/// The same values in the opposite order, so that pop gives them in their first order.
fn reversed<T>(mut values: Vec<T>) -> Vec<T> {
    let mut out = Vec::with_capacity(values.len());
    while let Some(value) = values.pop() {
        out.push(value);
    }
    out
}

impl Prepared {
    /// The M' of the key file of this sharing, a public value.
    pub fn key_file(&self) -> &[u8] {
        &self.key_file
    }

    /// The name of the batch, which each request carries.
    pub fn sid(&self) -> &[u8; 64] {
        &self.channel.sid
    }

    /// The indices of the signers in their committee.
    pub fn signers(&self) -> &[u8] {
        &self.channel.parties.signers
    }

    fn is_left(&self, number: usize) -> bool {
        number < self.attempts.len() && self.attempts[number].is_some()
    }

    /// The numbers of the attempts that are left.
    pub fn left(&self) -> Vec<u8> {
        let mut left = Vec::new();
        for number in 0..self.attempts.len() {
            if self.is_left(number) {
                left.push(number as u8);
            }
        }
        left
    }

    /// The public part of an attempt's nonce, for tests.
    #[cfg(feature = "insecure-engine")]
    pub fn public_nonce(&self, number: u8) -> Option<Vec<Fq>> {
        Some(self.attempts.get(number as usize)?.as_ref()?.public.clone())
    }

    /// This party's shares of the values that an attempt's test row and cell row carry, for tests.
    #[cfg(feature = "insecure-engine")]
    pub fn carried(&self, number: u8) -> Option<(Vec<Fp>, Vec<Fp>)> {
        let rows = &self.attempts.get(number as usize)?.as_ref()?.rows;
        let test = (0..crate::placement::TEST_ROW_MASKS).map(|k| rows.test.value(0, k)).collect();
        Some((test, (0..120).map(|j| rows.cells.value(0, j)).collect()))
    }

    /// At the coordinator: spends these rising attempts on M', and gives the request to send to the signers.
    pub fn request(
        &mut self,
        numbers: &[u8],
        message: &[u8],
    ) -> Result<(Coordinator<Signing>, Vec<u8>), Abort> {
        check(Abort::OutOfTurn, !self.channel.is_party)?;
        check(Abort::Request, numbers.len() < 256)?;
        let listed = counted(numbers);
        let (signing, first) = self.spend(&listed, message)?;
        Ok((Coordinator::begin(signing, first), encode(&[&self.channel.sid, &listed, message]).to_vec()))
    }

    /// At a signer: starts on a request that names this batch and this M', as FIPS 204 formats it (C12). The call is
    /// the consent to sign M' on the sharing with this key file (Share::key_file), which the consent's record gives.
    pub fn sign(
        &mut self,
        sharing: &[u8],
        request: &[u8],
        message: &[u8],
    ) -> Result<(Party<Signing>, Vec<u8>), Abort> {
        check(Abort::Request, framed(message) && same(sharing, &self.key_file))?;
        self.start(request, message)
    }

    /// The same on the key file of this sharing, with the mark of the party's share.
    pub fn sign_key_file(&mut self, mark: &Mark, request: &[u8]) -> Result<(Party<Signing>, Vec<u8>), Abort> {
        check(Abort::OutOfTurn, self.channel.is_party)?;
        check(Abort::Request, mark.fits(&self.key_file, self.channel.index()))?;
        let message = self.key_file.to_vec();
        self.start(request, &message)
    }

    fn start(&mut self, request: &[u8], message: &[u8]) -> Result<(Party<Signing>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            check(Abort::OutOfTurn, self.channel.is_party)?;
            let parts = match spans(request, 3) {
                Some(parts) => parts,
                None => return Err(Abort::Request),
            };
            check(
                Abort::Request,
                parts[0].of(request) == &self.channel.sid[..] && parts[2].of(request) == message,
            )?;
            let (signing, first) = self.spend(parts[1].of(request), message)?;
            Party::begin(signing, first)
        })
    }

    /// Takes one attempt out of the batch, and appends the share of its commitment.
    fn take(&mut self, number: usize, opened: &mut Vec<SentW>, shares: &mut Vec<Fp>) {
        if let Some(attempt) = self.attempts[number].take() {
            let (attempt, share) = online::open_w(*attempt);
            shares.extend_from_slice(&share);
            opened.push(attempt);
        }
    }

    /// Takes the listed attempts out of the batch, so that none meets a second message, and forms round 1.
    fn spend(&mut self, listed: &[u8], message: &[u8]) -> Result<(Signing, Round), Abort> {
        let numbers = match rising(listed) {
            Some(numbers) => numbers,
            None => return Err(Abort::Request),
        };
        let mut left = !numbers.is_empty();
        for i in 0..numbers.len() {
            left &= self.is_left(numbers[i] as usize);
        }
        check(Abort::Request, left)?;
        let (mut opened, mut shares) = (Vec::new(), Secret::new(Vec::with_capacity(PACKED * numbers.len())));
        for i in 0..numbers.len() {
            self.take(numbers[i] as usize, &mut opened, &mut shares);
        }
        let (channel, mu) = (self.channel.branch(listed, message), self.loaded.key.mu(message));
        let (picked, checked, signatures) = (Vec::new(), Vec::new(), Vec::new());
        let mut signing = Signing { channel, mu, round: 0, opened, picked, checked, signatures };
        let first = signing.padded(shares);
        Ok((signing, first))
    }
}

/// One request, at a signer or at the coordinator.
pub struct Signing {
    channel: Channel,
    mu: [u8; 64],
    /// The round whose reply the session awaits, from 1 to 4.
    round: u8,
    opened: Vec<SentW>,
    picked: Vec<SentV>,
    checked: Vec<SentCheck>,
    signatures: Vec<Vec<u8>>,
}

impl Signing {
    /// The next round, on this signer's padded values.
    fn padded(&mut self, mut values: Secret<Vec<Fp>>) -> Round {
        self.round += 1;
        pad_online(&self.channel, self.round, &mut values);
        Round::new(vec![Field::values(values.len())], vec![write_values(&values)])
    }

    /// Picks on one returned commitment. It gives the pick's bytes, which are empty if the attempt ends here.
    fn pick(&mut self, attempt: SentW, loaded: &Loaded, sums: &[Fp], shares: &mut Vec<Fp>) -> Vec<u8> {
        let (mut bytes, mut w) = (Vec::new(), [Fp::ZERO; PACKED]);
        w.copy_from_slice(sums);
        if let Some((attempt, share)) = online::open_v(attempt, loaded, &self.mu, &w) {
            bytes.extend_from_slice(&(attempt.pick().offset as u16).to_le_bytes());
            bytes.extend_from_slice(&attempt.pick().ctilde);
            shares.push(share);
            self.picked.push(attempt);
        }
        bytes
    }

    /// Round 2: the shares of v, for the attempts that have a pick.
    fn open_v(&mut self, loaded: &Loaded, sums: &[Fp]) -> Next {
        let mut opened = reversed(core::mem::take(&mut self.opened));
        let (mut picks, mut shares) = (Vec::new(), Secret::new(Vec::with_capacity(opened.len())));
        while let Some(attempt) = opened.pop() {
            let at = PACKED * picks.len();
            picks.push(self.pick(attempt, loaded, &sums[at..at + PACKED], &mut shares));
        }
        bind_picks(&mut self.channel, &picks);
        if self.picked.is_empty() { Next::Done } else { Next::Round(self.padded(shares)) }
    }

    /// Round 3: the masked check shares.
    fn open_check(&mut self, loaded: &Loaded, sums: &[Fp]) -> Next {
        let mut picked = reversed(core::mem::take(&mut self.picked));
        let mut shares = Secret::new(Vec::with_capacity(KEYS * picked.len()));
        while let Some(attempt) = picked.pop() {
            let (attempt, share) = online::open_check(attempt, &loaded.params, sums[self.checked.len()]);
            shares.extend_from_slice(&share[..]);
            self.checked.push(attempt);
        }
        Next::Round(self.padded(shares))
    }

    /// Round 4: a signer's covered responses, which erase its attempts. The coordinator keeps its own to assemble.
    fn respond(&mut self, key_share: &[Fq], sums: &[Fp]) -> Next {
        let count = self.checked.len();
        if !self.channel.is_party {
            self.round += 1;
            return Next::Last(Round::silent(vec![Field::values(LEN_L * count)]));
        }
        let (mut checked, mut share) =
            (reversed(core::mem::take(&mut self.checked)), Secret::new([Fq::ZERO; LEN_L]));
        let (mut values, mut at) = (Secret::new(Vec::with_capacity(LEN_L * count)), 0);
        share.copy_from_slice(key_share);
        while let Some(attempt) = checked.pop() {
            values.extend_from_slice(&online::respond(
                attempt,
                &[sums[at], sums[at + 1], sums[at + 2]],
                &share,
            ));
            at += KEYS;
        }
        Next::Last(self.padded(values))
    }

    /// Keeps the signature of attempt k, if the summed response gives one.
    fn assemble(&mut self, k: usize, loaded: &Loaded, sums: &[Fp]) {
        let mut z = [Fp::ZERO; LEN_L];
        z.copy_from_slice(&sums[LEN_L * k..LEN_L * (k + 1)]);
        if let Some(signature) = online::assemble(&self.checked[k], &loaded.key, &self.mu, &z) {
            self.signatures.push(signature);
        }
    }
}

impl Session for Signing {
    /// The batch that the request came from.
    type Context = Prepared;
    type AtParty = ();
    /// Each signature that the verifier accepts, in the order of the attempts. There may be none.
    type AtCoordinator = Vec<Vec<u8>>;

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn step(&mut self, batch: &Prepared, landed: Landed) -> Result<Next, Abort> {
        let own = batch.channel.sid == self.channel.sid && batch.channel.place == self.channel.place;
        check(Abort::OutOfTurn, own && batch.channel.is_party == self.channel.is_party)?;
        let sums = landed.values::<Fp>(0);
        if self.round == 1 {
            Ok(self.open_v(&batch.loaded, &sums))
        } else if self.round == 2 {
            Ok(self.open_check(&batch.loaded, &sums))
        } else if self.round == 3 {
            Ok(self.respond(&batch.key_share, &sums))
        } else {
            for k in 0..self.checked.len() {
                self.assemble(k, &batch.loaded, &sums);
            }
            Ok(Next::Done)
        }
    }

    fn hand_out(&self, _: &[u64]) -> Vec<Vec<Fp>> {
        Vec::new()
    }

    fn party_result(&mut self) -> Result<(), Abort> {
        Ok(())
    }

    fn coordinator_result(&mut self) -> Result<Vec<Vec<u8>>, Abort> {
        Ok(core::mem::take(&mut self.signatures))
    }
}

/// Hidden accessors for the crates built on this one (feature internals). They read and build secrets.
#[cfg(feature = "internals")]
#[doc(hidden)]
impl Prepared {
    /// A ready batch from its parts.
    pub fn from_parts(
        channel: Channel,
        loaded: Loaded,
        key_share: Secret<Vec<Fq>>,
        key_file: Vec<u8>,
        attempts: Vec<Option<Box<Attempt>>>,
    ) -> Self {
        Self { channel, loaded, key_share, key_file, attempts }
    }

    /// The channel of the batch.
    pub fn channel(&self) -> &Channel {
        &self.channel
    }

    /// The channel of the batch, to move on.
    pub fn channel_mut(&mut self) -> &mut Channel {
        &mut self.channel
    }

    /// What each request reads.
    pub fn loaded(&self) -> &Loaded {
        &self.loaded
    }

    /// The signer's additive share of s1 mod q.
    pub fn key_share(&self) -> &Secret<Vec<Fq>> {
        &self.key_share
    }

    /// The attempts by number, with None for one that is void or spent.
    pub fn attempts(&self) -> &[Option<Box<Attempt>>] {
        &self.attempts
    }

    /// The attempts, to take one out.
    pub fn attempts_mut(&mut self) -> &mut Vec<Option<Box<Attempt>>> {
        &mut self.attempts
    }
}
