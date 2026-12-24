//! The public values that pass between operators, parties, the coordinator and users: host keys, tasks,
//! reports, messages, committees, titles and trusted group keys.
use crate::error::Error;
use crate::fips::SIGNATURE_BYTES;
use crate::hash::{Digest, encode, hash, hash_encoded, spans};
use crate::key_share::{self, HOST_KEY};
use crate::link::same;
use crate::participant::{Filled, host_key};
use crate::secret::Secret;
use crate::task;

/// Calls a random source. It fails if the source reports failure, or if a buffer of 32 bytes or more comes
/// back all zero, as from a source that writes nothing. The bytes of a sound source pass unchanged.
pub(super) fn fill<F: Filled>(out: &mut [u8], source: impl FnOnce(&mut [u8]) -> F) -> Result<(), Error> {
    out.fill(0);
    let any = |out: &[u8]| opened!(core::hint::black_box(out.iter().fold(0, |any, byte| any | byte)) != 0);
    let filled = source(out).filled() && (out.len() < 32 || any(out));
    filled.then_some(()).ok_or(Error::SourceFailed)
}

/// Draws long-lived secrets. It tests each block of 32 bytes again as it keeps it, since a single fault could
/// leave a block zero.
fn lasting<F: Filled>(
    mut seed: Secret<Vec<u8>>,
    source: impl FnOnce(&mut [u8]) -> F,
) -> Result<Secret<Vec<u8>>, Error> {
    let asked = &mut seed[..];
    clearing!(fill(asked, source))?;
    let zero = clearing!(seed.chunks(32).fold(false, |zero, block| zero | same(block, &[0; 32])));
    (!zero).then_some(seed).ok_or(Error::SourceFailed)
}

/// The long-lived secrets of a party's host: the seed of its host key, then the hedge of its random source.
/// The party draws them itself and guards them as it guards its disk. The seed serves only the making of
/// pairwise keys. If they leak, the host counts as corrupt on all committees. If the seed is lost or
/// replaced, its stored shares still sign, and take part in no resharing.
pub struct HostSeed(Secret<Vec<u8>>);

impl HostSeed {
    /// Draws 128 bytes in one call of a random source: the seed, then the hedge.
    pub fn generate<F: Filled>(source: impl FnOnce(&mut [u8]) -> F) -> Result<Self, Error> {
        lasting(Secret::new(vec![0; 128]), source).map(Self)
    }

    /// The public host key, for the committee.
    pub fn host_key(&self) -> HostKey {
        HostKey(host_key(self.0.first_chunk().expect("the seed comes first")))
    }

    pub(super) fn bytes(&self) -> &[u8] {
        &self.0
    }
}

/// Calls that only hosts and operators make, before a `Signer` exists. They are kept apart from the calls of
/// the same names that the proofs read.
mod before {
    use super::*;

    impl Committee {
        /// The committee in which any `t` parties sign, with `t` at least 3 and parameter set 32, the only
        /// one. With f = (t - 1)/2 rounded down, any f + 1 parties can recover each key that the committee
        /// holds or held. The first key gets party 1, the second party 2, and so on. The label tells
        /// committees apart. Its first 8 bytes, low byte first, are the order number, which must
        /// lie above that of each committee that was ever approved for the key. The title names the key's use
        /// for its whole life, and is zero for none. A committee holds one key.
        pub fn new(
            t: u8,
            params: u8,
            keys: &[HostKey],
            label: &[u8; 32],
            title: &Title,
        ) -> Result<Self, Error> {
            let n = u8::try_from(keys.len()).ok().filter(|_| keys.iter().all(|key| key.0.len() == HOST_KEY));
            let keys = keys.iter().flat_map(|key| key.0.iter().copied());
            let head = [t, n.ok_or(Error::BadCommittee)?, params.wrapping_add(key_share::MARK)];
            Self::from_bytes(&head.into_iter().chain(keys).chain(*label).chain(title.0).collect::<Vec<_>>())
        }
    }
}

/// What a signing session signs: a `Message` or a `Holding`. No other type can implement it, since the module
/// does not export `Bytes`.
pub trait Signed: Bytes {}
impl Signed for Message {}
impl Signed for Holding {}

pub trait Bytes {
    fn bytes(&self) -> &[u8];
}

/// Defines a type that wraps public bytes.
macro_rules! bytes {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name(pub(super) Vec<u8>);

        impl $name {
            /// The wrapped bytes.
            pub fn as_bytes(&self) -> &[u8] {
                &self.0
            }
        }

        impl Bytes for $name {
            fn bytes(&self) -> &[u8] {
                &self.0
            }
        }
    };
    ($(#[$doc:meta])* $name:ident, received) => {
        bytes!($(#[$doc])* $name);

        impl $name {
            /// Takes bytes as they arrived. The call that consumes them tests them.
            pub fn received(bytes: Vec<u8>) -> Self {
                Self(bytes)
            }
        }
    };
}

bytes! {
    /// A party's public ML-KEM-1024 host key. `Committee::new` tests it.
    HostKey, received
}
bytes! {
    /// What the coordinator sends each party to open a run.
    Task, received
}
bytes! {
    /// What the coordinator sends each party of a batch to open a signing session.
    Opening, received
}
bytes! {
    /// What a party tells users once a key is stored. One report alone is no ground to trust a key. Send only
    /// the report that the party gave for this run, or an older key can pass for the new one.
    Report, received
}
bytes! {
    /// A message in the form that is approved and signed: M' of FIPS 204, with its context string.
    Message
}
bytes! {
    /// The M' of a key's certificate. It is not a `Message`, so no approval of a message can cover it.
    Holding
}
bytes! {
    /// A stock ML-DSA-65 public key of 1,952 bytes.
    PublicKey
}
bytes! {
    /// A stock ML-DSA-65 signature of 3,309 bytes.
    Signature, received
}

/// What a task asks a party to start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Asks {
    /// A key generation on the whole committee.
    KeyGeneration,
    /// A batch of this many attempts on these parties, under the stored share of this name.
    Batch {
        /// The name of the stored share.
        key_share: [u8; 64],
        /// The indices of the parties of the batch.
        parties: Vec<u8>,
        /// The number of attempts.
        attempts: u8,
    },
    /// A resharing of the stored share of this name from these old parties to the committee of this hash.
    Resharing {
        /// The name of the stored share to reshare.
        key_share: [u8; 64],
        /// The indices of the old parties that reshare.
        parties: Vec<u8>,
        /// The hash of the new committee.
        committee: [u8; 64],
    },
}

impl Task {
    /// What the task asks, so that a host can decide before it spends work, or None if the bytes are no task.
    /// The coordinator picks the stored share's name, so do not select a key file by it: the coordinator
    /// could then get a message signed under another key. A packed batch also asks for a batch, and `packing`
    /// tells it apart.
    pub fn asks(&self) -> Option<Asks> {
        let task = task::Task::read(&self.0)?;
        Some(match (task.key_share, task.new) {
            (None, _) => Asks::KeyGeneration,
            (Some(key_share), None) => {
                Asks::Batch { key_share, parties: task.parties, attempts: task.attempts }
            }
            (Some(key_share), Some(committee)) => {
                Asks::Resharing { key_share, parties: task.parties, committee }
            }
        })
    }

    /// For a packed batch, the packing factor k and the number w of signers, who are the w parties of least
    /// index in its set. A host can thus see whether it signs or helps, or refuse packed batches, before it
    /// spends work. None for another kind of task, and for bytes that are no task.
    pub fn packing(&self) -> Option<[u8; 2]> {
        let task = task::Task::read(&self.0)?;
        if task.kind == task::Kind::Packed { Some([task.k, task.w]) } else { None }
    }
}

impl Report {
    /// The length in bytes of the report on a new key.
    pub const LENGTH: usize = 4_602;
    /// The name of the stored share that the report describes, or None if the bytes are no report. It does
    /// not bind the key.
    pub fn name(&self) -> Option<[u8; 64]> {
        key_share::key_share_name(&self.0)
    }

    /// The fingerprint of the key that this report gives on this committee. The name alone does not bind the
    /// key.
    pub fn fingerprint(&self, committee: &Committee) -> [u8; 64] {
        hash("certified key file", &[committee.as_bytes(), &self.0])
    }
}

impl HostKey {
    /// A hash of the key, which operators compare with the one that its party gave.
    pub fn fingerprint(&self) -> [u8; 64] {
        hash("fingerprint", &[&self.0])
    }
}

impl Message {
    /// The message that a stock verifier checks under this context string, which is often empty. Fails if the
    /// context is longer than 255 bytes.
    pub fn new(context: &[u8], message: &[u8]) -> Result<Self, Error> {
        if context.len() > 255 {
            return Err(Error::ContextTooLong);
        }
        let mut formed = Vec::with_capacity(2 + context.len() + message.len());
        formed.extend_from_slice(&[0, context.len() as u8]);
        formed.extend_from_slice(context);
        formed.extend_from_slice(message);
        Ok(Self(formed))
    }
}

impl PublicKey {
    /// The key as a SubjectPublicKeyInfo in DER (RFC 9881), which OpenSSL and other stock tools read.
    pub fn to_der(&self) -> Vec<u8> {
        let head = [
            0x30, 0x82, 0x07, 0xb2, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03,
            0x12,
        ];
        [&head[..], &[0x03, 0x82, 0x07, 0xa1, 0x00], &self.0].concat()
    }
}

/// What a key is for, as 64 bytes that each committee of the key holds. Each party gives the title that it
/// means, and takes none from a request, a file or the coordinator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Title([u8; 64]);

impl Title {
    /// The title of these words, which name the key's group, purpose and number. None unless they have 1 to
    /// 255 bytes.
    pub fn of(text: &[u8]) -> Option<Self> {
        (1..=255).contains(&text.len()).then(|| Self(hash("title", &[text])))
    }

    /// A title that the application forms itself.
    pub fn from_bytes(bytes: [u8; 64]) -> Self {
        Self(bytes)
    }

    /// The 64 bytes of the title.
    pub fn as_bytes(&self) -> &[u8; 64] {
        &self.0
    }
}

/// The threshold t, the parameter set, the parties' host keys, a label and a title. Operators give all
/// parties, the coordinator and users the same committee, and each checks t, the parameter set, n and the
/// keys against what was agreed, since whoever writes the committee chooses who holds the key. No call here
/// can check from whom operators and users take it.
#[derive(Clone, Debug)]
pub struct Committee(pub(super) key_share::Committee);

impl Committee {
    /// The committee that `as_bytes` gave. It also tests each party's host key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let committee = key_share::Committee::read(bytes).ok_or(Error::BadCommittee)?;
        for below in 0..committee.n() as u8 {
            crate::key::host(&committee, below + 1)?;
        }
        Ok(Self(committee))
    }

    /// The encoded committee, as `from_bytes` reads it.
    pub fn as_bytes(&self) -> &[u8] {
        self.0.bytes()
    }

    /// The hash that tasks and reports name. Operators compare it to see that they hold the same committee.
    pub fn hash(&self) -> [u8; 64] {
        self.0.hash()
    }

    /// The same hash of bytes that are not yet parsed, so that a host can refuse a wrong file first.
    pub fn hash_of(bytes: &[u8]) -> [u8; 64] {
        clearing!(hash("cohort", &[bytes]))
    }

    /// t, the number of parties that sign.
    pub fn threshold(&self) -> u8 {
        self.0.t() as u8
    }

    /// f, the largest number of corrupt parties that the committee tolerates. Any f + 1 stored shares of the
    /// committee give the key without a run.
    pub fn bound(&self) -> u8 {
        self.0.f() as u8
    }

    /// n, the number of parties.
    pub fn parties(&self) -> u8 {
        self.0.n() as u8
    }

    /// The parameter set, 32, whose constants fix the key's distributions.
    pub fn params(&self) -> u8 {
        self.0.params() as u8
    }

    /// The label, which starts with the order number.
    pub fn label(&self) -> &[u8; 32] {
        self.0.label()
    }

    /// The title, which every committee of one key holds alike.
    pub fn title(&self) -> Title {
        Title(*self.0.title())
    }

    pub(super) fn bears(&self, title: &Title) -> Result<(), Error> {
        if self.title() == *title { Ok(()) } else { Err(Error::NotMeant) }
    }

    /// Fails unless a key of this committee may move to the new one: both have the same title, the new one has
    /// the higher order number, and no host key stands in both.
    pub(super) fn may_reshare_to(&self, new: &Committee) -> Result<(), Error> {
        if self.0.precedes(&new.0) && self.0.apart(&new.0) { Ok(()) } else { Err(Error::BadResharing) }
    }

    /// The host keys in party order.
    pub fn keys(&self) -> impl Iterator<Item = HostKey> {
        (1..=self.parties()).map(|party| HostKey(self.0.key(party).to_vec()))
    }

    /// The index of the party with this host key, from 1.
    pub fn party(&self, key: &HostKey) -> Option<u8> {
        self.0.party(&key.0)
    }
}

/// A report that reads on a committee. Anyone can form one, so it shows nothing of the key, and no approval
/// accepts it. A coordinator opens runs on it, the first of them for the key's certificate.
#[derive(Clone, Debug)]
pub struct Reported {
    pub(super) committee: Committee,
    pub(super) report: Vec<u8>,
    name: Digest,
    holding: Holding,
}

/// A report holds the hash of its committee, so equal reports stand on one committee.
impl PartialEq for Reported {
    fn eq(&self, other: &Self) -> bool {
        self.report == other.report
    }
}

/// Whether this party sent this report.
fn sent(reports: &[(u8, Report)], party: u8, report: &Report) -> bool {
    for k in 0..reports.len() {
        if reports[k].0 == party && reports[k].1 == *report {
            return true;
        }
    }
    false
}

/// The number of parties of the committee that sent this report.
fn senders(committee: &Committee, reports: &[(u8, Report)], report: &Report) -> usize {
    let mut count = 0;
    for below in 0..committee.parties() {
        if sent(reports, below + 1, report) {
            count += 1;
        }
    }
    count
}

impl Reported {
    /// None if the bytes are no report that holds this committee's hash.
    pub fn on(committee: &Committee, report: &Report) -> Option<Self> {
        let read = key_share::Report::on(&committee.0, &report.0)?;
        let holding = Holding(key_share::holding(&report.0));
        Some(Self { committee: committee.clone(), report: report.0.clone(), name: read.name, holding })
    }

    /// Fails unless committee hash, key hash and title equal the three values that the caller kept.
    pub fn is(&self, kept: &Kept) -> Result<(), Error> {
        let tr = key_share::Report::on(&self.committee.0, &self.report).ok_or(Error::BadKeyFile)?.key.tr();
        if *kept == Kept::new(self.committee.hash(), tr, self.committee.title()) {
            Ok(())
        } else {
            Err(Error::NotMeant)
        }
    }

    /// The report that t distinct parties of the committee sent alike, each given with the party that sent
    /// it. The caller answers for that party, as at `GroupKey::trust`, and t corrupt parties can name any
    /// key.
    pub fn agreed(committee: &Committee, reports: &[(u8, Report)]) -> Result<Self, Error> {
        for k in 0..reports.len() {
            if senders(committee, reports, &reports[k].1) >= committee.0.t() {
                if let Some(agreed) = Self::on(committee, &reports[k].1) {
                    return Ok(agreed);
                }
            }
        }
        Err(Error::ReportsDisagree)
    }

    /// What the key's certificate signs, for a signing session among parties that have vouched.
    pub fn holding(&self) -> &Holding {
        &self.holding
    }

    /// The name of the key's stored share. It does not bind the key, so compare fingerprints.
    pub fn name(&self) -> &[u8; 64] {
        &self.name
    }

    /// The committee on which the report reads.
    pub fn committee(&self) -> &Committee {
        &self.committee
    }

    /// The bytes that came in, which do not show that a party's run reported them.
    pub fn report(&self) -> Report {
        Report(self.report.clone())
    }

    /// A hash of the committee and the report, for people to compare over a channel that they trust. A stored
    /// share has many valid certificates, so the hash of a key file leaves its certificate out.
    pub fn fingerprint(&self) -> [u8; 64] {
        hash("certified key file", &[self.committee.as_bytes(), &self.report])
    }

    /// The hash tr of the key that the report claims. It serves vouching on a key that its giver does not yet
    /// trust, and tests nothing. An approver who keeps it as a trusted key's hash lets the giver of the
    /// report pick the stored share.
    pub fn claimed_hash(&self) -> [u8; 64] {
        key_share::Report::on(&self.committee.0, &self.report).expect("the type holds a report").key.tr()
    }
}

/// A key with a signature under it on its whole report. Only `trust` and `reshared` count the reports of
/// parties.
#[derive(Clone, Debug)]
pub struct GroupKey {
    reported: Reported,
    public: PublicKey,
    hash: Digest,
    pub(super) certificate: Signature,
}

impl From<GroupKey> for Reported {
    fn from(key: GroupKey) -> Self {
        key.reported
    }
}

impl core::ops::Deref for GroupKey {
    type Target = Reported;

    fn deref(&self) -> &Reported {
        &self.reported
    }
}

impl GroupKey {
    /// The key that t distinct parties of the operators' committee reported alike. Each report comes with the
    /// party that sent it. The caller answers for that party: the channel must prove it and must not pass
    /// through the coordinator, which could otherwise choose the key. The certificate may come from anyone.
    /// Without it, t corrupt parties could report another committee's key as theirs. A report's name is tied
    /// to no key, so they can still report another stored share's name on a key of their own. A key that a
    /// resharing was to give needs `reshared`, or the committee's own key passes for it. Fails unless the
    /// committee has the title that the caller means.
    pub fn trust(
        committee: &Committee,
        reports: &[(u8, Report)],
        certificate: &Signature,
        title: &Title,
    ) -> Result<Self, Error> {
        committee.bears(title)?;
        let agreed = Reported::agreed(committee, reports)?;
        key_share::public_key(&agreed.report, committee.as_bytes()).ok_or(Error::ReportsDisagree)?;
        Self::certified(agreed, &certificate.0)
    }

    /// The key that a resharing gave to a new committee, from the reports of t distinct parties of that
    /// committee, each with the party that sent it, and the certificate of the new stored share. The user
    /// must already trust the old key file, and the reports must name it with the same key. The duty of
    /// `trust` on channels holds, since a key's holders can certify it for any committee. It compares no
    /// labels. Fails unless both committees have the title that the caller means.
    pub fn reshared(
        committee: &Committee,
        reports: &[(u8, Report)],
        certificate: &Signature,
        trusted: &GroupKey,
        title: &Title,
    ) -> Result<Self, Error> {
        committee.bears(title)?;
        trusted.committee.bears(title)?;
        let agreed = Reported::agreed(committee, reports)?;
        key_share::reshared_key(&agreed.report, committee.as_bytes(), &trusted.report)
            .ok_or(Error::ReportsDisagree)?;
        Self::certified(agreed, &certificate.0)
    }

    /// The key of a report, if the certificate verifies under it. Every `GroupKey` is made here.
    fn certified(reported: Reported, certificate: &[u8]) -> Result<Self, Error> {
        let key =
            key_share::Report::on(&reported.committee.0, &reported.report).ok_or(Error::BadKeyFile)?.key;
        if !key.verifies(&reported.holding.0, certificate) {
            return Err(Error::CertificateFalse);
        }
        let (public, hash) = (PublicKey(key.bytes().to_vec()), key.tr());
        Ok(Self { reported, public, hash, certificate: Signature(certificate.to_vec()) })
    }

    /// The same key rebuilt from its bytes, if the certificate still verifies. Each approval starts from this
    /// value.
    pub(super) fn again(&self) -> Result<Self, Error> {
        Self::certified(
            Reported::on(&self.committee, &self.report()).ok_or(Error::BadKeyFile)?,
            &self.certificate.0,
        )
    }

    /// The bytes to store or to pass on. They hold no secret, and whoever can change them can change the key.
    pub fn to_stored(&self) -> Vec<u8> {
        encode(&[self.committee.as_bytes(), &self.report, &self.certificate.0]).to_vec()
    }

    /// The key of bytes that `to_stored` gave, also for a reshared key. It counts no reports and compares no
    /// key or title, so it serves only the caller's own file: whoever can change that file can change the
    /// key. Each approval tests the values that its giver kept.
    pub fn from_stored(stored: &[u8]) -> Result<Self, Error> {
        let parts = spans(stored, 3).ok_or(Error::BadKeyFile)?;
        let committee = Committee::from_bytes(parts[0].of(stored)).ok().ok_or(Error::BadKeyFile)?;
        let reported =
            Reported::on(&committee, &Report(parts[1].of(stored).to_vec())).ok_or(Error::BadKeyFile)?;
        Self::certified(reported, parts[2].of(stored))
    }

    /// The fingerprint of stored bytes that are not yet parsed, so that a host can refuse a wrong file first.
    /// The certificate ends them, after the 3 bytes of its length, and is left out. A shorter file, such as a
    /// copied seed, is hashed whole.
    pub fn fingerprint_of(stored: &[u8]) -> [u8; 64] {
        let before = stored.len().checked_sub(3 + SIGNATURE_BYTES).unwrap_or(stored.len());
        clearing!(hash_encoded("certified key file", &stored[..before]))
    }

    /// The ML-DSA-65 public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// The hash tr of the public key, which no resharing changes. An approver keeps it from its first trust
    /// in the key.
    pub fn key_hash(&self) -> &[u8; 64] {
        &self.hash
    }

    /// Fails unless the committees fit a resharing and the word is the one for this key and these committees.
    pub(super) fn may_move(&self, new: &Committee, word: &[u8; 64]) -> Result<(), Error> {
        self.committee.may_reshare_to(new)?;
        let own = resharing_word(&self.committee.title(), &self.committee.hash(), &new.hash(), &self.hash);
        if *word == own { Ok(()) } else { Err(Error::WordDiffers) }
    }
}

/// What an approver keeps of the key that it means, from its first trust: the hash of the committee, the
/// key's tr and the title. An approver that is misled in its first trust, or takes a value from the file in
/// hand, lets another party pick the stored share.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kept(pub(super) [Digest; 3]);

impl Kept {
    /// Takes any three values, so it does not stop a caller that takes one from the file in hand. With tr
    /// from the file, the file's giver picks the key, and with the committee's hash from it, the giver picks
    /// the committee, among the party's stored shares.
    pub fn new(committee: [u8; 64], tr: [u8; 64], title: Title) -> Self {
        Self([committee, tr, title.0])
    }
}

/// What all operators compare before a resharing: a hash of the title, the hashes of the old and the new
/// committee, and the key's tr. Each gives the four values that it means and has kept. Values from the file
/// in hand let another party pick the stored share.
pub fn resharing_word(title: &Title, old: &[u8; 64], new: &[u8; 64], tr: &[u8; 64]) -> [u8; 64] {
    hash("word", &[&title.0, old, new, tr])
}

/// The first and second salt of a batch: the hashes of the halves of 128 bytes from one call of the source.
/// A host can be party and coordinator at once, so the bytes themselves are wiped and never sent.
pub(super) fn salts<F: Filled>(source: impl FnOnce(&mut [u8]) -> F) -> Result<[Digest; 2], Error> {
    let mut new = Secret::new(vec![0; 128]);
    clearing!(fill(&mut new, source).map(|()| [hash("salt", &[&new[..64]]), hash("salt", &[&new[64..]])]))
}
