//! What a key generation or a resharing leaves: a public part that all parties hold alike, and each party's share.
use crate::channel::{PAIR_KEY, same};
use crate::committee::{Committee, Identity};
use crate::error::{Abort, check};
use crate::field::{Fp, Fq};
use crate::fips::{LEN_K, LEN_L, Matrix, PK_BYTES, PublicKey};
use crate::hash::{Digest, digest, encode, hash, prf, spans, spans_as};
use crate::labels;
use crate::secret::Secret;
use crate::session::Step;
use crate::wire::{Vector, fits, read_into, write_values};

/// The values of a share mod P: the key s, its Gram values, the MAC key chi and the key's MACs.
pub const SHARE_P: usize = 5_895;
/// The values of a share mod q: s1.
pub const SHARE_Q: usize = LEN_L;

/// The public part: the committee's hash, the name of this sharing, the key with all of t, and the CRS seed.
#[derive(Clone)]
pub struct GroupKey {
    pub committee: Digest,
    pub name: Digest,
    pub key: PublicKey,
    pub crs_seed: Digest,
}

/// The hash of A times the first values of t. It shows whether a program expands A as the one that stored the key did.
fn image(key: &PublicKey) -> Digest {
    hash(labels::IMAGE, &[&write_values(&key.matrix().times(&key.t()[..LEN_L]))])
}

/// The hash of a key, which the task of a resharing names.
pub fn key_hash(key: &PublicKey) -> Digest {
    hash(labels::KEY, &[key.matrix().rho(), &write_values(key.t()), &image(key)])
}

impl GroupKey {
    /// The ML-DSA-65 public key that verifiers take.
    pub fn public_key(&self) -> &[u8; PK_BYTES] {
        self.key.bytes()
    }

    /// The name of this sharing: the digest of the session that made it.
    pub fn name(&self) -> &Digest {
        &self.name
    }

    /// The seed of the escrow matrices of later sessions on this sharing.
    pub fn crs_seed(&self) -> &Digest {
        &self.crs_seed
    }

    /// The M' by which a committee with this order number states that it holds this sharing. Old shares are erased on
    /// its signature.
    pub fn key_file(&self, order: u64) -> Vec<u8> {
        let (rho, t, mut out) = (self.key.matrix().rho(), write_values(self.key.t()), vec![0xff]);
        out.extend_from_slice(&hash(
            labels::HOLDS,
            &[&self.committee, &order.to_le_bytes(), &self.name, rho, &t],
        ));
        out
    }

    /// Whether a key file with these parts is valid at a holder of this key: its signature verifies under this key on
    /// the M' that the parts give.
    pub fn accepts_key_file(&self, committee: &Digest, order: u64, name: &Digest, signature: &[u8]) -> bool {
        let named =
            Self { committee: *committee, name: *name, key: self.key.clone(), crs_seed: self.crs_seed };
        self.key.verifies(&named.key_file(order), signature)
    }

    /// The bytes that read takes.
    pub fn write(&self) -> Vec<u8> {
        let (rho, t) = (self.key.matrix().rho(), write_values(self.key.t()));
        encode(&[&labels::NAME, &self.committee, &self.name, rho, &t, &image(&self.key), &self.crs_seed])
            .to_vec()
    }

    /// The public part of these bytes, if each part has its form and this program forms the stored image.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        let spans = spans(bytes, 7)?;
        let (rho, t) = (spans[3].of(bytes), spans[4].of(bytes));
        if !same(spans[0].of(bytes), &labels::NAME) || rho.len() != 32 || !fits(&[Vector::values_q(LEN_K)], t)
        {
            return None;
        }
        let (mut seed, mut values) = ([0; 32], Vec::new());
        seed.copy_from_slice(rho);
        read_into::<Fq>(t, &mut values);
        let key = PublicKey::new(Matrix::expand(&seed), values);
        if !same(&image(&key), spans[5].of(bytes)) {
            return None;
        }
        let (committee, name) = (digest(spans[1].of(bytes))?, digest(spans[2].of(bytes))?);
        Some(Self { committee, name, key, crs_seed: digest(spans[6].of(bytes))? })
    }
}

/// One party's share of a key. Whoever holds T of them, old ones too, holds the key.
pub struct Share {
    pub(crate) public: GroupKey,
    pub(crate) committee: Committee,
    pub(crate) index: u8,
    pub(crate) mod_p: Secret<Vec<Fp>>,
    pub(crate) mod_q: Secret<Vec<Fq>>,
    /// The pair keys by index, with zero bytes at the party's own.
    pub(crate) keys: Secret<Vec<u8>>,
}

impl Share {
    /// The public part.
    pub fn group_key(&self) -> &GroupKey {
        &self.public
    }

    /// The committee that holds the key.
    pub fn committee(&self) -> &Committee {
        &self.committee
    }

    /// The party's index in the committee.
    pub fn index(&self) -> u8 {
        self.index
    }

    /// The M' of the key file of this sharing. It is public, and it names the sharing in a consent to sign.
    pub fn key_file(&self) -> Vec<u8> {
        self.public.key_file(self.committee.order())
    }

    /// The bytes to store, which end with a hash of all that stands before it.
    pub fn write(&self) -> Secret<Vec<u8>> {
        ct::wiped!(1 << 14, {
            let (mod_p, mod_q) =
                (Secret::new(write_values(&self.mod_p)), Secret::new(write_values(&self.mod_q)));
            let public = self.public.write();
            let body = encode(&[&public, self.committee.bytes(), &[self.index], &mod_p, &mod_q, &self.keys]);
            let mut bytes = Secret::new(Vec::with_capacity(body.len() + 64));
            bytes.extend_from_slice(&body);
            bytes.extend_from_slice(&hash(labels::STORED, &[&body]));
            bytes
        })
    }

    /// The share of these bytes, for this committee, if they are whole and each part has its form. The hash is tested
    /// first, since a test of form on damaged bytes could show a bit of a secret.
    pub fn read(committee: &Committee, bytes: &[u8]) -> Option<Self> {
        ct::wiped!(1 << 18, {
            if bytes.len() < 64 {
                return None;
            }
            let body = &bytes[..bytes.len() - 64];
            if !same(&hash(labels::STORED, &[body]), &bytes[body.len()..]) {
                return None;
            }
            let forms = [Vector::values(SHARE_P), Vector::values_q(SHARE_Q)];
            let (public, keys) = (PUBLIC_BYTES, PAIR_KEY * committee.size());
            let spans =
                spans_as(body, &[public, committee.bytes().len(), 1, forms[0].len(), forms[1].len(), keys])?;
            let (public, index) = (GroupKey::read(spans[0].of(body))?, spans[2].of(body)[0]);
            let placed = same(spans[1].of(body), committee.bytes()) && public.committee == committee.hash();
            let formed = fits(&forms[..1], spans[3].of(body)) && fits(&forms[1..], spans[4].of(body));
            if !placed || !formed || index == 0 || index as usize > committee.size() {
                return None;
            }
            let (mut mod_p, mut mod_q) =
                (Secret::new(Vec::with_capacity(SHARE_P)), Secret::new(Vec::with_capacity(SHARE_Q)));
            read_into(spans[3].of(body), &mut mod_p);
            read_into(spans[4].of(body), &mut mod_q);
            let keys = Secret::new(spans[5].of(body).to_vec());
            Some(Self { public, committee: committee.clone(), index, mod_p, mod_q, keys })
        })
    }

    inner! {
        /// The pair keys among these signers by place, with room for this many places in all.
        pub(crate) fn keys_for(&self, signers: &[u8], places: usize) -> Secret<Vec<u8>> {
            let mut keys = Secret::new(vec![0; PAIR_KEY * places]);
            for place in 0..signers.len() {
                let from = PAIR_KEY * (signers[place] as usize - 1);
                keys[PAIR_KEY * place..PAIR_KEY * (place + 1)].copy_from_slice(&self.keys[from..from + PAIR_KEY]);
            }
            keys
        }
    }
}

/// The record that the last echo of the session that wrote a share has passed at this party.
#[derive(Clone)]
pub struct Mark {
    bytes: Vec<u8>,
}

/// The byte 0xfe, the M' of the key file and the index.
fn mark_bytes(key_file: &[u8], index: u8) -> Vec<u8> {
    let mut out = vec![0xfe];
    out.extend_from_slice(key_file);
    out.push(index);
    out
}

/// The bytes of a mark, and those of the tag that follows them on the disk.
const MARK: usize = 67;
const MARK_TAG: usize = 32;

/// The tag on the bytes of a mark, which only the holder of the identity forms.
fn mark_tag(identity: &Identity, bytes: &[u8]) -> Secret<[u8; MARK_TAG]> {
    Secret::new(prf(&identity.coins, labels::MARK, &[bytes]).bytes())
}

impl Mark {
    pub(crate) fn of(share: &Share) -> Self {
        Self { bytes: mark_bytes(&share.key_file(), share.index) }
    }

    /// The bytes to store, as a record apart from the share. They end in a tag under the party's identity.
    pub fn write(&self, identity: &Identity) -> Vec<u8> {
        ct::wiped!(1 << 18, {
            let mut out = self.bytes.to_vec();
            out.extend_from_slice(&mark_tag(identity, &self.bytes)[..]);
            ct::open_slice(&out);
            out
        })
    }

    /// The mark of these stored bytes, if they end in the tag of this identity.
    pub fn read(identity: &Identity, stored: &[u8]) -> Option<Self> {
        ct::wiped!(1 << 18, {
            if stored.len() == MARK + MARK_TAG
                && same(&mark_tag(identity, &stored[..MARK])[..], &stored[MARK..])
            {
                Some(Self { bytes: stored[..MARK].to_vec() })
            } else {
                None
            }
        })
    }

    /// Whether it marks the share at this index of the sharing with this key file.
    pub fn fits(&self, key_file: &[u8], index: u8) -> bool {
        same(&self.bytes, &mark_bytes(key_file, index))
    }
}

/// The record of an old party's consent to a resharing, as its application filed it.
#[derive(Clone, Debug)]
pub struct Consent {
    /// The share to move, by the M' of its sharing's key file (Share::key_file) and the party's index.
    pub sharing: Vec<u8>,
    pub index: u8,
    /// The hash of the new committee.
    pub target: Digest,
}

impl Consent {
    /// C1: the consent names this share and this target.
    pub fn names(&self, sharing: &[u8], index: u8, target: &Digest) -> Result<(), Abort> {
        let share = same(&self.sharing, sharing) && self.index == index;
        check(Abort::Task, share && same(&self.target, target))
    }
}

/// The same step, with the mark beside a share whose session has ended.
pub(crate) fn marked(step: Step<Share>) -> Step<(Share, Mark)> {
    match step {
        Step::Send(message) => Step::Send(message),
        Step::Listen => Step::Listen,
        Step::Store(bytes, message) => Step::Store(bytes, message),
        Step::Last(message) => Step::Last(message),
        Step::Done(share) => {
            let mark = Mark::of(&share);
            Step::Done((share, mark))
        }
    }
}

/// The length of an encoded public part: seven parts, each with the prefix of its length. All but t's values take
/// (8 + 2) + 4 (64 + 3) + (32 + 3) + 3 bytes.
const PUBLIC_BYTES: usize = 316 + Vector::values_q(LEN_K).len();

/// Hidden accessors for the crates built on this one (feature internals). They read and build secrets.
#[cfg(feature = "internals")]
#[doc(hidden)]
impl Share {
    /// A share from its parts.
    pub fn from_parts(
        public: GroupKey,
        committee: Committee,
        index: u8,
        mod_p: Secret<Vec<Fp>>,
        mod_q: Secret<Vec<Fq>>,
        keys: Secret<Vec<u8>>,
    ) -> Self {
        Self { public, committee, index, mod_p, mod_q, keys }
    }

    /// The share mod P.
    pub fn mod_p(&self) -> &Secret<Vec<Fp>> {
        &self.mod_p
    }

    /// The share of s1 mod q.
    pub fn mod_q(&self) -> &Secret<Vec<Fq>> {
        &self.mod_q
    }

    /// The pair keys by index, with zero bytes at the party's own.
    pub fn pair_keys(&self) -> &Secret<Vec<u8>> {
        &self.keys
    }
}
