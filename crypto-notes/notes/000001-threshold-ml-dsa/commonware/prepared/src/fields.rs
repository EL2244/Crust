//! The side half of a vote: the field of Varve.
//!
//! A field names its view, since the call that assembles votes is not told the subject. It signs no
//! block, so this scheme is only ever the side half of a pair.

use crate::votes::{self, At, Reads, Record, Refusal, SET, Side, max_fields};
pub use crate::votes::{Certificate, Prepared, Value};
use bytes::{BufMut, Bytes};
use chain_seeded::Half;
use commonware_codec::{Buf, EncodeSize, Error, FixedSize, Read, ReadExt, Write};
use commonware_consensus::{
    simplex::types::Subject,
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    Digest, PublicKey,
    certificate::{
        AssemblyError, Attestation, Membership, Scheme, Verification, Verifier, verify_then_assemble,
    },
};
use commonware_parallel::Strategy;
use commonware_utils::{N3f1, Participant, iter::NonEmpty, ordered::Set, sync::Mutex};
use core::fmt::{Debug, Formatter, Result as FmtResult};
use rand_core::CryptoRng;
use std::sync::Arc;
use varve::{
    Voter,
    field::packed_len,
    setup::{MAX_PARTIES, TAIL},
    wire::KEY,
};
use zeroize::Zeroizing;

/// What side halves that passed have opened: for each round the seed, and the tail if the view is
/// keyed. Clones share the record.
#[derive(Clone, Default)]
pub struct Opened(Arc<Mutex<Record>>);

const fn at(round: Round) -> At {
    (round.epoch().get(), round.view().get())
}

impl Opened {
    /// The seed and the tail of a recent round.
    pub fn get(&self, round: Round) -> Option<Value> {
        self.0.lock().held.get(&at(round)).cloned()
    }

    pub(crate) fn put(&self, round: Round, seed: [u8; 32], tail: &Bytes) {
        self.0.lock().put(at(round), (seed, tail.clone()));
    }

    /// A block of this round is final. Later blocks may need each seed from here on.
    pub(crate) fn settle(&self, round: Round) {
        self.0.lock().floor = at(round);
    }

    /// A block on a parent of this round was tested or built.
    pub(crate) fn pin(&self, round: Round, built: bool) {
        let record = &mut *self.0.lock();
        *if built { &mut record.built } else { &mut record.tested } = at(round);
    }
}

/// The side half of one epoch.
#[derive(Clone)]
pub struct Fields<P: PublicKey, const H: usize> {
    side: Side,
    participants: Set<P>,
    me: Option<Membership>,
    voter: Option<Arc<Voter>>,
    opened: Opened,
}

impl<P: PublicKey, const H: usize> Fields<P, H> {
    /// The half of an epoch with no table. Member j of the table is participant j - 1.
    pub fn empty(epoch: Epoch, participants: Set<P>, me: Option<Membership>) -> Self {
        let side = Side { epoch: epoch.get(), members: participants.len(), reads: Reads::Nothing };
        Self { side, participants, me, voter: None, opened: Opened::default() }
    }

    /// The half of an epoch with this table. A member votes only if its `voter` fits the first row. It gives
    /// `None` if the table is for another size of committee, or if fields do not fit.
    pub fn new(
        epoch: Epoch,
        participants: Set<P>,
        me: Option<Membership>,
        prepared: Arc<Prepared>,
        voter: Option<Voter>,
        opened: Opened,
    ) -> Option<Self> {
        if !prepared.serves(participants.len(), H) {
            return None;
        }
        let voter =
            voter.filter(|voter| me.is_some_and(|me| prepared.fits(me.index().get() as u16 + 1, voter)));
        let me = me.map(|me| if voter.is_some() { me } else { Membership::Member(me.index()) });
        let side = Side { epoch: epoch.get(), members: participants.len(), reads: Reads::table(prepared) };
        Some(Self { side, participants, me, voter: voter.map(Arc::new), opened })
    }

    /// The half for certificates that are stored and served after finality. It passes each side
    /// certificate, so that no table is needed to follow the chain. It must not be given to a
    /// consensus engine, and seeds must not be read from what it passed.
    pub fn unchecked(epoch: Epoch, participants: Set<P>) -> Self {
        let mut half = Self::empty(epoch, participants, None);
        half.side.reads = Reads::Unchecked;
        half
    }

    fn passes(&self, round: Round, vote: &Attestation<Self>) -> bool {
        let (epoch, view) = at(round);
        vote.signature.get().is_some_and(|field| self.side.passes(epoch, view, vote.signer.get(), &field.0))
    }
}

impl<P: PublicKey, const H: usize> Debug for Fields<P, H> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Fields({}, {:?})", self.side.epoch, self.me)
    }
}

const fn round_of<D: Digest>(subject: &Subject<'_, D>) -> Round {
    match subject {
        Subject::Nullify { round } => *round,
        Subject::Notarize { proposal } | Subject::Finalize { proposal } => proposal.round,
    }
}

/// The view in eight bytes, then the keys, then zeros.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Field<const H: usize>(Bytes);

impl<const H: usize> Field<H> {
    /// The field with these keys, if they fit.
    pub fn new(view: u64, keys: &[u8]) -> Option<Self> {
        Some(Self::wiped(votes::field(Self::SIZE, view, keys)?))
    }

    /// A field that is formed here is wiped when it is dropped, since the other half of a pair may refuse to sign.
    fn wiped(field: Vec<u8>) -> Self {
        Self(Bytes::from_owner(Zeroizing::new(field)))
    }

    /// The view.
    pub fn view(&self) -> u64 {
        votes::view_of(&self.0)
    }

    /// The first `len` bytes after the view, if zeros follow.
    pub fn keys(&self, len: usize) -> Option<&[u8]> {
        votes::ends_at(&self.0, len).then(|| &self.0[8..8 + len])
    }
}

impl<const H: usize> FixedSize for Field<H> {
    const SIZE: usize = 8 + SET + KEY * H;
}

impl<const H: usize> Write for Field<H> {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }
}

impl<const H: usize> Read for Field<H> {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        if buf.remaining() < Self::SIZE {
            return Err(Error::EndOfBuffer);
        }
        Ok(Self(buf.copy_to_bytes(Self::SIZE)))
    }
}

impl Write for Certificate {
    fn write(&self, buf: &mut impl BufMut) {
        self.seed.write(buf);
        self.tail.write(buf);
        self.voters.write(buf);
        self.fields.write(buf);
    }
}

impl EncodeSize for Certificate {
    fn encode_size(&self) -> usize {
        self.seed.encode_size() + self.tail.encode_size() + SET + self.fields.encode_size()
    }
}

impl Read for Certificate {
    /// The most members of the committee.
    type Cfg = usize;

    fn read_cfg(buf: &mut impl Buf, most: &usize) -> Result<Self, Error> {
        Ok(Self {
            seed: Option::read(buf)?,
            tail: Bytes::read_cfg(buf, &(..=packed_len(TAIL)).into())?,
            voters: <[u8; SET]>::read(buf)?,
            fields: Bytes::read_cfg(buf, &(..=max_fields(*most)).into())?,
        })
    }
}

impl<P: PublicKey, const H: usize> Half for Fields<P, H> {
    fn subject<D: Digest>(subject: Subject<'_, D>) -> Subject<'_, D> {
        subject
    }
}

impl<P: PublicKey, const H: usize> Verifier for Fields<P, H> {
    type Subject<'a, D: Digest> = Subject<'a, D>;
    type Faults = N3f1;
    type PublicKey = P;
    type Certificate = Certificate;

    fn verify_certificate<R: CryptoRng, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        certificate: &Certificate,
        _: &impl Strategy,
    ) -> bool {
        let round = round_of(&subject);
        let Some(opened) = self.side.verify(at(round).0, at(round).1, certificate) else { return false };
        if let Some((seed, tail)) = opened {
            self.opened.put(round, seed, &tail);
        }
        true
    }

    fn is_batchable() -> bool {
        false
    }

    fn max_certificate_size(participants: u32) -> usize {
        33 + 2 + packed_len(TAIL) + SET + 3 + max_fields((participants as usize).min(MAX_PARTIES))
    }

    fn certificate_codec_config(&self) -> usize {
        self.participants.len().min(MAX_PARTIES)
    }

    fn certificate_codec_config_unbounded() -> usize {
        MAX_PARTIES
    }
}

impl<P: PublicKey, const H: usize> Scheme for Fields<P, H> {
    type Signature = Field<H>;

    fn me(&self) -> Option<Membership> {
        self.me
    }

    fn participants(&self) -> &Set<P> {
        &self.participants
    }

    /// A missing party finds f + 1 keys that fit whenever at most f parties were corrupt. If it does
    /// not, its field is empty and peers refuse the vote.
    fn sign<D: Digest>(&self, subject: Subject<'_, D>) -> Option<Attestation<Self>> {
        let signer = self.me?.signer()?;
        let (epoch, view) = at(round_of(&subject));
        let field = self.side.sign(Field::<H>::SIZE, &self.voter, epoch, view)?;
        Some(Attestation { signer, signature: Field::wiped(field).into() })
    }

    fn verify_attestation<R: CryptoRng, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        vote: &Attestation<Self>,
        _: &impl Strategy,
    ) -> bool {
        self.passes(round_of(&subject), vote)
    }

    fn verify_attestations<R, D, I>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        votes: I,
        _: &impl Strategy,
    ) -> Verification<Self>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: Send,
    {
        let round = round_of(&subject);
        let (verified, failed): (Vec<_>, Vec<_>) =
            votes.into_iter().partition(|vote| self.passes(round, vote));
        let mut invalid: Vec<_> = failed.iter().map(|vote| vote.signer).collect();
        invalid.sort();
        invalid.dedup();
        Verification::new(verified, invalid)
    }

    fn optimistic_assemble<'a, R, D, I, J>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        pending: I,
        verified: J,
        strategy: &impl Strategy,
    ) -> Result<Certificate, Verification<Self>>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: ExactSizeIterator + Send,
        J: IntoIterator<Item = &'a Attestation<Self>>,
        J::IntoIter: Send,
    {
        verify_then_assemble::<Self, _, D, _, _>(self, rng, subject, pending, verified, strategy)
    }

    /// It takes the voters that the list takes.
    fn assemble<I>(&self, votes: NonEmpty<I>, _: &impl Strategy) -> Result<Certificate, AssemblyError>
    where
        I: Iterator<Item = Attestation<Self>> + Send,
    {
        let read =
            |vote: Attestation<Self>| (vote.signer.get(), vote.signature.get().map(|field| field.0.clone()));
        let votes: Vec<_> = votes.into_iter().map(read).collect();
        let (certificate, view) = self.side.assemble(&votes).map_err(|refusal| match refusal {
            Refusal::Malformed(signer) => AssemblyError::MalformedSignature(Participant::new(signer)),
            Refusal::Unknown(signer) => AssemblyError::UnknownSigner(Participant::new(signer)),
            Refusal::Twice(signer) => AssemblyError::DuplicateSigner(Participant::new(signer)),
            Refusal::Few(quorum, votes) => AssemblyError::InsufficientAttestations(quorum, votes),
            Refusal::Failed => AssemblyError::RecoveryFailed,
        })?;
        if let Some(seed) = certificate.seed {
            self.opened.put(
                Round::new(Epoch::new(self.side.epoch), View::new(view)),
                seed,
                &certificate.tail,
            );
        }
        Ok(certificate)
    }

    fn is_attributable() -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::votes::MOST;

    #[test]
    fn the_seeds_of_possible_parents_stay() {
        let (opened, round) = (Opened::default(), |view| Round::new(Epoch::new(1), View::new(view)));
        opened.settle(round(300));
        opened.pin(round(305), true);
        opened.pin(round(307), false);
        (1..400 + MOST as u64).for_each(|view| opened.put(round(view), [0; 32], &Bytes::new()));
        let held = |view| opened.get(round(view)).is_some();
        assert!(held(300) && held(305) && held(307) && held(399 + MOST as u64));
        assert!(!held(299) && !held(301) && !held(306));
    }
}

#[cfg(all(test, feature = "mocks", target_os = "linux"))]
mod wiping {
    use super::*;
    use crate::{leftovers::left, mocks};
    use commonware_cryptography::{Signer, ed25519::PrivateKey, sha256::Digest as Sha256};
    use std::{fs::File, hint::black_box, os::unix::fs::FileExt};
    use varve::{Plan, table::pair};

    /// The table of four members, of which the last has not dealt, and their voters.
    fn voters(count: usize) -> (Prepared, Vec<Voter>) {
        let (prepared, identities, joins) = mocks::table(4, Plan { count, ..Plan::plain(2) }, &[4], 1);
        let voter = |(j, me)| mocks::voter(&prepared, &joins, j, me).unwrap();
        let voters = (1..).zip(&identities).map(voter).collect();
        (prepared, voters)
    }

    /// Whether f, on a thread of its own, frees a small block with these values. The allocator hands such blocks
    /// out again, and has written over their first 16 bytes. It may also join or split them, so there are eight tries.
    fn frees(values: &[u16], f: impl Fn() + Sync) -> bool {
        let sought: Vec<u8> = values.iter().flat_map(|value| value.to_le_bytes()).collect();
        let read = || {
            let (memory, mut bytes) = (File::open("/proc/self/mem").unwrap(), [0; 1032]);
            let (mut taken, mut found) = (Vec::with_capacity(8 * 64), false);
            f();
            for size in (1..=64).flat_map(|size| [16 * size + 8; 8]) {
                let block = Vec::<u8>::with_capacity(size);
                memory.read_exact_at(&mut bytes[..size], block.as_ptr() as u64).unwrap();
                found |= bytes[..size].windows(sought.len()).any(|bytes| bytes == sought);
                taken.push(block);
            }
            found
        };
        (0..8).any(|_| std::thread::scope(|scope| scope.spawn(read).join().unwrap()))
    }

    #[test]
    fn the_check_of_the_own_field_wipes_its_frames() {
        let (prepared, voters) = voters(0);
        for (j, voter) in (1..).zip(&voters) {
            let left = left(|| {
                // Below this room the first frames are read too.
                let room = [0u8; 4096];
                black_box(&room);
                assert!(black_box(&(|| prepared.fits(j, voter)) as &dyn Fn() -> bool)());
                black_box(&room);
            });
            assert!(left.wiped() && left.bytes < 256, "{left:?}");
        }
    }

    #[test]
    fn a_field_that_does_not_leave_is_wiped() {
        let (prepared, voters) = voters(0);
        let (prepared, epoch) = (Arc::new(prepared), Epoch::new(1));
        let members: Vec<_> = (0..4).map(|seed| PrivateKey::from_seed(seed).public_key()).collect();
        let subject = || Subject::Nullify::<Sha256> { round: Round::new(epoch, View::new(1)) };
        for (index, voter) in (0..).zip(voters) {
            let keys =
                voter.field(&prepared.setup, &prepared.table.head, &prepared.table.rows[0], 1).unwrap();
            let keys = Zeroizing::new(keys);
            let sought = [16, 18, 20, 22].map(|at| u16::from_le_bytes([keys[at], keys[at + 1]]));
            let (set, me) =
                (members.clone().try_into().unwrap(), Membership::Signer(Participant::new(index)));
            let half =
                Fields::<_, 2>::new(epoch, set, Some(me), prepared.clone(), Some(voter), Opened::default());
            let half = half.unwrap();
            assert!(!frees(&sought, || drop(black_box(half.sign(subject()).unwrap()))), "{index}");
            assert!(frees(&sought, || drop(black_box(keys.to_vec()))), "the control is seen");
        }
    }

    #[test]
    fn the_check_of_the_own_field_wipes_the_point_that_it_forms() {
        for count in [0, 1] {
            let (prepared, voters) = voters(count);
            let (setup, head, row) = (&prepared.setup, &prepared.table.head, &prepared.table.rows[0]);
            for (j, voter) in (1..).zip(&voters) {
                let field = voter.field(setup, head, row, 1).unwrap();
                let point = Zeroizing::new(row.check(setup, head, 1, j, &field).unwrap());
                let m = point.len();
                // A dealer's mask lies behind its point.
                let pair =
                    field[..].try_into().map(|key| Zeroizing::new(pair(&head.run, row.u, j, 0, m, key)));
                let mask = pair.iter().map(|pair| &pair[m + 8..m + 12]);
                for part in [&point[8..12], &point[m - 4..]].into_iter().chain(mask) {
                    assert!(!frees(part, || assert!(prepared.fits(j, voter))), "{count} {j}");
                }
                assert!(frees(&point[m - 4..], || drop(black_box(point.to_vec()))), "the control is seen");
            }
        }
    }
}
