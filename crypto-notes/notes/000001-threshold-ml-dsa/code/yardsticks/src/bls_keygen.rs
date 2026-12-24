//! Key generation for threshold BLS without a trusted dealer, through an untrusted coordinator.
//!
//! It runs the Joint-Feldman ceremony of commonware-cryptography: the first T parties deal polynomials, all
//! parties acknowledge each dealing, each dealer signs a log of it, and the key is the sum of the dealings.
//! The library leaves private links and the agreement on logs to its caller. Here shares travel under
//! Diffie-Hellman pads, and a log counts only if all N parties acknowledge in it. An honest party
//! acknowledges one commitment of each dealer, so all valid sets of logs give one key.

use crate::bls::{Group, KeyShare, Majority, Variant};
use crate::frost::{hash_to_scalar, point};
use crate::{Error, derive, hash, misfit};
use commonware_codec::{Copying, Decode, DecodeExt, Encode, EncodeSize, FixedSize};
use commonware_cryptography::Signer;
use commonware_cryptography::bls12381::dkg::feldman_desmedt::{
    Dealer, DealerPrivMsg, DealerPubMsg, Failure, Info, Logs, Output, Player, PlayerAck, Reveal,
    SignedDealerLog, observe,
};
use commonware_cryptography::bls12381::primitives::sharing::Mode;
use commonware_cryptography::ed25519::{PrivateKey, PublicKey, Signature};
use commonware_math::algebra::Random;
use commonware_parallel::Sequential;
use commonware_utils::ordered::Set;
use commonware_utils::{Faults, N3f1};
use curve25519_dalek::edwards::EdwardsPoint;
use curve25519_dalek::scalar::Scalar;
use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::{CryptoRng, SeedableRng};
use std::num::NonZeroU32;
use zeroize::{Zeroize, Zeroizing};

/// Runs an expression under the library's model of faults that gives the threshold of the session.
macro_rules! under {
    ($session:expr, $model:ident => $body:expr) => {
        if $session.majority {
            type $model = Majority;
            $body
        } else {
            type $model = N3f1;
            $body
        }
    };
}

/// The bytes of stack that a party's call overwrites where the library works on shares. Products with a secret
/// reach about 40 KiB down, and only sums of public points go deeper.
const PRODUCTS: usize = 65536;

/// A signing key in a box, so that a move of a state that holds it leaves no copy.
#[derive(Clone)]
struct Boxed(Box<PrivateKey>);

impl Random for Boxed {
    fn random(rng: impl CryptoRng) -> Boxed {
        Boxed(Box::new(PrivateKey::random(rng)))
    }
}

impl Signer for Boxed {
    type Signature = Signature;
    type PublicKey = PublicKey;

    fn public_key(&self) -> PublicKey {
        self.0.public_key()
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> Signature {
        self.0.sign(namespace, message)
    }
}

/// A party's long-term keys: one signs, and one forms the pads of shares.
pub struct HostKey {
    signer: Boxed,
    secret: Box<Scalar>,
}

impl Drop for HostKey {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl HostKey {
    /// Derives both keys from a seed.
    pub fn new(seed: &[u8; 32]) -> HostKey {
        ct::wiped!(8192, {
            let rng = ChaCha20Rng::from_seed(derive(b"yardsticks/bls-host-signs", seed, &[]));
            let secret = hash_to_scalar(&[b"yardsticks/bls-host-pads", seed]);
            HostKey { signer: Boxed::random(rng), secret: Box::new(secret) }
        })
    }

    /// The public keys, the one that checks signatures first.
    pub fn public(&self) -> [u8; 64] {
        ct::wiped!(5120, {
            let mut keys = [0; 64];
            keys[..32].copy_from_slice(&self.signer.public_key());
            keys[32..].copy_from_slice(EdwardsPoint::mul_base(&self.secret).compress().as_bytes());
            ct::open(keys)
        })
    }

    /// Writes the point that the party shares with another. Its frames are wiped, as those of `generator`.
    fn share(&self, other: &EdwardsPoint, shared: &mut [u8; 32]) {
        ct::wiped!(16384, { *shared = (other * *self.secret).compress().to_bytes() })
    }
}

/// What all parties agree on before they start: the number of the ceremony, the threshold and the host
/// keys in order.
#[derive(Clone)]
pub struct Session<V: Variant> {
    info: Info<V, PublicKey>,
    majority: bool,
    threshold: NonZeroU32,
    parties: NonZeroU32,
    hosts: Vec<[u8; 64]>,
    signers: Vec<PublicKey>,
    points: Vec<EdwardsPoint>,
    id: [u8; 64],
}

impl<V: Variant> Session<V> {
    /// Checks the parameters. The thresholds are those of `bls::deal`, from 2. Party i (from 1) holds the
    /// keys at position i - 1, and the list ascends, since the library numbers parties in that order. The
    /// caller never repeats a number with the same list and threshold, also after a ceremony that failed.
    pub fn new(number: u64, threshold: u16, hosts: &[[u8; 64]]) -> Result<Session<V>, Error> {
        let n = u16::try_from(hosts.len()).map_err(|_| Error::Threshold)?;
        if threshold < 2 || threshold > n {
            return Err(Error::Threshold);
        }
        let t = u32::from(threshold);
        let majority = t != N3f1::quorum(n);
        if majority && t != Majority::quorum(n) {
            return Err(Error::Threshold);
        }
        let (mut signers, mut points) = (Vec::with_capacity(hosts.len()), Vec::with_capacity(hosts.len()));
        for (i, host) in hosts.iter().enumerate() {
            let ascends = i == 0 || hosts[i - 1][..32] < host[..32];
            if !ascends || hosts[..i].iter().any(|other| other[32..] == host[32..]) {
                return Err(Error::Malformed);
            }
            signers.push(PublicKey::decode(Copying(&host[..32])).map_err(|_| Error::Malformed)?);
            points.push(point(&host[32..])?);
        }
        let setting = [&number.to_le_bytes()[..], &threshold.to_le_bytes(), V::MESSAGE].concat();
        let id = hash(&[b"yardsticks/bls-ceremony", &n.to_le_bytes(), &hosts.concat(), &setting]);
        // The library signs under the namespace, the number and the signing keys. The identifier serves as
        // the namespace, so that acknowledgements and logs also bind the keys for pads. The library asks
        // for one namespace over all rounds of a key, and a key here has one round.
        let all = Set::from_iter_dedup(signers.iter().cloned());
        let (mode, reveal) = (Mode::NonZeroCounter, Reveal::V1);
        let info = if majority {
            Info::new::<Majority>(&id, number, None, mode, reveal, all.clone(), all)
        } else {
            Info::new::<N3f1>(&id, number, None, mode, reveal, all.clone(), all)
        };
        Ok(Session {
            info: info.map_err(|_| Error::Threshold)?,
            majority,
            threshold: NonZeroU32::new(t).ok_or(Error::Threshold)?,
            parties: NonZeroU32::new(u32::from(n)).ok_or(Error::Threshold)?,
            hosts: hosts.to_vec(),
            signers,
            points,
            id,
        })
    }

    /// The number of parties that deal.
    fn dealers(&self) -> usize {
        self.threshold.get() as usize
    }

    /// The bytes of a commitment to a polynomial.
    fn commitment_length(&self) -> usize {
        self.dealers().encode_size() + self.dealers() * V::Public::SIZE
    }

    /// The bytes of a signed log in which all parties acknowledge: the dealer's key, its commitment, a tag,
    /// the counted lists of keys and of tagged acknowledgements, and the dealer's signature.
    fn log_length(&self) -> usize {
        let n = self.hosts.len();
        32 + self.commitment_length() + 1 + 2 * n.encode_size() + (32 + 1 + 64) * n + 64
    }

    /// Adds the pad to a share, or removes it. The pad binds the commitment, so a share that another
    /// party forged fails the check against that commitment. Its frames are wiped, as those of `generator`.
    fn pad(&self, shared: &[u8; 32], commitment: &[u8], ends: (usize, usize), share: &mut [u8]) {
        ct::wiped!(6144, {
            let ends = [(ends.0 as u16).to_le_bytes(), (ends.1 as u16).to_le_bytes()].concat();
            let pad = Zeroizing::new(hash(&[b"yardsticks/bls-pad", &self.id, shared, &ends, commitment]));
            for (byte, mask) in share.iter_mut().zip(pad.iter()) {
                *byte ^= mask;
            }
        })
    }

    /// Checks T logs, with weights drawn from the seed and the logs, and gives them with their outcome. The
    /// dealers are the first T parties, in order. A log that reveals a share is shorter, and so fails.
    #[allow(clippy::type_complexity)]
    fn check<M: Faults + Clone>(
        &self,
        bytes: &[u8],
        seed: &[u8; 32],
    ) -> Result<(Logs<V, PublicKey, M>, Output<V, PublicKey>, ChaCha20Rng), Error> {
        let length = self.log_length();
        if bytes.len() != length * self.dealers() {
            return Err(Error::Malformed);
        }
        let mut logs = Logs::new(self.info.clone());
        for (i, log) in bytes.chunks(length).enumerate() {
            let cheater = Error::Cheater(i as u16 + 1);
            let signed = SignedDealerLog::<V, PublicKey>::decode_cfg(Copying(log), &self.parties);
            let (dealer, log) = signed.map_err(|_| cheater)?.check(&self.info).ok_or(cheater)?;
            if dealer != self.signers[i] {
                return Err(cheater);
            }
            logs.record(dealer, log);
        }
        let mut rng = generator(&[b"yardsticks/bls-weights", seed, bytes]);
        logs.pre_verify(&mut rng, &Sequential);
        match observe(&mut rng, logs.clone(), &Sequential) {
            Ok(output) => Ok((logs, output, rng)),
            Err(Failure::InsufficientLogs { faults, .. }) => {
                let place = self.signers.iter().position(|signer| faults.get_value(signer).is_some());
                Err(place.map_or(Error::Invalid, |i| Error::Cheater(i as u16 + 1)))
            }
        }
    }
}

/// A generator for the library, from the hash of the parts. Its frames are wiped, since a state that moves
/// can take old bytes of the stack along in its unset parts.
fn generator(parts: &[&[u8]]) -> ChaCha20Rng {
    ct::wiped!(4096, {
        let wide = Zeroizing::new(hash(parts));
        let mut seed = Zeroizing::new([0; 32]);
        seed.copy_from_slice(&wide[..32]);
        ChaCha20Rng::from_seed(*seed)
    })
}

/// The first parties but one, in order, counted from 0.
fn others(me: usize, first: usize) -> impl Iterator<Item = usize> {
    (0..first).filter(move |other| *other != me)
}

/// A party after round one.
pub struct Started<V: Variant> {
    party: Acknowledged<V>,
    shared: Zeroizing<Vec<[u8; 32]>>,
}

/// A party that has acknowledged all dealings.
pub struct Acknowledged<V: Variant> {
    session: Session<V>,
    me: usize,
    player: Player<V, Boxed>,
    dealer: Option<Dealer<V, Boxed>>,
    seed: Box<Zeroizing<[u8; 32]>>,
}

/// Round one. A dealer's message holds its commitment (T points after their count) and the N - 1 shares
/// of the others under their pads, and that of any other party is empty. The seed alone guards the
/// polynomial, so it must be fresh and secret.
pub fn start<V: Variant>(
    session: &Session<V>,
    host: &HostKey,
    seed: &[u8; 32],
) -> Result<(Started<V>, Vec<u8>), Error> {
    ct::wiped!(PRODUCTS, {
        let own = host.public();
        let me = session.hosts.iter().position(|keys| *keys == own).ok_or(Error::Malformed)?;
        let deals = me < session.dealers();
        let mut shared = Zeroizing::new(vec![[0; 32]; session.hosts.len()]);
        for j in others(me, if deals { session.hosts.len() } else { session.dealers() }) {
            host.share(&session.points[j], &mut shared[j]);
        }
        let (info, signer) = (&session.info, &host.signer);
        let mut player = Player::new(info.clone(), signer.clone()).map_err(|_| Error::Malformed)?;
        let (mut dealer, mut message) = (None, Vec::new());
        if deals {
            let mut rng = generator(&[b"yardsticks/bls-polynomial", seed, &session.id, &own]);
            let started =
                under!(session, M => Dealer::start::<M>(&mut rng, info.clone(), signer.clone(), None));
            let (mut state, commitment, shares) = started.map_err(|_| Error::Malformed)?;
            message.extend_from_slice(&commitment.encode());
            let length = message.len();
            // The list is read in place, so that it wipes each share when it goes.
            for (j, (key, share)) in shares.iter().enumerate() {
                if j == me {
                    let (public, share) = (commitment.clone(), share.clone());
                    let taken = under!(session, M => player.dealer_message::<M>(key.clone(), public, share));
                    let answer = taken.ok().flatten().ok_or(Error::Invalid)?;
                    state.receive_player_ack(key.clone(), answer).map_err(|_| Error::Invalid)?;
                } else {
                    let mut hidden = share.encode_mut();
                    session.pad(&shared[j], &message[..length], (me, j), &mut hidden);
                    message.extend_from_slice(&hidden);
                }
            }
            dealer = Some(state);
        }
        let seed = Box::new(Zeroizing::new(*seed));
        let party = Acknowledged { session: session.clone(), me, player, dealer, seed };
        Ok((Started { party, shared }, message))
    })
}

/// The coordinator passes messages on in parts. A message holds a head and then one part for each other
/// receiver, and each receiver gets the heads with its parts. Senders and receivers are the first parties.
fn route(messages: &[Vec<u8>], receivers: usize, head: usize, part: usize) -> Result<Vec<Vec<u8>>, Error> {
    let mut routed = vec![Vec::new(); receivers];
    for (i, message) in messages.iter().enumerate() {
        if message.len() != head + part * others(i, receivers).count() {
            return Err(misfit(i, message));
        }
        for (j, own) in others(i, receivers).zip(message[head..].chunks(part)) {
            routed[j].extend_from_slice(&message[..head]);
            routed[j].extend_from_slice(own);
        }
    }
    Ok(routed)
}

/// After round one: from the T dealings, for each of the N parties the commitments of the others with its
/// shares.
pub fn route_dealings<V: Variant>(session: &Session<V>, dealings: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Error> {
    if dealings.len() != session.dealers() {
        return Err(Error::Malformed);
    }
    route(dealings, session.hosts.len(), session.commitment_length(), 32)
}

/// After round two: from the N replies, for each of the T dealers the acknowledgements of its dealing.
pub fn route_answers<V: Variant>(session: &Session<V>, answers: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Error> {
    if answers.len() != session.hosts.len() {
        return Err(Error::Malformed);
    }
    route(answers, session.dealers(), 0, 64)
}

/// After round three the coordinator checks the T logs, with weights drawn from the seed, names a
/// dealer whose log is false, and derives the group's public data. Only if the call passes does it send all
/// logs in order to all.
pub fn group<V: Variant>(session: &Session<V>, logs: &[Vec<u8>], seed: &[u8; 32]) -> Result<Group<V>, Error> {
    if logs.len() != session.dealers() {
        return Err(Error::Malformed);
    }
    if let Some(i) = logs.iter().position(|log| log.len() != session.log_length()) {
        return Err(misfit(i, &logs[i]));
    }
    let output = under!(session, M => session.check::<M>(&logs.concat(), seed)?.1);
    Ok(Group::new(output.public().clone()))
}

impl<V: Variant> Started<V> {
    /// Round two. The party checks each share against its commitment, and signs for each (64 bytes).
    pub fn acknowledge(self, dealings: &[u8]) -> Result<(Acknowledged<V>, Vec<u8>), Error> {
        ct::wiped!(PRODUCTS, {
            let Started { mut party, shared } = self;
            let (session, me) = (&party.session, party.me);
            let head = session.commitment_length();
            if dealings.len() != (head + 32) * others(me, session.dealers()).count() {
                return Err(Error::Malformed);
            }
            let mut message = Vec::new();
            for (i, dealing) in others(me, session.dealers()).zip(dealings.chunks(head + 32)) {
                let cheater = Error::Cheater(i as u16 + 1);
                let commitment = DealerPubMsg::<V>::decode_cfg(Copying(&dealing[..head]), &session.threshold);
                let mut share = Zeroizing::new([0; 32]);
                share.copy_from_slice(&dealing[head..]);
                session.pad(&shared[i], &dealing[..head], (i, me), &mut share[..]);
                let (Ok(commitment), Ok(share)) = (commitment, DealerPrivMsg::decode(Copying(&share[..])))
                else {
                    return Err(cheater);
                };
                let key = session.signers[i].clone();
                let taken = under!(session, M => party.player.dealer_message::<M>(key, commitment, share));
                message.extend_from_slice(&taken.ok().flatten().ok_or(cheater)?.encode());
            }
            Ok((party, message))
        })
    }
}

impl<V: Variant> Acknowledged<V> {
    /// Round three, for a dealer. It signs its log once all others have acknowledged its dealing. The
    /// library would reveal the share of a party that has not, and a coordinator could cause that.
    pub fn log(&mut self, answers: &[u8]) -> Result<Vec<u8>, Error> {
        ct::wiped!(24576, {
            let (session, n) = (&self.session, self.session.hosts.len());
            let dealer = self.dealer.as_mut().ok_or(Error::Malformed)?;
            if answers.len() != 64 * (n - 1) {
                return Err(Error::Malformed);
            }
            for (j, answer) in others(self.me, n).zip(answers.chunks(64)) {
                let cheater = Error::Cheater(j as u16 + 1);
                let answer = PlayerAck::decode(Copying(answer)).map_err(|_| cheater)?;
                dealer.receive_player_ack(session.signers[j].clone(), answer).map_err(|_| cheater)?;
            }
            let dealer = self.dealer.take().ok_or(Error::Malformed)?;
            Ok(under!(session, M => dealer.finalize::<M>()).encode().to_vec())
        })
    }

    /// Checks the logs, and gives the share and the group key. False logs give the state back, so that
    /// the party can take the key from another copy.
    #[allow(clippy::result_large_err, clippy::type_complexity)]
    pub fn finish(self, logs: &[u8]) -> Result<(KeyShare<V>, Vec<u8>), (Option<Acknowledged<V>>, Error)> {
        ct::wiped!(PRODUCTS, {
            let formed = under!(self.session, M => match self.session.check::<M>(logs, &self.seed) {
                Ok((logs, _, mut rng)) => self.player.finalize(&mut rng, logs, &Sequential),
                Err(error) => return Err((Some(self), error)),
            });
            // Valid logs hold this party's own acknowledgements, so it has each dealing.
            let (output, share) = formed.map_err(|_| (None, Error::Invalid))?;
            Ok((KeyShare::new(share), output.public().public().encode().to_vec()))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bls::MinPk;
    use commonware_cryptography::transcript::{Summary, Transcript, Version};

    type Party = Acknowledged<MinPk>;

    fn hosts() -> Vec<HostKey> {
        let mut hosts: Vec<HostKey> = (0..5).map(|i| HostKey::new(&[i; 32])).collect();
        hosts.sort_by_key(HostKey::public);
        hosts
    }

    /// The parties of a ceremony at 3 of 5 after round two, with the answers for each dealer.
    fn acknowledged() -> (Session<MinPk>, Vec<Party>, Vec<Vec<u8>>) {
        let hosts = hosts();
        let listed: Vec<_> = hosts.iter().map(HostKey::public).collect();
        let session = Session::new(0, 3, &listed).unwrap();
        let (states, dealings): (Vec<_>, Vec<_>) =
            hosts.iter().map(|host| start(&session, host, &[9; 32]).unwrap()).unzip();
        let routed = route_dealings(&session, &dealings[..3]).unwrap();
        let (parties, answers): (Vec<_>, Vec<_>) =
            states.into_iter().zip(&routed).map(|(state, m)| state.acknowledge(m).unwrap()).unzip();
        let routed = route_answers(&session, &answers).unwrap();
        (session, parties, routed)
    }

    /// A cheating dealer signs a log that the library accepts, in which it reveals the share of party 5.
    #[test]
    fn a_log_that_reveals_a_share_is_refused() {
        let (session, mut parties, routed) = acknowledged();
        let mut dealer = parties[1].dealer.take().unwrap();
        for (j, answer) in others(1, 4).zip(routed[1].chunks(64)) {
            let answer = PlayerAck::decode(Copying(answer)).unwrap();
            dealer.receive_player_ack(session.signers[j].clone(), answer).unwrap();
        }
        let signed = dealer.finalize::<Majority>();
        let revealing = signed.encode().to_vec();
        let mut logs =
            vec![parties[0].log(&routed[0]).unwrap(), revealing, parties[2].log(&routed[2]).unwrap()];
        let mut library = Logs::<MinPk, PublicKey, Majority>::new(session.info.clone());
        for log in &logs {
            let signed = SignedDealerLog::<MinPk, PublicKey>::decode_cfg(Copying(log), &session.parties);
            let (dealer, log) = signed.unwrap().check(&session.info).unwrap();
            library.record(dealer, log);
        }
        assert!(observe(&mut generator(&[]), library, &Sequential).is_ok());

        assert_eq!(group(&session, &logs, &[0; 32]).err(), Some(Error::Cheater(2)));
        let (party, error) = parties.pop().unwrap().finish(&logs.concat()).err().unwrap();
        assert_eq!(error, Error::Malformed);
        logs[1].resize(session.log_length(), 0);
        assert_eq!(group(&session, &logs, &[0; 32]).err(), Some(Error::Cheater(2)));
        assert_eq!(party.unwrap().finish(&logs.concat()).err().unwrap().1, Error::Cheater(2));
    }

    /// A cheating dealer signs a log in which the acknowledgement of party 5 is false.
    #[test]
    fn a_signed_log_with_a_false_acknowledgement_names_its_dealer() {
        let (session, mut parties, routed) = acknowledged();
        let logs: Vec<_> = (0..3).map(|i| parties[i].log(&routed[i]).unwrap()).collect();
        let output = session.check::<Majority>(&logs.concat(), &[0; 32]).unwrap().1.encode();
        let end = session.log_length() - 64;
        let signed_anew = |flip: u8| {
            let mut logs = logs.clone();
            logs[1][end - 1] ^= flip;
            let round = Transcript::resume(Summary::decode(Copying(&output[..32])).unwrap(), Version::V0);
            let signature = round.fork(b"log").commit(&logs[1][32..end]).sign(&hosts()[1].signer);
            logs[1][end..].copy_from_slice(&signature);
            logs
        };
        assert_eq!(signed_anew(0), logs);
        assert_eq!(group(&session, &signed_anew(1), &[0; 32]).err(), Some(Error::Cheater(2)));
        let (party, error) = parties.pop().unwrap().finish(&signed_anew(1).concat()).err().unwrap();
        assert_eq!(error, Error::Cheater(2));
        assert!(party.unwrap().finish(&logs.concat()).is_ok());
    }

    /// Each of session, secret, ends and commitment changes the pad.
    #[test]
    fn a_pad_follows_all_that_it_binds() {
        let listed: Vec<_> = hosts().iter().map(HostKey::public).collect();
        let pad = |number, shared, commitment: &[u8], ends| {
            let mut share = [0; 32];
            Session::<MinPk>::new(number, 3, &listed).unwrap().pad(
                &[shared; 32],
                commitment,
                ends,
                &mut share,
            );
            share
        };
        let all = [
            pad(0, 0, b"a", (0, 1)),
            pad(1, 0, b"a", (0, 1)),
            pad(0, 1, b"a", (0, 1)),
            pad(0, 0, b"b", (0, 1)),
            pad(0, 0, b"a", (1, 0)),
            pad(0, 0, b"a", (0, 2)),
            pad(0, 0, b"a", (2, 1)),
        ];
        assert!((1..all.len()).all(|i| !all[..i].contains(&all[i])));
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn the_stack_keeps_no_shared_point() {
        let (host, other) = (HostKey::new(&[1; 32]), EdwardsPoint::mul_base(&Scalar::from(7u8)));
        let (point, mut shared) = (vec![(other * *host.secret).compress().to_bytes()], Box::new([0; 32]));
        let stack = crate::dead::left(&mut || host.share(&other, &mut shared));
        assert!(!crate::dead::holds(&stack, &point));
        assert_eq!(*shared, point[0]);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn the_stack_keeps_no_pad() {
        let listed: Vec<_> = hosts().iter().map(HostKey::public).collect();
        let session = Session::<MinPk>::new(0, 3, &listed).unwrap();
        let (shared, mut pad) = (Box::new(listed[0]), vec![[0; 32]]);
        let shared = shared.first_chunk().unwrap();
        let stack = crate::dead::left(&mut || session.pad(shared, b"a", (0, 1), &mut pad[0]));
        assert!(!crate::dead::holds(&stack, &[*shared, pad[0]]));
    }
}
