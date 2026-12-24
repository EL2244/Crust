//! The key generation for threshold BLS of the yardsticks, on two lists of host keys that differ in one key for pads.
//!
//! Party 1 and the coordinator are corrupt, and all other parties run the crate. Party 1 keeps its signing key and
//! names another key for pads, so the second list is a new one, on which the caller may use the number again.
//! 1. On the first list party 1 deals C to one half of the honest parties and C' to the other half. It keeps their
//!    acknowledgements, and the coordinator drops the run.
//! 2. On the second list it swaps C and C', so that each honest party has acknowledged both, once in each run.
//! 3. It signs a log on each commitment, with all N acknowledgements, and shows each half the log of the commitment
//!    that this half holds in the second run.
use attacks_lists::played;
use commonware_codec::{Copying, Decode, DecodeExt, Encode, modes};
use commonware_cryptography::Signer;
use commonware_cryptography::bls12381::dkg::feldman_desmedt::{
    Dealer, DealerPrivMsg, DealerPubMsg, Info, Logs, Player, PlayerAck, Reveal, SignedDealerLog,
};
use commonware_cryptography::bls12381::primitives::ops::threshold;
use commonware_cryptography::bls12381::primitives::sharing::Mode;
use commonware_cryptography::ed25519::{PrivateKey, PublicKey};
use commonware_cryptography::transcript::{Transcript, Version};
use commonware_parallel::Sequential;
use commonware_utils::ordered::Set;
use commonware_utils::{Faults, N3f1};
use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};
use curve25519_dalek::scalar::Scalar;
use num_traits::ToPrimitive;
use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::SeedableRng;
use sha2::{Digest, Sha512};
use std::collections::BTreeSet;
use std::num::NonZeroU32;
use yardsticks::bls::{MinPk, NAMESPACE, Variant};
use yardsticks::bls_keygen::{self as keygen, HostKey, Session};

const T: usize = 3;
/// The bytes of a commitment.
const HEAD: usize = 1 + 48 * T;

/// The model of faults under which 3 of 5 sign.
#[derive(Clone)]
struct Majority;

impl Faults for Majority {
    fn max_faults(n: impl ToPrimitive) -> u32 {
        (n.to_u32().unwrap() - 1) / 2
    }
}

fn hash(parts: &[&[u8]]) -> [u8; 64] {
    parts.iter().fold(Sha512::new(), |state, part| state.chain_update(part)).finalize().into()
}

fn rng(seed: u8) -> ChaCha20Rng {
    ChaCha20Rng::from_seed([seed; 32])
}

/// What party 1 forms from public values and its own secrets, for one list and number.
struct View {
    number: u64,
    hosts: Vec<[u8; 64]>,
    pad: Scalar,
    id: [u8; 64],
}

impl View {
    fn new(number: u64, signer: &PrivateKey, pad: Scalar, honest: &[HostKey]) -> View {
        let own = [&signer.public_key()[..], EdwardsPoint::mul_base(&pad).compress().as_bytes()].concat();
        let hosts: Vec<[u8; 64]> =
            [own.try_into().unwrap()].into_iter().chain(honest.iter().map(HostKey::public)).collect();
        let (n, t) = ((hosts.len() as u16).to_le_bytes(), (T as u16).to_le_bytes());
        let parts =
            [b"yardsticks/bls-ceremony", &n[..], &hosts.concat(), &number.to_le_bytes(), &t, MinPk::MESSAGE];
        View { number, id: hash(&parts), hosts, pad }
    }

    fn key(&self, i: usize) -> PublicKey {
        PublicKey::decode(Copying(&self.hosts[i][..32])).unwrap()
    }

    fn keys(&self) -> Set<PublicKey> {
        Set::from_iter_dedup((0..self.hosts.len()).map(|i| self.key(i)))
    }

    fn info<M: Faults>(&self, namespace: &[u8]) -> Info<MinPk, PublicKey> {
        Info::new::<M>(
            namespace,
            self.number,
            None,
            Mode::NonZeroCounter,
            Reveal::V1,
            self.keys(),
            self.keys(),
        )
        .unwrap()
    }

    /// Adds or removes the pad between party 1 and another party.
    fn padded(&self, commitment: &[u8], ends: (usize, usize), share: &[u8]) -> Vec<u8> {
        let other = CompressedEdwardsY::from_slice(&self.hosts[ends.0.max(ends.1)][32..]).unwrap();
        let shared = (other.decompress().unwrap() * self.pad).compress().to_bytes();
        let ends = [(ends.0 as u16).to_le_bytes(), (ends.1 as u16).to_le_bytes()].concat();
        let pad = hash(&[b"yardsticks/bls-pad", &self.id, &shared, &ends, commitment]);
        share.iter().zip(pad).map(|(byte, mask)| byte ^ mask).collect()
    }

    /// A log in which all parties acknowledge, under the signature of party 1.
    fn log(&self, namespace: &[u8], signer: &PrivateKey, commitment: &[u8], answers: &[Vec<u8>]) -> Vec<u8> {
        let mut round = Transcript::new(b"_COMMONWARE_CRYPTOGRAPHY_BLS12381_DKG", Version::V0);
        round.commit(namespace).commit(self.number.encode()).commit(&[0u8][..]);
        round.commit(self.keys().encode()).commit(self.keys().encode());
        round.commit(modes![Mode::NonZeroCounter, Reveal::V1].unwrap().encode());
        let mut body = [commitment, &[0], &self.keys().encode(), &[answers.len() as u8]].concat();
        answers.iter().for_each(|answer| body.extend([&[0], &answer[..]].concat()));
        let signature =
            Transcript::resume(round.summarize(), Version::V0).fork(b"log").commit(&body[..]).sign(signer);
        [&signer.public_key()[..], &body, &signature].concat()
    }
}

/// Plays the three steps among n parties, of which those from `half` on are the second half. The first run has the
/// number 0.
fn two_lists<M: Faults + Clone>(n: usize, half: usize, second_number: u64) -> String {
    let mut honest: Vec<HostKey> = (1..n as u8).map(|i| HostKey::new(&[i; 32])).collect();
    honest.sort_by_key(HostKey::public);
    let first = |key: &PrivateKey| key.public_key()[..] < honest[0].public()[..32];
    let signer = (0..).map(PrivateKey::from_seed).find(first).unwrap();
    let views =
        [(0, 11u8), (second_number, 12)].map(|(number, pad)| View::new(number, &signer, pad.into(), &honest));
    let deal =
        |c: usize, info| Dealer::<MinPk, _>::start::<M>(rng(c as u8), info, signer.clone(), None).unwrap();
    // The commitment that party j (from 0) is shown in a run.
    let shown = |j: usize, run: usize| usize::from(j >= half) ^ run;
    let mut acknowledged = [vec![Vec::new(); n], vec![Vec::new(); n]];
    let mut last = None;
    for (run, view) in views.iter().enumerate() {
        let session = Session::<MinPk>::new(view.number, T as u16, &view.hosts).unwrap();
        let start = |(j, host)| keygen::start(&session, host, &[(20 + 10 * run + j) as u8; 32]).unwrap();
        let (states, dealings): (Vec<_>, Vec<_>) = honest.iter().enumerate().map(start).unzip();
        let routed = [0, 1].map(|c| {
            let (_, commitment, shares) = deal(c, view.info::<M>(b""));
            let mut dealing = commitment.encode().to_vec();
            for j in 1..n {
                dealing.extend(view.padded(&commitment.encode(), (0, j), &shares[j].1.encode()));
            }
            keygen::route_dealings(&session, &[&[dealing], &dealings[..T - 1]].concat()).unwrap()
        });
        let (mut parties, mut answers) = (Vec::new(), vec![Vec::new()]);
        for (j, state) in (1..n).zip(states) {
            let (party, answer) = state.acknowledge(&routed[shown(j, run)][j]).unwrap();
            acknowledged[shown(j, run)][j] = answer[..64].to_vec();
            parties.push(party);
            answers.push(answer);
        }
        last = Some((session, parties, answers, routed[0][0].clone()));
    }
    let (view, (session, mut parties, mut answers, dealt)) = (&views[1], last.unwrap());

    // Party 1 reads the namespace of the second run from an acknowledgement of this run.
    let fits = |namespace: &&[u8]| {
        let answer = PlayerAck::decode(Copying(&acknowledged[shown(1, 1)][1][..])).unwrap();
        deal(shown(1, 1), view.info::<M>(namespace)).0.receive_player_ack(view.key(1), answer).is_ok()
    };
    let setting = [&view.number.to_le_bytes()[..], &(T as u16).to_le_bytes(), MinPk::MESSAGE].concat();
    let namespace = [&view.id[..], &setting].into_iter().find(fits).unwrap();
    let info = view.info::<M>(namespace);
    // It plays one player for each commitment, and both take the honest dealings.
    let players = [0, 1].map(|c| {
        let (_, commitment, shares) = deal(c, info.clone());
        let mut player = Player::new(info.clone(), signer.clone()).unwrap();
        let own = player.dealer_message::<M>(view.key(0), commitment, shares[0].1.clone());
        acknowledged[c][0] = own.unwrap().unwrap().encode().to_vec();
        answers[0].clear();
        for (i, dealing) in (1..T).zip(dealt.chunks(HEAD + 32)) {
            let share = view.padded(&dealing[..HEAD], (i, 0), &dealing[HEAD..]);
            let commitment =
                DealerPubMsg::decode_cfg(Copying(&dealing[..HEAD]), &NonZeroU32::new(T as u32).unwrap());
            let share = DealerPrivMsg::decode(Copying(&share[..])).unwrap();
            let answer = player.dealer_message::<M>(view.key(i), commitment.unwrap(), share);
            answers[0].extend(answer.unwrap().unwrap().encode());
        }
        player
    });
    let gathered = keygen::route_answers(&session, &answers).unwrap();
    let honest_logs: Vec<_> = (1..T).map(|i| parties[i - 1].log(&gathered[i]).unwrap()).collect();
    let read = |log: &[u8]| {
        let signed = SignedDealerLog::decode_cfg(Copying(log), &NonZeroU32::new(n as u32).unwrap());
        signed.unwrap().check(&info).expect("each log bears its dealer's signature")
    };
    let logs = [0, 1].map(|c| {
        let own = view.log(namespace, &signer, &deal(c, info.clone()).1.encode(), &acknowledged[c]);
        read(&own);
        [&[own], &honest_logs[..]].concat()
    });

    let (mut held, mut refusals) = (Vec::new(), BTreeSet::new());
    for (j, party) in (1..n).zip(parties) {
        match party.finish(&logs[shown(j, 1)].concat()) {
            Ok((share, key)) => held.push((shown(j, 1), share, key)),
            Err((_, error)) => _ = refusals.insert(format!("{error:?}")),
        }
    }
    let keys: BTreeSet<_> = held.iter().map(|(_, _, key)| key).collect();
    // A key is alive if the honest parties that hold it sign with party 1.
    let mut alive = 0;
    for (c, player) in players.into_iter().enumerate() {
        let Ok(group) = keygen::group(&session, &logs[c], &[0; 32]) else { continue };
        let mut all = Logs::<MinPk, PublicKey, M>::new(info.clone());
        logs[c].iter().map(|log| read(log)).for_each(|(dealer, log)| _ = all.record(dealer, log));
        let own = player.finalize(&mut rng(9), all, &Sequential).unwrap().1;
        let part = threshold::sign_message::<MinPk>(&own, NAMESPACE, b"message").value.encode().to_vec();
        let holders = held.iter().filter(|(_, _, key)| *key == group.key());
        let parts: Vec<_> = [(1, part)]
            .into_iter()
            .chain(holders.map(|(_, share, _)| (share.id(), share.sign(b"message"))))
            .collect();
        alive += usize::from(group.recover(b"message", &parts).is_ok());
    }
    format!(
        "{} of {} honest parties end, keys {}, keys that sign {alive}, refusals {refusals:?}",
        held.len(),
        n - 1,
        keys.len()
    )
}

#[test]
fn two_lists_that_differ_in_a_key_for_pads() {
    let refused = |honest| {
        format!("0 of {honest} honest parties end, keys 0, keys that sign 0, refusals {{\"Cheater(1)\"}}")
    };
    played("3 of 5, one number on both lists", &two_lists::<Majority>(5, 3, 0), &refused(4));
    played("3 of 4, one number on both lists", &two_lists::<N3f1>(4, 3, 0), &refused(3));
    played("3 of 5, another number on the second list", &two_lists::<Majority>(5, 3, 1), &refused(4));
    // With nobody in the second half, all hold the commitment of a log whose acknowledgements come from one run.
    let whole = "4 of 4 honest parties end, keys 1, keys that sign 1, refusals {}";
    played("3 of 5, one commitment for all in each run", &two_lists::<Majority>(5, 5, 1), whole);
}
