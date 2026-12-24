//! The schemes through Commonware's traits. Each refusal stands beside a case that passes.

use bytes::Bytes;
use chain_core::{KEY, NONE, SIGNATURE, committee::quorum, ext, hash, header::Header, list, vote};
use chain_scheme::{
    AwsLc, Backend, Digest48, List, Party, Plain, RustCrypto, Shake48, Signature, VoteSecret, Voters,
    aggregation::{self, Purpose},
    mocks, simplex,
};
use commonware_codec::{Decode, DecodeExt, Encode, EncodeSize};
use commonware_consensus::{
    aggregation::types::Item,
    simplex::types::{Proposal, Subject},
    types::{Epoch, Height, Round, View},
};
use commonware_cryptography::{
    Hasher, Signer as _,
    certificate::{AssemblyError, Attestation, Membership, Scheme, Verifier},
    ed25519,
};
use commonware_parallel::{Rayon, Sequential};
use commonware_utils::{NZUsize, Participant, iter::NonEmpty, ordered::Map, test_rng};
use harness::{seed, stock};
use mldsa::{
    encode::{sk_decode, sk_encode},
    hash::tr,
    params::Set,
    ring::add_assign,
    sample::expand_a,
    sign::{SigningKey, keygen, split_public},
};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

type Lists<B = RustCrypto> = simplex::Scheme<ed25519::PublicKey, B>;

fn proposal(view: u64, byte: u8) -> Proposal<Digest48> {
    Proposal::new(Round::new(Epoch::new(3), View::new(view)), View::new(view - 1), Digest48([byte; 48]))
}

fn votes<B: Backend>(schemes: &[Lists<B>], subject: Subject<'_, Digest48>) -> Vec<Attestation<Lists<B>>> {
    schemes.iter().map(|s| s.sign(subject).unwrap()).collect()
}

fn assemble<S: Scheme>(scheme: &S, votes: &[Attestation<S>]) -> Result<S::Certificate, AssemblyError> {
    scheme.assemble(NonEmpty::try_new(votes.iter().cloned()).unwrap(), &Sequential)
}

/// Key, signature and verdicts of one backend on one seed.
fn outputs<B: Backend>(i: u64) -> ([u8; KEY], [u8; SIGNATURE], Vec<bool>) {
    let (secret, key) = B::generate(&seed::fixed("backends", i));
    let message = seed::fixed::<80>("message", i);
    let signature = B::sign(&secret, &message);
    let public = B::expand(&key);
    let mut verdicts =
        vec![B::verify(&public, &message, &signature), B::verify(&public, b"other", &signature)];
    verdicts.push(B::verify(&public, &message, &signature[1..]));
    // One changed bit in the challenge, the response, the places of hints and the counts of hints.
    for at in [0, 48, 3000, SIGNATURE - 61, SIGNATURE - 20, SIGNATURE - 1] {
        let mut changed = signature;
        changed[at] ^= 1;
        verdicts.push(B::verify(&public, &message, &changed));
    }
    verdicts.push(ext::verify(&key, &message, &signature));
    verdicts.push(ext::verify(&key[1..], &message, &signature));
    (key, signature, verdicts)
}

#[test]
fn backends_agree() {
    for i in 0..20 {
        let first = outputs::<RustCrypto>(i);
        let mut expected = vec![false; 11];
        (expected[0], expected[9]) = (true, true);
        assert_eq!(first.2, expected);
        assert!(first == outputs::<Plain>(i) && first == outputs::<AwsLc>(i));
        stock::assert_verifies(&first.0, b"", &seed::fixed::<80>("message", i), &first.1);
    }
}

/// Without the feature for tests, the library does not take the crate ml-dsa, so the crate mldsa alone signs.
#[test]
fn the_third_backend_is_for_tests() {
    let tree = |more: &[&str]| {
        let mut cargo = std::process::Command::new(env!("CARGO"));
        cargo.args(["tree", "--frozen", "-p", "chain-scheme", "-e", "no-dev", "--prefix", "none"]).args(more);
        let out = cargo.output().unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout).unwrap()
    };
    let takes = |feature| tree(&["--features", feature]).lines().any(|line| line.starts_with("ml-dsa v"));
    let features = tree(&["--all-features", "--depth", "0", "--format", "{f}"]);
    assert!(features.trim().split(',').all(|feature| takes(feature) == (feature == "mocks")));
    assert!(!takes(""));
}

/// A working key whose matrix comes from a seed of the member's choice.
fn key_with_seed(rho: [u8; 32]) -> ([u8; KEY], SigningKey) {
    let set = Set::MlDsa65;
    let (mut public, mut secret) = ([0; KEY], vec![0; set.sk_len()]);
    assert!(keygen(set, &[1; 32], &mut public, &mut secret));
    let mut parts = sk_decode(set, &secret);
    parts.rho = rho;
    expand_a(set, &rho).times(&parts.s1, &mut parts.t0);
    (0..6).for_each(|r| add_assign(&mut parts.t0[r], &parts.s2[r]));
    split_public(set, &rho, &mut parts.t0, &mut public);
    parts.tr = tr(&public);
    sk_encode(set, &parts, &mut secret);
    (public, SigningKey::expand(set, &secret).unwrap())
}

#[test]
fn backends_agree_on_keys_of_a_members_choice() {
    fn verdicts(key: &[u8; KEY], message: &[u8], signature: &[u8]) -> [bool; 4] {
        fn by<B: Backend>(key: &[u8; KEY], message: &[u8], signature: &[u8]) -> bool {
            B::verify(&B::expand(key), message, signature)
        }
        let core = ext::verify(key, message, signature);
        [
            core,
            by::<Plain>(key, message, signature),
            by::<RustCrypto>(key, message, signature),
            by::<AwsLc>(key, message, signature),
        ]
    }
    for rho in [[0; 32], [255; 32], seed::fixed("matrix", 0)] {
        let (key, secret) = key_with_seed(rho);
        let mut signature = [0; SIGNATURE];
        assert!(secret.sign(&[], b"message", &[0; 32], &mut signature));
        assert_eq!(verdicts(&key, b"message", &signature), [true; 4]);
        assert_eq!(verdicts(&key, b"massage", &signature), [false; 4]);
        for fill in [0, 255] {
            let mut junk = [fill; KEY];
            junk[..32].copy_from_slice(&rho);
            assert_eq!(verdicts(&junk, b"message", &signature), [false; 4]);
        }
    }
}

#[test]
fn a_vote_is_a_stock_signature_on_the_message_of_the_core() {
    let fixture = mocks::simplex::<RustCrypto, _>(&mut test_rng(), b"chain", 4);
    let voters = fixture.verifier.party().voters();
    let p = proposal(5, 1);
    let skip = Subject::Nullify { round: p.round };
    for subject in [Subject::Notarize { proposal: &p }, skip, Subject::Finalize { proposal: &p }] {
        let vote = fixture.schemes[2].sign(subject).unwrap();
        let message = vote::message(voters.domain(), 2, &simplex::body(&subject));
        let key = &voters.committee().members()[2].key;
        stock::assert_verifies(key, b"", &message, vote.signature.get().unwrap().as_ref());
        assert_eq!(vote.encode_size(), 1 + SIGNATURE);
    }
}

#[test]
fn votes_bind_subject_signer_and_domain() {
    let rng = &mut test_rng();
    let fixture = mocks::simplex::<RustCrypto, _>(&mut test_rng(), b"chain", 4);
    let other = mocks::simplex::<RustCrypto, _>(&mut test_rng(), b"another chain", 4);
    let keys = |s: &Lists| s.party().voters().committee().encode();
    assert_eq!(keys(&fixture.verifier), keys(&other.verifier));
    let (p, r) = (proposal(5, 1), proposal(5, 2));
    let subject = Subject::Notarize { proposal: &p };
    let vote = fixture.schemes[1].sign(subject).unwrap();
    // Another parent, another view, another epoch.
    let with = |epoch, view, parent| {
        Proposal::new(Round::new(Epoch::new(epoch), View::new(view)), View::new(parent), p.payload)
    };
    assert_eq!(with(3, 5, 4), p);
    let others = [with(3, 5, 3), with(3, 6, 4), with(4, 5, 4)];
    let mut check = |s: &Lists, subject, vote: &Attestation<Lists>| {
        s.verify_attestation::<_, Digest48>(rng, subject, vote, &Sequential)
    };
    // The first check is computed and the second is remembered.
    for _ in 0..2 {
        assert!(check(&fixture.verifier, subject, &vote));
        assert!(!check(&other.verifier, subject, &vote));
        assert!(!check(&fixture.verifier, Subject::Notarize { proposal: &r }, &vote));
        assert!(!check(&fixture.verifier, Subject::Finalize { proposal: &p }, &vote));
        for other in &others {
            assert!(!check(&fixture.verifier, Subject::Notarize { proposal: other }, &vote));
        }
        for signer in [0, 4] {
            let moved = Attestation { signer: Participant::new(signer), signature: vote.signature.clone() };
            assert!(!check(&fixture.verifier, subject, &moved));
        }
        let mut bytes = vote.signature.get().unwrap().as_ref().to_vec();
        bytes[7] ^= 1;
        let changed =
            Attestation { signer: vote.signer, signature: Signature::new(bytes.into()).unwrap().into() };
        assert!(!check(&fixture.verifier, subject, &changed));
    }
}

#[test]
fn bad_votes_are_named_and_a_quorum_assembles() {
    let rng = &mut test_rng();
    let fixture = mocks::simplex::<RustCrypto, _>(rng, b"chain", 10);
    let (p, r) = (proposal(5, 1), proposal(5, 2));
    let subject = Subject::Finalize { proposal: &p };
    let mut all = votes(&fixture.schemes, subject);
    let verifier = &fixture.verifier;

    // Any quorum in any order gives a list of exactly a quorum.
    let mut reversed = all.clone();
    reversed.reverse();
    assert_eq!(assemble(verifier, &reversed).unwrap().signers(), [0, 1, 2, 3, 4, 5, 6]);
    assert_eq!(assemble(verifier, &reversed[..7]).unwrap().signers(), [3, 4, 5, 6, 7, 8, 9]);
    assert_eq!(assemble(verifier, &all[..6]), Err(AssemblyError::InsufficientAttestations(7, 6)));
    let twice = [&all[..7], &all[2..3]].concat();
    assert_eq!(assemble(verifier, &twice), Err(AssemblyError::DuplicateSigner(Participant::new(2))));
    let mut stranger = all[..7].to_vec();
    stranger[0].signer = Participant::new(10);
    assert_eq!(assemble(verifier, &stranger), Err(AssemblyError::UnknownSigner(Participant::new(10))));

    let parallel = Rayon::new(NZUsize!(4)).unwrap();
    let (pending, verified) = (all[..4].to_vec(), &all[4..7]);
    assert!(verifier.optimistic_assemble(rng, subject, pending, verified, &parallel).is_ok());
    for i in [1, 8] {
        all[i] = fixture.schemes[i].sign(Subject::Finalize { proposal: &r }).unwrap();
    }
    let result = verifier.verify_attestations(rng, subject, all.clone(), &parallel);
    assert_eq!(result.invalid, [Participant::new(1), Participant::new(8)]);
    assert_eq!(result.verified.len(), 8);
    let failed = verifier.optimistic_assemble(rng, subject, all[..4].to_vec(), &all[4..7], &parallel);
    assert_eq!(failed.err().unwrap().invalid, [Participant::new(1)]);
}

#[test]
fn a_certificate_gets_the_verdict_of_the_core() {
    let rng = &mut test_rng();
    let n = 10;
    let (parties, _) = mocks::parties::<RustCrypto, _>(rng, b"chain", n);
    let fixture = mocks::wrap(parties, simplex::Scheme::new);
    let voters = fixture.verifier.party().voters().clone();
    let p = proposal(5, 1);
    let subject = Subject::Notarize { proposal: &p };
    let good = assemble(&fixture.verifier, &votes(&fixture.schemes, subject)[2..9]).unwrap();
    let encoded = good.encode();
    assert_eq!(encoded.len(), Lists::<RustCrypto>::max_certificate_size(n));
    assert_eq!(encoded.len(), good.encode_size());

    let head = list::head(n as usize);
    let mut cases = vec![(encoded.to_vec(), true)];
    for (at, mask) in
        [(2, 0b101), (2, 0b001), (3, 0b101), (3, 0b100), (1, 3), (head + 9, 1), (encoded.len() - 70, 1)]
    {
        let mut bytes = encoded.to_vec();
        bytes[at] ^= mask;
        cases.push((bytes, false));
    }
    cases.push((encoded[..encoded.len() - 1].to_vec(), false));
    cases.push(([&encoded[..], &[0]].concat(), false));
    let parallel = Rayon::new(NZUsize!(4)).unwrap();
    // A verifier that has seen nothing, and one that remembers each vote.
    let knowing = &fixture.verifier;
    assert!(knowing.verify_certificate(rng, subject, &good, &Sequential));
    for (bytes, valid) in cases {
        let body = simplex::body(&subject);
        let core = list::check(voters.committee(), voters.domain(), &body, quorum(n as usize), &bytes);
        assert_eq!(core, valid);
        let fresh = Lists::new(Party::verifier(voters.clone()));
        let decoded = List::decode_cfg(Bytes::from(bytes), &fresh.certificate_codec_config());
        for scheme in [&fresh, knowing] {
            let passes =
                decoded.as_ref().is_ok_and(|c| scheme.verify_certificate(rng, subject, c, &parallel));
            assert_eq!(passes, valid);
        }
    }

    // A list over another number of members decodes within the bound and fails its check.
    let small = mocks::simplex::<RustCrypto, _>(rng, b"chain", 4);
    let other = assemble(&small.verifier, &votes(&small.schemes, subject)).unwrap();
    assert_eq!(List::decode_cfg(other.encode(), &10).unwrap(), other);
    assert!(small.verifier.verify_certificate(rng, subject, &other, &Sequential));
    assert!(!fixture.verifier.verify_certificate(rng, subject, &other, &Sequential));
    assert!(List::decode_cfg(encoded.clone(), &10).is_ok() && List::decode_cfg(encoded, &9).is_err());
    for participants in 1..200 {
        assert!(List::max_size(participants) <= List::max_size(participants + 1));
    }
}

#[test]
fn seats_are_given_by_identity_and_key() {
    let rng = &mut test_rng();
    let (fixture, secrets) = mocks::parties::<RustCrypto, _>(rng, b"chain", 4);
    let voters = fixture.verifier.voters();
    let who = &fixture.participants;
    assert!(Party::signer(voters.clone(), &who[1], secrets[1].clone()).is_some());
    assert!(Party::signer(voters.clone(), &who[1], secrets[2].clone()).is_none());
    let stranger = ed25519::PrivateKey::from_seed(9).public_key();
    assert!(Party::signer(voters.clone(), &stranger, secrets[1].clone()).is_none());
    assert!(Party::member(voters.clone(), &stranger).is_none());
    let member = Party::member(voters.clone(), &who[1]).unwrap();
    assert_eq!(member.me(), Some(Membership::Member(Participant::new(1))));
    assert!(member.sign(b"body").is_none() && fixture.verifier.sign(b"body").is_none());
    assert!(Voters::<ed25519::PublicKey, RustCrypto>::new([0; 48], &Map::default()).is_none());

    let keys = secrets.iter().map(|s| s.public().clone()).collect();
    let members = Map::from_parts(voters.participants().clone(), keys).unwrap();
    let mut turn =
        Header { height: 9, parent: NONE, domain: NONE, next: voters.committee().digest(), body: NONE };
    let named = Voters::<_, RustCrypto>::named_by(&turn, &members).unwrap();
    assert_eq!(named.domain(), &turn.digest());
    turn.next[0] ^= 1;
    assert!(Voters::<_, RustCrypto>::named_by(&turn, &members).is_none());
}

#[test]
fn an_erased_key_signs_nothing() {
    let (fixture, secrets) = mocks::parties::<RustCrypto, _>(&mut test_rng(), b"chain", 4);
    let party = fixture.schemes[0].clone();
    assert!(party.sign(b"old").is_some() && secrets[0].is_live());
    secrets[0].erase();
    assert!(party.sign(b"new").is_none() && party.sign(b"old").is_none() && !secrets[0].is_live());
    assert!(fixture.schemes[1].sign(b"new").is_some());
    let erased = VoteSecret::erased(secrets[1].public().clone());
    let party = Party::signer(party.voters().clone(), &fixture.participants[1], erased).unwrap();
    assert!(party.me() == fixture.schemes[1].me() && party.sign(b"new").is_none());
}

#[test]
fn a_restarted_signer_gives_the_same_bytes() {
    let sign = || mocks::parties::<RustCrypto, _>(&mut test_rng(), b"chain", 4).0.schemes[3].sign(b"body");
    assert_eq!(sign().unwrap(), sign().unwrap());
}

static SIGNED: AtomicUsize = AtomicUsize::new(0);
static CHECKED: AtomicUsize = AtomicUsize::new(0);

/// Counts calls.
#[derive(Clone, Debug)]
struct Counting;

impl Backend for Counting {
    type Secret = <Plain as Backend>::Secret;
    type Public = <Plain as Backend>::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        Plain::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        Plain::expand(key)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        SIGNED.fetch_add(1, SeqCst);
        Plain::sign(secret, message)
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        CHECKED.fetch_add(1, SeqCst);
        Plain::verify(public, message, signature)
    }
}

#[test]
fn work_is_not_repeated() {
    let rng = &mut test_rng();
    let fixture = mocks::simplex::<Counting, _>(rng, b"chain", 4);
    let p = proposal(5, 1);
    let subject = Subject::Notarize { proposal: &p };
    let counts = || (SIGNED.load(SeqCst), CHECKED.load(SeqCst));
    let all = votes(&fixture.schemes, subject);
    assert_eq!(counts(), (8, 4));
    assert_eq!(votes(&fixture.schemes, subject), all);
    assert_eq!(counts(), (8, 4));

    // Member 0 has its own vote and has checked that of member 1, so one check is left.
    let node = &fixture.schemes[0];
    assert!(node.verify_attestation(rng, subject, &all[1], &Sequential));
    assert_eq!(counts().1, 5);
    assert!(node.verify_certificate(rng, subject, &assemble(node, &all).unwrap(), &Sequential));
    assert_eq!(counts().1, 6);

    // Sixteen entries are kept for a member, and the next one drops the oldest.
    for (view, checks) in [(20, 0), (21, 1)] {
        for p in (6..=view).map(|view| proposal(view, 1)) {
            let later = Subject::Notarize { proposal: &p };
            assert!(node.verify_attestation(
                rng,
                later,
                &fixture.schemes[1].sign(later).unwrap(),
                &Sequential
            ));
        }
        let before = counts().1;
        assert!(node.verify_attestation(rng, subject, &all[1], &Sequential));
        assert_eq!(counts().1 - before, checks);
    }
}

#[test]
fn items_and_attestations_are_apart() {
    let rng = &mut test_rng();
    let (parties, _) = mocks::parties::<RustCrypto, _>(rng, b"chain", 7);
    let voters = parties.verifier.voters().clone();
    let with = |purpose| mocks::wrap(parties.clone(), move |party| aggregation::Scheme::new(party, purpose));
    let (attest, items) = (with(Purpose::Attest), with(Purpose::Item));
    let item = Item { height: Height::new(9), digest: Digest48([5; 48]) };
    let acks: Vec<_> = attest.schemes.iter().map(|s| s.sign(&item).unwrap()).collect();
    let certificate = assemble(&attest.verifier, &acks).unwrap();
    assert!(attest.verifier.verify_certificate(rng, &item, &certificate, &Sequential));
    assert!(!items.verifier.verify_certificate(rng, &item, &certificate, &Sequential));
    let later = Item { height: Height::new(10), digest: item.digest };
    assert!(!attest.verifier.verify_certificate(rng, &later, &certificate, &Sequential));

    // Single acknowledgements: a good one, one on another item, and one moved to another signer.
    let mut mixed = acks[..3].to_vec();
    mixed[1] = attest.schemes[1].sign(&later).unwrap();
    mixed[2].signer = Participant::new(3);
    let verdicts = mixed.iter().map(|a| attest.verifier.verify_attestation(rng, &item, a, &Sequential));
    assert_eq!(verdicts.collect::<Vec<_>>(), [true, false, false]);
    let sorted = attest.verifier.verify_attestations(rng, &item, mixed, &Sequential);
    assert_eq!(sorted.invalid, [Participant::new(1), Participant::new(3)]);

    let acks: Vec<_> = items.schemes.iter().map(|s| s.sign(&item).unwrap()).collect();
    let on_item = assemble(&items.verifier, &acks).unwrap();
    assert!(list::check(voters.committee(), voters.domain(), &vote::item(9, &[5; 48]), 5, on_item.bytes()));

    // A server cuts the list to f + 1 for a client that asks no more.
    let short = list::shorten(7, 5, 3, certificate.bytes()).unwrap();
    let body = vote::attestation(9, &[5; 48]);
    assert!(list::check(voters.committee(), voters.domain(), &body, 3, &short));
    assert!(List::new(short.into()).is_none());
}

#[test]
fn the_hasher_and_the_codecs_hold() {
    let mut hasher = Shake48::default();
    hasher.update(b"ab").update(b"c");
    let (mut hasher, digest) = hasher.finalize();
    assert_eq!(digest, Shake48::hash(&[b"a", b"bc"]));
    assert_eq!(digest.0, hash::data(b"abc"));
    hasher.update(b"abc");
    assert_eq!(hasher.finalize().1, digest);
    assert_eq!(Digest48::decode(digest.encode()).unwrap(), digest);

    let key = VoteSecret::<RustCrypto>::from_seed(&[1; 32]).public().clone();
    assert_eq!(chain_scheme::VoteKey::decode(key.encode()).unwrap(), key);
    assert!(chain_scheme::VoteKey::decode(key.encode().slice(1..)).is_err());
    assert!(Signature::decode(Bytes::from(vec![0; SIGNATURE])).is_ok());
    assert!(Signature::decode(Bytes::from(vec![0; SIGNATURE - 1])).is_err());
}
