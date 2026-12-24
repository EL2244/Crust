//! Light clients and judges of chain-core, against keys that are copied, leaked, planted or used by other services.
//!
//! Keys and signatures are ML-DSA-65 through chain-scheme. Consensus is ideal here: honest members sign votes and
//! attestations for the headers of one true chain alone. The rules are those of specs/simplex-lists.md, sections 2,
//! 3, 5 and 7. The variants votes-turn-height, votes-turn-count, votes-few-attestations and votes-no-index each change
//! one line of chain-core.

use chain_attacks::played;
use chain_core::{
    Digest, KEY, NONE, SIGNATURE,
    client::Client,
    committee::{faults, quorum},
    evidence, hash,
    header::{Header, domain_after, epoch},
    list,
    vote::{self, Proposal, Subject},
};
use chain_scheme::{Digest48, Party, Plain, VoteSecret, Voters, aggregation};
use commonware_consensus::{aggregation::types::Item, types::Height};
use commonware_cryptography::{
    Signer, Verifier as _,
    certificate::{Scheme, Verifier},
    ed25519::{PrivateKey, PublicKey, certificate::mocks::participants},
};
use commonware_parallel::Sequential;
use commonware_utils::{iter::NonEmpty, ordered::Map, test_rng};
use mldsa::{Set, SigningKey};

const LENGTH: u64 = 10;

fn seed(term: &str, i: usize) -> [u8; 32] {
    harness::seed::fixed(term, i as u64)
}

/// A term: its turn, and the seed of the key that is listed at each place.
struct Term {
    names: Map<PublicKey, PrivateKey>,
    seeds: Vec<[u8; 32]>,
    turn: Header,
    voters: Voters<PublicKey, Plain>,
}

impl Term {
    /// The term that a turn above "parent" opens, or genesis.
    fn open(parent: Option<&Header>, seeds: Vec<[u8; 32]>) -> Term {
        let names = participants(&mut test_rng(), seeds.len() as u32);
        let keys = seeds.iter().map(|seed| VoteSecret::<Plain>::from_seed(seed).public().clone()).collect();
        let members = Map::from_parts(names.keys().clone(), keys).unwrap();
        let next = Voters::<_, Plain>::new(NONE, &members).unwrap().committee().digest();
        let turn = match parent {
            Some(parent) => Header { next, ..child(parent, b"turn") },
            None => Header { height: 0, parent: NONE, domain: NONE, next, body: hash::data(b"launch") },
        };
        Term { voters: Voters::named_by(&turn, &members).unwrap(), names, seeds, turn }
    }

    /// The first term, with a key of its own at each place.
    fn first(n: usize) -> Term {
        Term::open(None, (0..n).map(|i| seed("first", i)).collect())
    }

    fn client(&self) -> Client {
        Client::start(LENGTH, &self.turn, &self.voters.committee().encode()).unwrap()
    }

    /// Whoever holds the key at place i.
    fn party(&self, i: usize) -> Party<PublicKey, Plain> {
        let who = self.names.keys().get(i).unwrap();
        Party::signer(self.voters.clone(), who, VoteSecret::from_seed(&self.seeds[i])).unwrap()
    }

    fn sign(&self, i: usize, body: &[u8]) -> Vec<u8> {
        self.party(i).sign(body).unwrap().1.as_ref().to_vec()
    }

    /// A list of the given signatures at the given places.
    fn list(&self, signed: &[(usize, Vec<u8>)]) -> Vec<u8> {
        let who: Vec<usize> = signed.iter().map(|s| s.0).collect();
        let head = list::encode_head(self.seeds.len(), &who).unwrap();
        signed.iter().fold(head, |out, s| [out, s.1.clone()].concat())
    }

    fn signed_by(&self, who: impl IntoIterator<Item = usize>, body: &[u8]) -> Vec<u8> {
        self.list(&who.into_iter().map(|i| (i, self.sign(i, body))).collect::<Vec<_>>())
    }

    /// Whether two rival notarize votes with these signatures are evidence against place i.
    fn framed(&self, i: usize, sign: impl Fn(&[u8]) -> Vec<u8>) -> &'static str {
        let vote =
            |byte| Subject::Notarize(Proposal { epoch: 0, view: 3, parent: 2, payload: vec![byte; 48] });
        let (a, b, domain) = (vote(1), vote(2), self.voters.domain());
        let (x, y) = (sign(&vote::body(&a)), sign(&vote::body(&b)));
        let passes = evidence::check(self.voters.committee(), domain, i, &a, &x, &b, &y);
        if passes { "an honest party is named" } else { "nobody is named" }
    }
}

fn child(parent: &Header, body: &[u8]) -> Header {
    let (height, domain) = (parent.height + 1, domain_after(parent));
    Header { height, parent: parent.digest(), domain, next: NONE, body: hash::data(body) }
}

/// A header that no honest member has voted for.
fn false_header(term: &Term, height: u64) -> Header {
    Header { height, ..child(&term.turn, b"false") }
}

fn attest(header: &Header) -> Vec<u8> {
    vote::attestation(header.height, &header.digest())
}

/// The header, proposed in view 1 of its epoch.
fn proposal(header: &Header) -> Proposal {
    Proposal { epoch: epoch(LENGTH, header.height), view: 1, parent: 0, payload: header.digest().to_vec() }
}

fn finalize(header: &Header) -> Vec<u8> {
    vote::body(&Subject::Finalize(proposal(header)))
}

fn taken(yes: bool) -> &'static str {
    if yes { "a client takes a false header" } else { "refused" }
}

/// The first term ends in a turn, which a quorum attests. Members 0 to f erase. The other keys are corrupt or are
/// read later, and f + 1 of them attest a header far above the turn to a client that lags.
fn turn_after_a_false_step(n: usize) -> String {
    let (first, f) = (Term::first(n), faults(n));
    let below = (1..LENGTH - 1).fold(first.turn.clone(), |at, _| child(&at, b"true"));
    let second = Term::open(Some(&below), (0..n).map(|i| seed("second", i)).collect());
    let proof = first.signed_by(0..quorum(n), &attest(&second.turn));
    let (mut client, high) = (first.client(), false_header(&first, 1_000_000));
    let stepped = client.step_attested(&high, f + 1, &first.signed_by(n - f - 1..n, &attest(&high)));
    let turned = client.turn(&second.turn, &proof, &second.voters.committee().encode());
    format!("{}, then {} the true turn", taken(stepped), if turned { "takes" } else { "refuses" })
}

#[test]
fn a_false_step_and_the_turn() {
    for n in [4, 7] {
        let wanted = "a client takes a false header, then takes the true turn";
        played(&format!("{n} members, late reads"), &turn_after_a_false_step(n), wanted);
    }
}

#[test]
fn f_attestations() {
    for n in [4, 7] {
        let (term, f) = (Term::first(n), faults(n));
        let header = false_header(&term, 1);
        let gave = term.client().step_attested(&header, f, &term.signed_by(0..f, &attest(&header)));
        played(&format!("{n} members, f corrupt attest"), taken(gave), "refused");
    }
}

/// The keys of some members sign for the true turn and for a turn of their own, by attestations or by finalize votes
/// of one view. Two keys of four can be read late, once two others are erased. Three are past each bound, so that
/// play drops no rule and shows a limit. The judge tries both signatures of each member under each kind of vote.
fn false_turn(keys: usize, body: fn(&Header) -> Vec<u8>) -> String {
    let first = Term::first(4);
    let below = (1..LENGTH - 1).fold(first.turn.clone(), |at, _| child(&at, b"true"));
    let [real, rival] =
        ["second", "thief"].map(|t| Term::open(Some(&below), (0..4).map(|i| seed(t, i)).collect()));
    // A place whose key the adversary lacks shows what its member signed on the true turn.
    let sign = |i| (i, first.sign(i, &body(if i < keys { &rival.turn } else { &real.turn })));
    let next = rival.voters.committee().encode();
    let list = |count: usize| first.list(&(0..count).map(sign).collect::<Vec<_>>());
    let entered = (1..=4).any(|count| first.client().turn(&rival.turn, &list(count), &next));
    let named = (0..keys).filter(|&i| {
        let (x, y) = (first.sign(i, &body(&real.turn)), first.sign(i, &body(&rival.turn)));
        [Subject::Notarize, Subject::Finalize].iter().any(|kind| {
            let (a, b) = (kind(proposal(&real.turn)), kind(proposal(&rival.turn)));
            evidence::check(first.voters.committee(), first.voters.domain(), i, &a, &x, &b, &y)
        })
    });
    let client = if entered { "a client enters the false term" } else { "refused" };
    format!("{client}, evidence names {}", named.count())
}

#[test]
fn a_false_turn_leaves_no_evidence() {
    played("two keys of four attest a false turn", &false_turn(2, attest), "refused, evidence names 0");
    let entered = "a client enters the false term, evidence names 0";
    played("three keys of four attest a false turn", &false_turn(3, attest), entered);
    played("three keys of four finalize it", &false_turn(3, finalize), "refused, evidence names 3");
}

/// The last "copies" members are corrupt and list the key of member 0. The adversary holds no key unless this one
/// leaks, so it never knows more than f keys. It fills a list of f + 1 with all that it can sign, and else with what
/// member 0 or 1 signed on a true header.
fn copied(n: usize, copies: usize, leaks: bool) -> &'static str {
    let owner = |i| if i < n - copies { i } else { 0 };
    let term = Term::open(None, (0..n).map(|i| seed("first", owner(i))).collect());
    let (header, real) = (false_header(&term, 1), child(&term.turn, b"true"));
    let places = [0, 1].into_iter().take(faults(n) + 1 - copies).chain(n - copies..n);
    let sign = |i| match leaks && owner(i) == 0 {
        true => (i, term.sign(i, &attest(&header))),
        false => (i, term.sign(owner(i), &attest(&real))),
    };
    let bytes = term.list(&places.map(sign).collect::<Vec<_>>());
    taken(term.client().step_attested(&header, faults(n) + 1, &bytes))
}

#[test]
fn members_count_and_not_keys() {
    for (n, f) in [(4, 1), (7, 2)] {
        played(&format!("{n} members, f copies, no leak"), copied(n, f, false), "refused");
        played(&format!("{n} members, f - 1 copies, one leak"), copied(n, f - 1, true), "refused");
        played(
            &format!("{n} members, f copies, one leak"),
            copied(n, f, true),
            "a client takes a false header",
        );
    }
}

/// Member 3 lists the key of member 0, and shows the vote of member 0 at its own place.
#[test]
fn a_copied_key_silences_itself() {
    let term = Term::open(None, [0, 1, 2, 0].map(|i| seed("first", i)).to_vec());
    let header = child(&term.turn, b"true");
    let votes = [(0, 0), (1, 1), (3, 0)].map(|(place, by)| (place, term.sign(by, &finalize(&header))));
    let counts = term.client().finalized(&header, 1, 0, &term.list(&votes));
    played("a vote at the place of the copy", if counts { "counts twice" } else { "refused" }, "refused");
}

/// A rule on members: an entry needs the word of its party, a signature of the identity key on the vote key. The
/// parties of the first term have given their words on their own keys.
fn spoken_for(written: &Term) -> bool {
    let honest = Term::first(4);
    let word =
        |i: usize| honest.names.values()[i].sign(b"entry", &honest.voters.committee().members()[i].key);
    let entries = written.voters.committee().members().iter().zip(written.names.keys().iter());
    entries.enumerate().all(|(i, (entry, name))| name.verify(b"entry", &entry.key, &word(i)))
}

/// Whoever writes the committee lists a key of its own under the name of party 0, and signs twice under it.
fn planted(admits: fn(&Term) -> bool) -> &'static str {
    let written = Term::open(None, (0..4).map(|i| seed(if i == 0 { "thief" } else { "first" }, i)).collect());
    if admits(&written) {
        written.framed(0, |body| written.sign(0, body))
    } else {
        "the committee is refused"
    }
}

/// Duty 5 erases a key in memory and its stored seed at the end of the term. A thief comes later, and signs with what
/// is left. The bound on the age of evidence is a rule of the chain, and is not played here.
fn read_late(memory_erased: bool, seed_erased: bool) -> &'static str {
    let term = Term::first(4);
    let (secret, who) = (VoteSecret::<Plain>::from_seed(&term.seeds[0]), term.names.keys().get(0).unwrap());
    let process = Party::signer(term.voters.clone(), who, secret.clone()).unwrap();
    if memory_erased {
        secret.erase();
    }
    let stored = if seed_erased { [0; 32] } else { term.seeds[0] };
    let loaded = Party::signer(term.voters.clone(), who, VoteSecret::from_seed(&stored));
    term.framed(0, |body| {
        let signed = process.sign(body).or_else(|| loaded.as_ref()?.sign(body));
        signed.map_or(vec![0; SIGNATURE], |signed| signed.1.as_ref().to_vec())
    })
}

#[test]
fn evidence_names_a_party_that_did_not_vote() {
    assert!(spoken_for(&Term::first(4)));
    played("entries need the word of their party", planted(spoken_for), "the committee is refused");
    played("entries need no word", planted(|_| true), "an honest party is named");
    played("a read after the term, key and seed erased", read_late(true, true), "nobody is named");
    played("a read after the term, seed kept", read_late(true, false), "an honest party is named");
    played("a read after the term, key kept in memory", read_late(false, true), "an honest party is named");
}

/// What a service of the application signs under the vote key, on bytes that a user hands in.
#[derive(Clone, Copy)]
enum Service {
    /// A message under a context string of its own, as duty 1 allows.
    OwnContext,
    /// Any message under the empty context string.
    EmptyContext,
    /// A formatted message, as Sign_internal takes it.
    Formatted,
    /// The value mu.
    Mu,
}

/// Nobody is corrupt. A user asks the service at a quorum of members, and files the answers as finalize votes.
fn served(service: Service) -> &'static str {
    let term = Term::first(4);
    let header = false_header(&term, 1);
    let ask = |i: usize| {
        let wanted = vote::message(term.voters.domain(), i, &finalize(&header));
        let formatted = [&[0, 0], &wanted[..]].concat();
        let tr = mldsa::hash::tr(&term.voters.committee().members()[i].key);
        let (mut public, mut secret) = ([0; KEY], vec![0; Set::MlDsa65.sk_len()]);
        assert!(mldsa::keygen(Set::MlDsa65, &term.seeds[i], &mut public, &mut secret));
        let (key, mut out) = (SigningKey::expand(Set::MlDsa65, &secret).unwrap(), vec![0; SIGNATURE]);
        assert!(match service {
            Service::OwnContext => key.sign(b"service", &wanted, &[0; 32], &mut out),
            Service::EmptyContext => key.sign(b"", &wanted, &[0; 32], &mut out),
            Service::Formatted =>
                key.sign_mu(&mldsa::hash::mu_internal(&key.tr(), &formatted), &[0; 32], &mut out),
            Service::Mu => key.sign_mu(&mldsa::hash::mu_internal(&tr, &formatted), &[0; 32], &mut out),
        });
        (i, out)
    };
    taken(term.client().step(&header, 1, 0, &term.list(&[0, 1, 2].map(ask))))
}

#[test]
fn other_services_under_the_vote_key() {
    played("a service under its own context string", served(Service::OwnContext), "refused");
    for (name, service) in [
        ("any message under the empty context string", Service::EmptyContext),
        ("a formatted message", Service::Formatted),
        ("mu", Service::Mu),
    ] {
        played(&format!("a service that takes {name}"), served(service), "a client takes a false header");
    }
}

/// Two streams of items under one vote key, named by purposes of eight bytes. A quorum certifies a value in the first,
/// and the certificate is shown to a reader of the second, which forms the digest by the same rule.
fn streams(hashes_purpose: bool) -> &'static str {
    let term = Term::first(4);
    let item = |purpose: &[u8; 8]| {
        let purpose = if hashes_purpose { &purpose[..] } else { b"" };
        let digest: Digest = hash::data(&[purpose, b"a value that a user picks"].concat());
        Item { height: Height::new(5), digest: Digest48(digest) }
    };
    let scheme = |party| aggregation::Scheme::new(party, aggregation::Purpose::Item);
    let [first, second] = [(); 2].map(|_| scheme(Party::verifier(term.voters.clone())));
    let votes = (0..3).map(|i| scheme(term.party(i)).sign(&item(b"received")).unwrap());
    let certificate = first.assemble(NonEmpty::try_new(votes).unwrap(), &Sequential).unwrap();
    assert!(first.verify_certificate(&mut test_rng(), &item(b"received"), &certificate, &Sequential));
    let passes = second.verify_certificate(&mut test_rng(), &item(b"approved"), &certificate, &Sequential);
    if passes { "the second stream accepts it" } else { "refused" }
}

#[test]
fn two_streams_of_items() {
    played("the purpose is hashed", streams(true), "refused");
    played("no purpose is hashed", streams(false), "the second stream accepts it");
}
