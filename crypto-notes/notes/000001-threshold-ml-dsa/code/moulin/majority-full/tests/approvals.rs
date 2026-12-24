//! What binds an operator's word and a user's trust to one committee, key and title. Each refusal stands beside a
//! case that passes.
mod support;

use std::sync::Arc;

use harness::Meter;
use mldsa::Set;
use moulin_majority_full::signer::*;
use support::{Group, Honest, Memory, Node, Tap, encode, parts};

fn keyed(name: &str) -> (Group, GroupKey) {
    let mut group = Group::replayable(3, 4, name);
    let key = group.key(&mut Meter::new(4));
    (group, key)
}

fn certificate(key: &GroupKey) -> Signature {
    Signature::received(parts(&key.to_stored())[2].to_vec())
}

/// This report, as sent by each of these parties.
fn sent(report: &Report, parties: &[u8]) -> Vec<(u8, Report)> {
    parties.iter().map(|&party| (party, report.clone())).collect()
}

fn kept(key: &GroupKey) -> Kept {
    Kept::new(key.committee().hash(), *key.key_hash(), key.committee().title())
}

/// Three values that each differ from those of the key in one place.
fn not_kept(key: &GroupKey) -> [Kept; 3] {
    let (committee, tr, title) = (key.committee().hash(), *key.key_hash(), key.committee().title());
    let other = Title::of(b"another use").unwrap();
    [Kept::new([0; 64], tr, title), Kept::new(committee, [0; 64], title), Kept::new(committee, tr, other)]
}

fn word(key: &GroupKey, new: &Committee) -> [u8; 64] {
    resharing_word(&new.title(), &key.committee().hash(), &new.hash(), key.key_hash())
}

/// What one cheater can make alone: a report on a key of its own under any name and origin, with its certificate.
fn forged(committee: &Committee, name: &[u8; 64], origin: &[u8]) -> (Report, Signature) {
    let (mut public, mut secret, mut t1) = ([0; 1952], [0; 4032], [[0; 256]; 6]);
    assert!(mldsa::keygen(Set::MlDsa65, &[9; 32], &mut public, &mut secret));
    let rho = mldsa::encode::pk_decode(Set::MlDsa65, &public, &mut t1);
    let mut t = vec![0; 6 * 256 * 23 / 8];
    for (i, high) in t1.as_flattened().iter().enumerate() {
        (0..23)
            .for_each(|bit| t[(23 * i + bit) / 8] |= ((high << 13 >> bit & 1) as u8) << ((23 * i + bit) % 8));
    }
    let report = Report::received(encode(&[&committee.hash(), name, &rho, &t, VERSION, origin]));
    let reported = Reported::on(committee, &report).expect("the form of a report");
    let signer = mldsa::SigningKey::expand(Set::MlDsa65, &secret).unwrap();
    let (mu, mut signature) =
        (mldsa::hash::mu_internal(&signer.tr(), reported.holding().as_bytes()), [0; 3309]);
    assert!(signer.sign_mu(&mu, &[0; 32], &mut signature));
    (report, Signature::received(signature.to_vec()))
}

#[test]
fn trust_needs_equal_reports_of_t_distinct_parties() {
    let (group, key) = keyed("trust");
    let (committee, title, report) = (&group.committee, group.committee.title(), key.report());
    let trust =
        |reports: &[(u8, Report)], certificate| GroupKey::trust(committee, reports, certificate, &title);
    let (own, (lie, false_certificate)) = (certificate(&key), forged(committee, key.name(), b""));
    assert_eq!(trust(&sent(&report, &[1, 2, 4]), &own).unwrap().public_key(), key.public_key());
    for few in [&[1, 2][..], &[2, 2, 2], &[1, 2, 5], &[0, 1, 2]] {
        assert_eq!(trust(&sent(&report, few), &own).err(), Some(Error::ReportsDisagree), "{few:?}");
    }
    // A cheater's own key passes on t reports alone, so the count is what keeps it out.
    assert!(trust(&sent(&lie, &[1, 2, 3]), &false_certificate).is_ok());
    let mixed = [sent(&lie, &[1]), sent(&report, &[2, 3])].concat();
    assert_eq!(trust(&mixed, &false_certificate).err(), Some(Error::ReportsDisagree));
    let outvoted = [sent(&lie, &[1]), sent(&report, &[2, 3, 4])].concat();
    assert_eq!(trust(&outvoted, &own).unwrap().public_key(), key.public_key());
    assert_eq!(trust(&outvoted, &false_certificate).err(), Some(Error::CertificateFalse));
    let other = Title::of(b"another use").unwrap();
    let titled = GroupKey::trust(committee, &sent(&report, &[1, 2, 3]), &own, &other);
    assert_eq!(titled.err(), Some(Error::NotMeant));
}

#[test]
fn a_reshared_key_must_name_the_trusted_key_and_its_sharing() {
    let (mut old, key) = keyed("origin");
    let mut new = old.replayable_later(3, 3, "origin new");
    let reports = old.reshare(&mut Meter::new(7), &key, &[1, 2, 3], &mut new, &mut Honest).unwrap();
    let moved = new.certify(&reports, Some(&key));
    let (committee, title, own) = (&new.committee, new.committee.title(), certificate(&moved));
    assert!(GroupKey::reshared(committee, &reports, &own, &key, &title).is_ok());
    // The moved key file holds the same key under another name than the origin that the reports give.
    let origin = GroupKey::reshared(committee, &reports, &own, &moved, &title);
    assert_eq!(origin.err(), Some(Error::ReportsDisagree));
    let (lie, false_certificate) = forged(committee, moved.name(), key.name());
    let other = GroupKey::reshared(committee, &sent(&lie, &[1, 2, 3]), &false_certificate, &key, &title);
    assert_eq!(other.err(), Some(Error::ReportsDisagree));
    assert_eq!(GroupKey::trust(committee, &reports, &own, &title).err(), Some(Error::ReportsDisagree));
    // Each of the two committees must bear the title.
    let other = Title::of(b"another use").unwrap();
    let retitled = |committee: &Committee| {
        Committee::new(3, 32, &Vec::from_iter(committee.keys()), committee.label(), &other).unwrap()
    };
    let new_differs = GroupKey::reshared(&retitled(committee), &reports, &own, &key, &title);
    assert_eq!(new_differs.err(), Some(Error::NotMeant));
    let (lie, false_certificate) = forged(&retitled(&old.committee), key.name(), b"");
    let trusted =
        GroupKey::trust(&retitled(&old.committee), &sent(&lie, &[1, 2, 3]), &false_certificate, &other)
            .unwrap();
    assert_eq!(GroupKey::reshared(committee, &reports, &own, &trusted, &title).err(), Some(Error::NotMeant));
}

#[test]
fn a_party_that_has_stored_its_share_approves_no_further_joining() {
    let (mut old, key) = keyed("taken");
    let mut new = old.replayable_later(3, 3, "taken new");
    let (from, to) = (old.committee.hash(), new.committee.clone());
    assert_eq!(new.nodes[0].signer.approve_joining(&key, &from, &to, &word(&key, &to), 1), Ok(()));
    old.reshare(&mut Meter::new(7), &key, &[1, 2, 3], &mut new, &mut Honest).unwrap();
    let signer = &mut new.nodes[0].signer;
    let again = signer.approve_joining(&key, &from, &to, &word(&key, &to), 1);
    assert_eq!((again, signer.resharings_left(&key, &to)), (Err(Error::KeyShareNameTaken), [0, 1]));
}

#[test]
fn an_approval_of_key_generation_names_the_committee_and_the_title() {
    let mut group = Group::replayable(3, 4, "generation");
    let (hash, title, other) = (group.committee.hash(), group.committee.title(), Title::from_bytes([0; 64]));
    let (_, task) = Session::key_generation(&group.committee).unwrap();
    let signer = &mut group.nodes[0].signer;
    assert_eq!(signer.approve_key_generation(&[0; 64], &title), Err(Error::NotMeant));
    assert_eq!(signer.approve_key_generation(&hash, &other), Err(Error::NotMeant));
    assert_eq!(signer.key_generations_left(), 0);
    (0..2).for_each(|_| signer.approve_key_generation(&hash, &title).unwrap());
    assert_eq!(signer.key_generations_left(), 2);
    // A key generation names no stored share, so its last part must be empty.
    let mut named = parts(task.as_bytes());
    named[5] = &[0; 64];
    let refused = signer.start(&Task::received(encode(&named))).err();
    assert_eq!((refused, signer.key_generations_left()), (Some(Error::TaskRefused(Refusal::Form)), 2));
    assert!(signer.start(&Task::received(encode(&parts(task.as_bytes())))).is_ok());
    assert_eq!(signer.key_generations_left(), 1);
}

#[test]
fn approvals_of_messages_and_reports_name_the_key_that_the_party_holds() {
    let (mut group, key) = keyed("messages");
    let (message, report) = (Message::new(b"", b"text").unwrap(), key.report());
    let (lie, false_certificate) = forged(&group.committee, key.name(), b"");
    let title = group.committee.title();
    let false_key =
        GroupKey::trust(&group.committee, &sent(&lie, &[1, 2, 3]), &false_certificate, &title).unwrap();
    let signer = &mut group.nodes[0].signer;
    for other in not_kept(&key) {
        assert_eq!(signer.approve(&key, &other, &message), Err(Error::NotMeant));
        assert_eq!(signer.vouch(&report, &other), Err(Error::NotMeant));
    }
    assert_eq!(signer.approve(&false_key, &kept(&false_key), &message), Err(Error::KeyNotHeld));
    assert_eq!(signer.vouch(&lie, &kept(&false_key)), Err(Error::KeyNotHeld));
    assert!(
        signer.withdraw(&message).is_empty() && signer.withdraw_vouches().is_empty(),
        "nothing was approved"
    );
    assert_eq!(signer.approve(&key, &kept(&key), &message), Ok(()));
    assert_eq!(signer.vouch(&report, &kept(&key)).as_ref(), Ok(key.holding()));
}

/// Turns the last bit of what party 1 gets in reply to this round.
struct LastTag(usize);

impl Tap for LastTag {
    fn replied(&mut self, round: usize, to: Party, _: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        if round == self.0 && matches!(to, Party::Old(1) | Party::New(1)) {
            *private.last_mut().unwrap() ^= 1;
        }
    }
}

/// The reports that the parties hold, and what each answers to the word to vouch, before and after a restart.
fn vouched(group: &mut Group) -> [Vec<Result<(), &'static str>>; 2] {
    let report = group.nodes.iter_mut().find_map(|node| node.report.take()).expect("a party reports");
    let tr = Reported::on(&group.committee, &report).unwrap().claimed_hash();
    let kept = Kept::new(group.committee.hash(), tr, group.committee.title());
    [false, true].map(|restart| {
        if restart {
            group.restart(|_| support::fresh());
        }
        let vouch =
            |node: &mut Node| node.signer.vouch(&report, &kept).map(|_| ()).map_err(|error| error.name());
        group.nodes.iter_mut().map(vouch).collect()
    })
}

#[test]
fn a_party_vouches_only_once_the_last_echo_has_passed() {
    let mut old = Group::replayable(3, 4, "marks");
    let failed = loop {
        match old.generate(&mut Meter::new(4), &mut LastTag(28)).expect_err("party 1 refuses").error {
            Error::KeyRefused => {}
            error => break error,
        }
    };
    assert_eq!(failed, Error::EchoFailed);
    assert!(old.disks.iter().all(|disk| !disk.lacks(&old.committee.hash())), "all parties have stored");
    let due = vec![Err("NoMark"), Ok(()), Ok(()), Ok(())];
    assert_eq!(vouched(&mut old), [due.clone(), due.clone()]);
    let (mut old, key) = keyed("marks of a move");
    let mut new = old.replayable_later(3, 4, "marks new");
    let failed = old.reshare(&mut Meter::new(8), &key, &[1, 2, 3], &mut new, &mut LastTag(7));
    assert_eq!(failed.expect_err("party 1 refuses").error, Error::EchoFailed);
    assert_eq!(vouched(&mut new), [due.clone(), due]);
}

/// A disk that takes this many files and confirms no further one.
struct Full(Memory, usize);

impl Disk for Full {
    fn read(&self, name: &[u8; 64]) -> Option<Secret<Vec<u8>>> {
        self.0.read(name)
    }
    fn lacks(&self, name: &[u8; 64]) -> bool {
        self.0.lacks(name)
    }
    fn create(&self, name: &[u8; 64], bytes: &[u8]) -> bool {
        self.0.0.lock().unwrap().len() < self.1 && self.0.create(name, bytes)
    }
}

#[test]
fn no_report_comes_before_the_mark_is_stored() {
    for room in [1, 2] {
        let mut group = Group::replayable(3, 3, "room for a mark");
        let disk = Arc::new(Full(Memory::default(), room));
        group.nodes[0].signer =
            Signer::new(&group.seeds[0], &group.committee, disk.clone(), support::fixed("room".into()), 0);
        let ended = loop {
            match group.generate(&mut Meter::new(3), &mut Honest).map_err(|failure| failure.error) {
                Err(Error::KeyRefused) => {}
                ended => break ended.map(|reports| reports.len()).map_err(|error| error.name()),
            }
        };
        assert_eq!(ended, if room == 1 { Err("MarkNotStored") } else { Ok(3) });
        assert!(group.nodes[0].report.is_none() && !disk.lacks(&group.committee.hash()));
    }
}

/// Before party 1 gets the last reply of key generation, its share is removed (0), spoiled (1) or replaced by that of
/// party 2 (2).
struct Lost([Arc<Memory>; 2], usize);

impl Tap for Lost {
    fn replied(&mut self, round: usize, to: Party, _: &mut Arc<Vec<u8>>, _: &mut Vec<u8>) {
        if (round, to) == (28, Party::Old(1)) {
            let mut files = self.0[0].0.lock().unwrap();
            match self.1 {
                0 => files.clear(),
                1 => files.values_mut().for_each(|file| file[100] ^= 1),
                _ => files.iter_mut().for_each(|(name, file)| *file = self.0[1].read(name).unwrap()),
            }
        }
    }
}

#[test]
fn no_mark_is_written_unless_the_own_share_stands() {
    for kind in 0..3 {
        let mut group = Group::replayable(3, 3, "lost share");
        let mut lost = Lost([0, 1].map(|i| group.disks[i].clone()), kind);
        let ended = loop {
            match group.generate(&mut Meter::new(3), &mut lost).map_err(|failure| failure.error) {
                Err(Error::KeyRefused) => {}
                ended => break ended.map(|reports| reports.len()),
            }
        };
        assert_eq!(ended, Err(Error::MarkNotStored));
        assert_eq!(group.disks[0].0.lock().unwrap().len(), kind.min(1));
    }
}

#[test]
fn other_bytes_under_the_name_of_a_mark_are_no_mark() {
    let (mut group, key) = keyed("damaged mark");
    let name: [u8; 64] = key.holding().as_bytes()[1..].try_into().unwrap();
    assert_eq!(&group.disks[0].read(&name).expect("a mark")[..], key.holding().as_bytes());
    assert_eq!(
        key.holding().as_bytes()[..9],
        [255, 79, 121, 2, 107, 22, 171, 33, 77],
        "the form of marks stays"
    );
    for damaged in [Vec::new(), vec![0; 65], name.to_vec()] {
        group.disks[0].0.lock().unwrap().insert(name, Secret::new(damaged));
        let vouched = group.nodes[0].signer.vouch(&key.report(), &kept(&key));
        assert_eq!(vouched.map_err(|error| error.name()), Err("NoMark"));
    }
    let message = Message::new(b"", b"text").unwrap();
    assert_eq!(group.nodes[0].signer.approve(&key, &kept(&key), &message), Ok(()), "the share still signs");
}

#[test]
fn a_withdrawn_approval_opens_no_signing_session() {
    let (mut group, key) = keyed("withdrawn");
    let message = Message::new(b"", b"text").unwrap();
    let mut batch = group.preprocess(&mut Meter::new(4), &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
    let (held, signer) = (group.nodes[0].batch.unwrap(), &mut group.nodes[0].signer);
    signer.approve(&key, &kept(&key), &message).unwrap();
    signer.vouch(&key.report(), &kept(&key)).unwrap();
    let mut open = |signer: &mut Signer, signed: &dyn Signed| {
        let (_, opening) = batch.signing::<Vec<Signature>>(1, signed).unwrap();
        signer.open_signing(held, &opening).map(|started| started.0)
    };
    let (on_report, on_message) = (open(signer, key.holding()).unwrap(), open(signer, &message).unwrap());
    assert_eq!(signer.withdraw_vouches(), [*key.name()]);
    assert_eq!(
        signer.disclose(on_report).err(),
        Some(Error::NoSuchRun),
        "the session on the report is dropped"
    );
    assert_eq!(open(signer, key.holding()), Err(Error::Unapproved));
    assert!(signer.withdraw_vouches().is_empty());
    assert_eq!(signer.withdraw(&message), [*key.name()], "the message was still approved");
    assert_eq!(signer.disclose(on_message).err(), Some(Error::NoSuchRun));
    assert_eq!(open(signer, &message), Err(Error::Unapproved));
}

#[test]
fn approvals_of_a_resharing_name_both_committees_and_the_key() {
    let (mut old, key) = keyed("moving");
    let mut new = old.replayable_later(3, 3, "moving new");
    let (from, to, keys) =
        (old.committee.hash(), new.committee.clone(), Vec::from_iter(new.committee.keys()));
    let same_label = Committee::new(3, 32, &keys, old.committee.label(), &to.title()).unwrap();
    let other_title = Committee::new(3, 32, &keys, to.label(), &Title::from_bytes([0; 64])).unwrap();
    let cases = [
        (from, &same_label, word(&key, &same_label), 1, Error::BadResharing),
        (from, &other_title, word(&key, &other_title), 1, Error::BadResharing),
        (from, &to, word(&key, &to), 0, Error::BadResharing),
        (from, &to, word(&key, &same_label), 1, Error::WordDiffers),
        (to.hash(), &to, word(&key, &to), 1, Error::NotMeant),
    ];
    let (giver, taker) = (&mut old.nodes[0].signer, &mut new.nodes[0].signer);
    for (from, to, word, runs, error) in cases {
        assert_eq!(giver.approve_resharing(&key, &from, to, &word, runs), Err(error));
        assert_eq!(taker.approve_joining(&key, &from, to, &word, runs), Err(error));
    }
    for to in [&same_label, &other_title] {
        assert_eq!(Session::resharing(&key, &[1, 2, 3], to).err(), Some(Error::BadResharing));
    }
    assert_eq!(taker.approve_resharing(&key, &from, &to, &word(&key, &to), 1), Err(Error::KeyNotHeld));
    let (_, task) = Session::resharing(&key, &[1, 2, 3], &to).unwrap();
    let unapproved = Some(Error::TaskRefused(Refusal::NotApproved));
    assert_eq!((giver.start(&task).err(), taker.join(&task).err()), (unapproved, unapproved));
    assert_eq!(giver.approve_resharing(&key, &from, &to, &word(&key, &to), 1), Ok(()));
    assert_eq!(taker.approve_joining(&key, &from, &to, &word(&key, &to), 1), Ok(()));
    assert_eq!((giver.resharings_left(&key, &to), taker.resharings_left(&key, &to)), ([1, 0], [0, 1]));
    // A second key file under the same name is refused while runs are left for the first.
    let (lie, false_certificate) = forged(&old.committee, key.name(), b"");
    let false_key =
        GroupKey::trust(&old.committee, &sent(&lie, &[1, 2, 3]), &false_certificate, &to.title()).unwrap();
    let second = taker.approve_joining(&false_key, &from, &to, &word(&false_key, &to), 1);
    assert_eq!(second, Err(Error::OtherKeyFile));
    assert!(giver.start(&task).is_ok() && taker.join(&task).is_ok());
    assert_eq!((giver.start(&task).err(), taker.join(&task).err()), (unapproved, unapproved));
}

#[test]
fn hashes_of_unread_files_equal_those_of_read_ones() {
    let (group, key) = keyed("hashes");
    let (committee, stored) = (&group.committee, key.to_stored());
    assert_eq!(Committee::hash_of(committee.as_bytes()), committee.hash());
    assert_ne!(Committee::hash_of(&committee.as_bytes()[1..]), committee.hash());
    assert_eq!(GroupKey::fingerprint_of(&stored), key.fingerprint());
    assert_eq!(key.report().fingerprint(committee), key.fingerprint());
    assert_ne!(GroupKey::fingerprint_of(&stored[1..]), key.fingerprint());
    assert!(GroupKey::from_stored(&stored).is_ok());
    let file = parts(&stored);
    let other = Group::replayable(3, 4, "another committee").committee;
    for bad in [&encode(&file[..2]), &encode(&[other.as_bytes(), file[1], file[2]]), &stored[1..].to_vec()] {
        assert_eq!(GroupKey::from_stored(bad).err(), Some(Error::BadKeyFile));
    }
}

/// Splits the first element of DER into its tag, its content and the bytes after it.
fn element(der: &[u8]) -> (u8, &[u8], &[u8]) {
    let (length, rest) = match der[1] {
        0x82 => (u16::from_be_bytes([der[2], der[3]]) as usize, &der[4..]),
        short => (short as usize, &der[2..]),
    };
    (der[0], &rest[..length], &rest[length..])
}

#[test]
fn the_public_key_in_der_has_the_form_of_rfc_9881() {
    let (_, key) = keyed("der");
    let der = key.public_key().to_der();
    let (0x30, info, []) = element(&der) else { panic!("one sequence") };
    let (0x30, algorithm, rest) = element(info) else { panic!("the algorithm comes first") };
    // id-ml-dsa-65 is 2.16.840.1.101.3.4.3.18, with no parameters.
    let id = [2 * 40 + 16, 0x80 | (840 >> 7) as u8, (840 & 127) as u8, 1, 101, 3, 4, 3, 18];
    assert_eq!(element(algorithm), (6, &id[..], &[][..]));
    assert_eq!(element(rest), (3, &[&[0][..], key.public_key().as_bytes()].concat()[..], &[][..]));
}
