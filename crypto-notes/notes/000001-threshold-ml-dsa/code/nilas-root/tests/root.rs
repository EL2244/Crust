//! Both formats under three roots, and X.509 under three more. Each refusal has a twin that passes.
mod common;

use common::nilas_run::{Live, World};
use common::{
    Format, Graupel, Gyre, Moulin, MoulinUnaided, NOW, Rime, Root, Single, anchor, approver, validates,
};
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, bench};
use mldsa::Set;
use nilas::certificate::{Certified, Terms};
use nilas::{Abort, PK_LEN};
use nilas_root::{Approver, Policy, free, plain, x509};

fn start(label: &'static str) -> (World, Meter, Live, Vec<u8>) {
    let mut world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed(label));
    let mut meter = Meter::new(4);
    let mut live = world.keygen(&mut meter, &[0, 2]).unwrap();
    let signature = world.sign(&mut meter, &mut live, b"", b"m").unwrap();
    (world, meter, live, signature)
}

#[test]
fn each_root_certifies_in_both_formats() {
    let (world, mut meter, live, signature) = start("both");
    let rime = Rime::new(&mut meter, &world.list, 2, 3, world.seeds).unwrap();
    let moulin = Moulin::new(&mut meter, &world.list, (3, 3), 4, 4, "both");
    let single = Single::new(&mut meter, &world.list, 3, world.seeds);
    let roots: [Box<dyn Root>; 3] = [Box::new(single), Box::new(rime), Box::new(moulin)];
    for mut root in roots {
        let pk = root.public_key();
        let credential =
            root.certify(&mut meter, Format::Plain, &live.certificate, &live.certificate).unwrap();
        let key = plain::check(Set::MlDsa65, &pk, &credential).unwrap();
        let certificate =
            root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
        for (now, inside) in [(99, false), (100, true), (200, true), (201, false)] {
            assert_eq!(key.verify(now, b"", b"m", &signature), inside);
            assert_eq!(validates(&pk, &certificate, now, b"m", &signature), inside);
        }
        assert!(
            !key.verify(150, b"", b"n", &signature) && !validates(&pk, &certificate, 150, b"n", &signature)
        );
    }
}

#[test]
fn approvers_refuse_false_vouches_other_lists_and_other_strings() {
    let (mut world, mut meter, live, _) = start("approver");
    let other = world.keygen(&mut meter, &[0, 1]).unwrap();
    let mut forged = live.certificate.clone();
    *forged.last_mut().unwrap() ^= 1;
    let foreign = start("foreign").2.certificate;
    let rime = Rime::new(&mut meter, &world.list, 2, 3, world.seeds).unwrap();
    let roots: [Box<dyn Root>; 2] =
        [Box::new(rime), Box::new(Moulin::new(&mut meter, &world.list, (3, 3), 4, 4, "approver"))];
    for mut root in roots {
        for format in [Format::Plain, Format::X509] {
            assert!(root.certify(&mut meter, format, &other.certificate, &other.certificate).is_ok());
            for shown in [&forged, &foreign, &other.certificate] {
                assert!(root.certify(&mut meter, format, &live.certificate, shown).is_err());
            }
        }
    }
    let approver = approver(&world.list);
    assert_eq!(approver.plain(&foreign, NOW).err(), Some(Abort::Vouch));
    assert_eq!(approver.plain(&[], NOW).err(), Some(Abort::Malformed));
}

#[test]
fn verifiers_refuse_altered_credentials_and_other_roots() {
    let (world, mut meter, live, signature) = start("verifier");
    let mut root = Single::new(&mut meter, &world.list, 3, world.seeds);
    let other = Single::new(&mut meter, &world.list, 3, Seeds::Fixed("other")).public_key();
    let pk = root.public_key();
    let credential = root.certify(&mut meter, Format::Plain, &live.certificate, &live.certificate).unwrap();
    let certificate = root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
    assert_eq!((credential.len(), certificate.len()), (5342, 5659));
    assert!(plain::check(Set::MlDsa65, &other, &credential).is_err());
    assert!(!validates(&other, &certificate, 150, b"m", &signature));
    for at in (0..5342).step_by(97) {
        let (mut a, mut b) = (credential.clone(), certificate.clone());
        (a[at], b[at]) = (a[at] ^ 1, b[at] ^ 1);
        assert!(plain::check(Set::MlDsa65, &pk, &a).is_err() && !validates(&pk, &b, 150, b"m", &signature));
    }
    for len in [0, 64, 2016, 2032, 2033, 5341] {
        assert!(plain::check(Set::MlDsa65, &pk, &credential[..len]).is_err());
    }
    let longer = [&credential[..], &[0]].concat();
    assert!(plain::check(Set::MlDsa65, &pk, &credential).is_ok());
    assert_eq!(plain::check(Set::MlDsa65, &pk, &longer).err(), Some(Abort::Vouch));
}

#[test]
fn a_signature_under_a_free_context_is_no_credential() {
    let (world, _, live, _) = start("free");
    let root = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa87, &[1; 32]);
    let string = approver(&world.list).plain(&live.certificate, NOW).unwrap();
    let passes = |ctx: &[u8]| {
        plain::check(Set::MlDsa87, &root.public_key(), &plain::credential(&string, &root.sign(ctx, &string)))
            .is_ok()
    };
    assert!(passes(&plain::CONTEXT) && !passes(b"") && !passes(b"nilas-root/other"));
    assert!(
        free(b"nilas-root")
            && free(b"other/nilas-root/")
            && !free(b"nilas-root/")
            && !free(b"")
            && !free(&plain::CONTEXT)
    );
    assert!(free(b"x") && free(&[1; 255]) && !free(&[1; 256]));
}

#[test]
fn the_key_of_the_root_is_no_certified_key() {
    use harness::stock::{Set as Stock, Signer};
    let (root, leaf) =
        (Signer::from_seed(Stock::MlDsa65, &[1; 32]), Signer::from_seed(Stock::MlDsa65, &[2; 32]));
    let mut near = root.public_key();
    *near.last_mut().unwrap() ^= 1;
    for ctx in [&plain::CONTEXT[..], &plain::FLURRY, &plain::RANGE_KEYS] {
        let refusal = |pk: Vec<u8>| {
            let terms = Terms { not_before: 0, not_after: 10, note: vec![] };
            let string = plain::string(&Certified { list: [7; 64], signers: vec![], pk, terms });
            let credential = plain::credential(&string, &root.sign(ctx, &string));
            plain::check_under(ctx, Set::MlDsa65, &root.public_key(), &credential).err()
        };
        assert_eq!(refusal(root.public_key()), Some(Abort::Malformed));
        assert_eq!((refusal(leaf.public_key()), refusal(near.clone())), (None, None));
    }
    let top = anchor(&root.public_key());
    for form in [x509::string, x509::flurry_string, x509::range_keys_string] {
        let terms = || Terms { not_before: 0, not_after: 10, note: vec![] };
        let refusal =
            |pk| form(&top, &Certified { list: [7; 64], signers: vec![], pk, terms: terms() }).err();
        assert_eq!(refusal(root.public_key()), Some(Abort::Malformed));
        assert_eq!((refusal(leaf.public_key()), refusal(near.clone())), (None, None));
    }
}

#[test]
fn members_who_vouch_for_the_key_of_the_root_get_no_certificate() {
    use harness::stock::{Set as Stock, Signer};
    use nilas::certificate::{VOUCH, head, statement};
    let members = [1, 2, 3].map(|i| Signer::from_seed(Stock::MlDsa65, &[i; 32]));
    let list = nilas::list::List::encode(Set::MlDsa65, 2, 1000, &members.each_ref().map(Signer::public_key));
    let [root, other] = [4, 5].map(|i| Signer::from_seed(Stock::MlDsa65, &[i; 32]));
    let (pk, terms) = (root.public_key(), Terms { not_before: 100, not_after: 200, note: vec![] });
    let said = statement(&nilas::list::List::decode(&list).unwrap(), &[1, 2], &pk, &terms);
    let vouched =
        [head(&[1, 2], &pk, &terms), members[0].sign(&VOUCH, &said), members[1].sign(&VOUCH, &said)].concat();
    assert_eq!(approver(&list).x509(&anchor(&pk), &vouched, NOW).err(), Some(Abort::Malformed));
    // Under another root the same vouches pass, and a stock validator reads no more than this.
    let top = anchor(&other.public_key());
    let string = approver(&list).x509(&top, &vouched, NOW).unwrap();
    let certificate = x509::certificate(&top, &string, &other.sign(b"", &string));
    assert!(validates(&other.public_key(), &certificate, NOW, b"m", &root.sign(b"", b"m")));
    // The control: the validator takes the root's own key, if the root signs a string that holds it.
    let near = [&pk[..PK_LEN - 1], &[!pk[PK_LEN - 1]]].concat();
    let mut string =
        x509::string(&anchor(&pk), &Certified { list: [7; 64], signers: vec![], pk: near.clone(), terms })
            .unwrap();
    let at = string.windows(PK_LEN).position(|w| w == near).unwrap();
    string[at..at + PK_LEN].copy_from_slice(&pk);
    let certificate = x509::certificate(&anchor(&pk), &string, &root.sign(b"", &string));
    assert!(validates(&pk, &certificate, NOW, b"m", &root.sign(b"", b"m")));
    // The anchor's own certificate is no path for it.
    assert!(!validates(&pk, &anchor(&pk).certificate(), NOW, b"m", &root.sign(b"", b"m")));
}

#[test]
fn dates_and_names_reach_a_stock_validator() {
    let root = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &[2; 32]);
    let leaf = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &[3; 32]);
    let (pk, signature) = (root.public_key(), leaf.sign(b"", b"m"));
    let string = |not_before, not_after, note: &[u8]| {
        let terms = Terms { not_before, not_after, note: note.to_vec() };
        x509::string(
            &anchor(&pk),
            &Certified { list: [7; 64], signers: vec![], pk: leaf.public_key(), terms },
        )
    };
    // Leap days, the ends of years, the change of format in 2050 and the last second that a certificate holds.
    let days = [0, 951_782_400, 1_709_251_199, 1_735_689_599, 2_524_607_999, 2_524_608_000, 4_107_542_400];
    for first in days.into_iter().chain((0..60).map(|k| k * 4_200_000_017)) {
        for last in [first, first + 86_399, 253_402_300_799] {
            let string = string(first, last, b"").unwrap();
            let certificate = x509::certificate(&anchor(&pk), &string, &root.sign(b"", &string));
            let at = |now| validates(&pk, &certificate, now, b"m", &signature);
            assert!(at(first) && at(last) && !at(last + 1) && (first == 0 || !at(first - 1)));
        }
    }
    let holds = |at, date: &[u8]| string(at, at, b"").unwrap().windows(date.len()).any(|w| w == date);
    assert!(
        holds(2_524_607_999, b"\x17\x0d491231235959Z") && holds(2_524_608_000, b"\x18\x0f20500101000000Z")
    );
    let string_named = string(0, 10, b"signer.example.org").unwrap();
    let named = x509::certificate(&anchor(&pk), &string_named, &root.sign(b"", &string_named));
    assert!(!validates(&pk, &named, 5, b"m", &signature), "a key with a name does not sign documents");
    let named = rustls_pki_types::CertificateDer::from(named);
    let named = webpki::EndEntityCert::try_from(&named).unwrap();
    let fits = |host: &'static str| named.verify_is_valid_for_subject_name(&host.try_into().unwrap()).is_ok();
    assert!(fits("signer.example.org") && !fits("other.example.org"));

    assert_eq!([string(1, 0, b"").err(), string(0, 253_402_300_800, b"").err()], [Some(Abort::Terms); 2]);
    let long = |last: usize| [&[b'a'; 63][..], &[b'b'; 63], &[b'c'; 63], &vec![b'd'; last]].join(&b'.');
    let odd = ["*.a.org", "a.org.", ".a.org", "a..org", "A.org", "-a.org", "a-.org", "a.org-", "a b"];
    for bad in odd.into_iter().chain(["10.0.0.1", "0x7f000001", "1.0x1"]) {
        assert!(string(0, 1, bad.as_bytes()).is_err(), "{bad}");
    }
    assert!(string(0, 1, b"1.a-b.x9").is_ok() && string(0, 1, &[b'a'; 63]).is_ok());
    assert!(string(0, 1, &[b'a'; 64]).is_err() && string(0, 1, &long(62)).is_err());
    assert!(string(0, 1, &long(61)).is_ok() && x509::Anchor::new(Set::MlDsa87, &pk).is_err());
}

#[test]
fn a_certified_key_cannot_certify() {
    let signer = |seed| harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &[seed; 32]);
    let (root, leaf, below) = (signer(1), signer(2), signer(3));
    let issue = |issuer: &harness::stock::Signer, subject: Vec<u8>| {
        let terms = Terms { not_before: 0, not_after: 10, note: vec![] };
        let top = anchor(&issuer.public_key());
        let string =
            x509::string(&top, &Certified { list: [7; 64], signers: vec![], pk: subject, terms }).unwrap();
        (top, string)
    };
    // The holder of the leaf key signs a certificate that names the leaf's subject as its issuer.
    let (top, string) = issue(&root, leaf.public_key());
    let middle = x509::certificate(&top, &string, &root.sign(b"", &string));
    let (own, forged) = issue(&leaf, below.public_key());
    let place = |s: &[u8], from| from + s[from..].windows(3).position(|w| w == [0x55, 0x04, 46]).unwrap() - 8;
    let issuer = place(&forged, 0);
    let subject = place(&forged, issuer + 12) - 3;
    let mut body = [&forged[4..issuer], &forged[subject..subject + 145], &forged[issuer + 45..]].concat();
    body.splice(0..0, [0x30, 0x82, (body.len() >> 8) as u8, body.len() as u8]);
    let last = x509::certificate(&own, &body, &leaf.sign(b"", &body));

    use rustls_pki_types::{CertificateDer, UnixTime};
    let (top, last) = (CertificateDer::from(top.certificate()), CertificateDer::from(last));
    let anchors = [webpki::anchor_from_trusted_cert(&top).unwrap()];
    let (now, usage) = (
        UnixTime::since_unix_epoch(std::time::Duration::from_secs(5)),
        webpki::KeyUsage::required(&common::DOCUMENT_SIGNING),
    );
    let (algorithms, middle) = ([webpki::aws_lc_rs::ML_DSA_65], [CertificateDer::from(middle)]);
    let last = webpki::EndEntityCert::try_from(&last).unwrap();
    let verdict = last.verify_for_usage(&algorithms, &anchors, &middle, now, usage, None, None);
    assert_eq!(verdict.err(), Some(webpki::Error::EndEntityUsedAsCa));
}

#[test]
fn approvers_refuse_a_list_in_which_a_key_stands_twice() {
    let (world, ..) = start("twice");
    let made = |list: &[u8]| Approver::new(list, Policy { longest: 1, skew: 1, suffix: vec![] }).err();
    let mut twice = world.list.clone();
    twice.copy_within(11..11 + 1952, 11 + 1952);
    assert_eq!((made(&world.list), made(&twice)), (None, Some(Abort::Malformed)));
}

#[test]
fn approvers_hold_terms_against_their_policy() {
    let (world, _, live, _) = start("policy");
    // The key is valid from 100 to 200, with an empty note.
    let passes = |longest, skew, suffix: &[u8], now| {
        let policy = Policy { longest, skew, suffix: suffix.to_vec() };
        let approver = Approver::new(&world.list, policy).unwrap();
        let plain = approver.plain(&live.certificate, now).map(|_| ());
        assert_eq!(approver.x509(&anchor(&[0; 1952]), &live.certificate, now).map(|_| ()), plain);
        plain
    };
    for now in [90, 100, 110] {
        assert_eq!(passes(100, 10, b"", now), Ok(()));
    }
    for now in [0, 89, 111, u64::MAX] {
        assert_eq!(passes(100, 10, b"", now), Err(Abort::Terms));
    }
    assert_eq!(passes(99, 10, b"", 100), Err(Abort::Terms));
    let policy = Policy { longest: u64::MAX, skew: u64::MAX, suffix: vec![] };
    let dates = |not_before, not_after| policy.allows(&Terms { not_before, not_after, note: vec![] }, 0);
    assert!(dates(1, 1) && !dates(2, 1));
    assert_eq!(passes(100, 10, b".example.org", 100), Err(Abort::Terms));
}

#[test]
fn long_names_and_a_larger_root_validate() {
    use harness::stock::{Set as Stock, Signer};
    use rustls_pki_types::{CertificateDer, UnixTime};
    use webpki::aws_lc_rs::ML_DSA_87;
    let (root, leaf) =
        (Signer::from_seed(Stock::MlDsa87, &[1; 32]), Signer::from_seed(Stock::MlDsa65, &[2; 32]));
    let top = x509::Anchor::new(Set::MlDsa87, &root.public_key()).unwrap();
    let own = CertificateDer::from(top.certificate());
    let anchors = [webpki::anchor_from_trusted_cert(&own).unwrap()];
    let with = |note: Vec<u8>, pk| {
        let terms = Terms { not_before: 0, not_after: 10, note };
        x509::string(&top, &Certified { list: [7; 64], signers: vec![], pk, terms })
    };
    for len in 1..=253 {
        let name: Vec<u8> = (0..len).map(|i| if i % 50 == 49 && i + 1 < len { b'.' } else { b'a' }).collect();
        let string = with(name.clone(), leaf.public_key()).unwrap();
        let certificate = CertificateDer::from(x509::certificate(&top, &string, &root.sign(b"", &string)));
        let parsed = webpki::EndEntityCert::try_from(&certificate).unwrap();
        let (now, usage) = (UnixTime::since_unix_epoch(Default::default()), webpki::KeyUsage::server_auth());
        assert!(parsed.verify_for_usage(&[ML_DSA_87], &anchors, &[], now, usage, None, None).is_ok());
        let name = String::from_utf8(name).unwrap();
        assert!(parsed.verify_is_valid_for_subject_name(&name.as_str().try_into().unwrap()).is_ok());
    }
    assert!(with(vec![], root.public_key()).is_err());
}

#[test]
fn three_more_roots_sign_certificates_that_validate() {
    let (world, mut meter, live, signature) = start("more roots");
    let gyre = Gyre::new(&mut meter, &world.list, 3, 4, world.seeds);
    let graupel = Graupel::clear(&mut meter, &world.list, 2, 3, world.seeds);
    let moulin = MoulinUnaided::new(&mut meter, &world.list, 2, 3, world.seeds);
    let roots: [Box<dyn Root>; 3] = [Box::new(gyre), Box::new(graupel), Box::new(moulin)];
    for mut root in roots {
        let mut meter = Meter::new(4);
        let certificate =
            root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
        assert!(validates(&root.public_key(), &certificate, NOW, b"m", &signature));
    }
}

#[test]
fn a_root_on_rime_stops_at_a_stuck_source() {
    for stuck in [false, true] {
        let (world, mut meter, live, _) = start("stuck");
        let mut root = Rime::new(&mut meter, &world.list, 2, 3, world.seeds).unwrap();
        root.stuck = stuck;
        let made = root.certify(&mut meter, Format::Plain, &live.certificate, &live.certificate);
        assert_eq!(made.err().map(|e| e.contains("Refused")), stuck.then_some(true));
    }
}

#[test]
fn a_root_on_rime_draws_other_nonces_under_another_hedge() {
    let transcript = |hedge| {
        let (world, mut meter, live, _) = start("hedge");
        let mut root = Rime::new(&mut meter, &world.list, 2, 3, world.seeds).unwrap();
        let mut meter = Meter::new(3).with_transcript();
        root.hedge = hedge;
        root.certify(&mut meter, Format::Plain, &live.certificate, &live.certificate).unwrap();
        meter.transcript()
    };
    assert!(transcript("one") == transcript("one") && transcript("one") != transcript("other"));
}

#[test]
fn the_meter_counts_each_key_and_the_coordinator_of_each_root() {
    let (world, _, live, _) = start("counts");
    let (list, seeds) = (&world.list, world.seeds);
    let mut forged = live.certificate.clone();
    *forged.last_mut().unwrap() ^= 1;
    type Make<'a> = &'a dyn Fn(&mut Meter) -> Box<dyn Root>;
    let roots: [Make; 6] = [
        &|meter| Box::new(Single::new(meter, list, 3, seeds)),
        &|meter| Box::new(Graupel::clear(meter, list, 2, 3, seeds)),
        &|meter| Box::new(Rime::new(meter, list, 2, 3, seeds).unwrap()),
        &|meter| Box::new(Moulin::new(meter, list, (3, 3), 4, 4, "counts")),
        &|meter| Box::new(Gyre::new(meter, list, 3, 4, seeds)),
        &|meter| Box::new(MoulinUnaided::new(meter, list, 2, 3, seeds)),
    ];
    for (k, make) in roots.into_iter().enumerate() {
        let mut meter = Meter::new(4);
        let mut root = make(&mut meter);
        let counts = meter.of(Phase::Keygen);
        assert_eq!([root.generated(), counts.begun > 0, counts.sent[0] > 0], [k >= 2; 3]);
        // A key of either Moulin signs for itself.
        let signs = [Phase::Offline, Phase::Online].map(|phase| meter.of(phase).sent[0] > 0);
        assert_eq!(signs, [k == 3 || k == 5; 2]);
        assert_eq!(root.stock() > 0, k == 2 || k == 4);
        assert!(bench::rows("root", &Setting::new(2, 3, 1), &[meter]).iter().any(|row| row.what == "store"));
        // With a false proposal the coordinator does nothing but form it.
        let mut meter = Meter::new(4);
        assert!(root.certify(&mut meter, Format::X509, &forged, &live.certificate).is_err());
        assert!(meter.of(Phase::Keygen).coordinator_cpu > 0.0);
    }
    // A batch counts where attempts are left for later keys.
    assert!(Moulin::new(&mut Meter::new(4), list, (3, 3), 4, 1, "counts").stock() > 0);
    let mut meter = Meter::new(1);
    Format::Plain.credential(&mut meter, &[], b"string", b"signature");
    assert!(meter.of(Phase::Keygen).coordinator_cpu > 0.0);
}

#[test]
fn the_meter_carries_the_reports_of_a_key_and_its_certificate() {
    let (world, ..) = start("report");
    let run = |(t, n)| {
        let (mut meter, (note, seen)) = (Meter::new(n).with_transcript(), std::sync::mpsc::channel());
        meter.tamper(move |hop, message| {
            note.send((hop.phase, hop.party, hop.from_party, message.len())).unwrap();
            Some(message)
        });
        Moulin::new(&mut meter, &world.list, (t, n), 4, 4, "report");
        let seen: Vec<_> = seen.try_iter().collect();
        for i in 0..n {
            assert!(seen.contains(&(Phase::Keygen, i, true, 4_602)), "a report");
            assert!(seen.contains(&(Phase::Online, i, false, 3_309)), "the certificate");
        }
        (meter.of(Phase::Offline).sent.iter().filter(|&&sent| sent > 0).count(), meter.transcript())
    };
    assert_eq!(run((3, 3)), run((3, 3)));
    assert!(run((7, 10)).0 > 7, "a packed batch takes more than t parties");
}

#[test]
fn a_party_of_majority_moulin_stores_its_key_file_and_what_an_approval_reads() {
    let (world, mut meter, ..) = start("stored");
    Moulin::new(&mut meter, &world.list, (3, 3), 4, 4, "stored");
    let rows = bench::rows("root", &Setting::new(3, 3, 1), &[meter]);
    let store = rows.iter().find(|row| row.what == "store").unwrap().value as usize;
    // Share, mark, host seed, key file and three digests.
    assert_eq!(store, 29_488 + 65 + 128 + 12_723 + 192);
}

#[test]
fn the_meter_times_the_keys_of_a_record_under_gyre() {
    let (world, ..) = start("record");
    let (mut meter, (note, seen)) = (Meter::new(4), std::sync::mpsc::channel());
    meter.tamper(move |hop, message| {
        note.send(hop.step).unwrap();
        Some(message)
    });
    Gyre::new(&mut meter, &world.list, 3, 4, world.seeds);
    assert_eq!(seen.recv(), Ok(2), "identity keys and link keys are made before the first message");
}

#[test]
fn the_meter_counts_the_single_root_and_its_coordinator_apart() {
    let (world, _, live, _) = start("apart");
    let mut meter = Meter::new(4);
    let mut root = Single::new(&mut meter, &world.list, 3, world.seeds);
    root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
    let counts = meter.of(Phase::Keygen);
    assert_eq!(counts.sent, [0, 0, 0, 3309]);
    // The coordinator tests two vouches, as the root does before it signs.
    assert!(counts.coordinator_cpu > 0.05 * counts.cpu[3] && counts.wall > counts.cpu[3]);
}

#[test]
fn names_are_held_against_the_suffix() {
    let mut world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("names"));
    world.terms.note = b"badexample.org".to_vec();
    let live = world.keygen(&mut Meter::new(3), &[0, 1]).unwrap();
    let passes = |suffix: &str| {
        let policy = Policy { longest: 100, skew: 0, suffix: suffix.into() };
        Approver::new(&world.list, policy).unwrap().plain(&live.certificate, NOW).is_ok()
    };
    assert!(passes(".org") && passes("badexample.org"));
    assert!(!passes(""), "a list with no name certifies no name");
    assert!(
        !passes("example.org") && !passes(".example.org") && !passes(".net") && !passes("xadexample.org")
    );
    let policy = Policy { longest: 1, skew: 0, suffix: b".a.org".to_vec() };
    let allows = |note: &[u8]| policy.allows(&Terms { not_before: 0, not_after: 1, note: note.to_vec() }, 0);
    assert!(allows(b"b.a.org") && !allows(b"b.org\0.a.org") && !allows(b"b.org/.a.org"));
    assert!(!allows(b"a.org") && !allows(b"org"), "a name shorter than the suffix");
    assert!(allows(b"xn--b.a.org") && !allows(b"b.a.org.net") && !allows(b"b.a.orh"));
    // Bytes that equal the suffix need not be a name.
    let same = |suffix: &[u8], note: &[u8]| {
        let policy = Policy { longest: 1, skew: 0, suffix: suffix.to_vec() };
        policy.allows(&Terms { not_before: 0, not_after: 1, note: note.to_vec() }, 0)
    };
    assert!(same(b"Pay 1", b"Pay 1") && same(&[b'.'; 255], &[b'.'; 255]) && !same(b"Pay 1", b"pay 1"));
    let long =
        |n: usize| [&[b'a'; 63][..], &[b'b'; 63], &[b'c'; 63], &vec![b'd'; n - 198], b"a.org"].join(&b'.');
    assert!(long(253).len() == 253 && allows(&long(253)) && !allows(&long(254)));
}

#[test]
fn each_byte_is_held_against_its_place_in_a_name() {
    let fits = |note: &[u8]| {
        let terms = Terms { not_before: 0, not_after: 1, note: note.to_vec() };
        let key = Certified { list: [7; 64], signers: vec![], pk: vec![0; 1952], terms };
        x509::string(&anchor(&[1; 1952]), &key).is_ok()
    };
    for x in 0..=255u8 {
        let (letter, digit) = (x.is_ascii_lowercase(), x.is_ascii_digit());
        assert_eq!(fits(&[x, b'a']), letter, "{x} first in the last label");
        assert_eq!(fits(&[x, b'a', b'.', b'a']), letter || digit, "{x} first in another label");
        assert_eq!(fits(&[b'a', x, b'a']), letter || digit || x == b'-' || x == b'.', "{x} inside");
        assert_eq!(fits(&[b'a', x]), letter || digit, "{x} last");
    }
}

#[test]
fn contexts_bear_the_names_of_the_specification() {
    let contexts: [&[u8]; 3] = [&plain::CONTEXT, &plain::FLURRY, &plain::RANGE_KEYS];
    assert_eq!(contexts, [&b"nilas-root/certificate"[..], b"nilas-root/flurry", b"nilas-root/range-keys"]);
    for at in 0..plain::CONTEXT.len() {
        let mut near = plain::CONTEXT;
        near[at] ^= 1;
        assert_eq!((free(&near), plain::reserved(&near)), (at < 11, at >= 11));
    }
}

#[test]
fn both_formats_name_the_list_of_the_approver() {
    let (world, mut meter, live, _) = start("named");
    let list = nilas::list::List::decode(&world.list).unwrap().hash;
    let mut root = Single::new(&mut meter, &world.list, 3, world.seeds);
    let credential = root.certify(&mut meter, Format::Plain, &live.certificate, &live.certificate).unwrap();
    let key = plain::check(Set::MlDsa65, &root.public_key(), &credential).unwrap();
    assert!(key.list == list && key.signers.is_empty() && key.pk == live.key.public_key());
    assert_eq!(key.terms.encode(), world.terms.encode());
    let certificate = root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
    let digits: String = list.iter().map(|x| format!("{x:02x}")).collect();
    assert!(certificate.windows(128).any(|w| w == digits.as_bytes()));
}

#[test]
fn both_formats_carry_the_name_of_a_key() {
    let mut world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("carried"));
    world.terms.note = b"b.a.org".to_vec();
    let live = world.keygen(&mut Meter::new(3), &[0, 1]).unwrap();
    let policy = Policy { longest: 100, skew: 0, suffix: b".a.org".to_vec() };
    let approver = Approver::new(&world.list, policy).unwrap();
    let root = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &[1; 32]);
    let string = approver.plain(&live.certificate, NOW).unwrap();
    let credential = plain::credential(&string, &root.sign(&plain::CONTEXT, &string));
    let key = plain::check(Set::MlDsa65, &root.public_key(), &credential).unwrap();
    assert_eq!(key.terms.encode(), world.terms.encode());
    let top = anchor(&root.public_key());
    assert_eq!(approver.x509(&top, &live.certificate, NOW), Ok(x509::string(&top, &key).unwrap()));
}

#[test]
fn a_root_of_each_set_certifies_a_key_that_signs() {
    use harness::stock::{Set as Stock, Signer};
    use rustls_pki_types::{CertificateDer, UnixTime};
    use webpki::aws_lc_rs::{ML_DSA_44, ML_DSA_65, ML_DSA_87};
    let leaf = Signer::from_seed(Stock::MlDsa65, &[2; 32]);
    let key = |pk| {
        let terms = Terms { not_before: 0, not_after: 10, note: vec![] };
        Certified { list: [7; 64], signers: vec![], pk, terms }
    };
    let (good, signature) = (key(leaf.public_key()), leaf.sign(b"", b"m"));
    for (stock, set, algorithm) in [
        (Stock::MlDsa44, Set::MlDsa44, ML_DSA_44),
        (Stock::MlDsa65, Set::MlDsa65, ML_DSA_65),
        (Stock::MlDsa87, Set::MlDsa87, ML_DSA_87),
    ] {
        let root = Signer::from_seed(stock, &[1; 32]);
        let pk = root.public_key();
        let string = plain::string(&good);
        let credential = plain::credential(&string, &root.sign(&plain::CONTEXT, &string));
        assert!(plain::check(set, &pk, &credential).unwrap().verify(5, b"", b"m", &signature));

        let top = x509::Anchor::new(set, &pk).unwrap();
        let own = CertificateDer::from(top.certificate());
        let anchors = [webpki::anchor_from_trusted_cert(&own).unwrap()];
        let string = x509::string(&top, &good).unwrap();
        let certificate = CertificateDer::from(x509::certificate(&top, &string, &root.sign(b"", &string)));
        let parsed = webpki::EndEntityCert::try_from(&certificate).unwrap();
        let now = UnixTime::since_unix_epoch(Default::default());
        let usage = webpki::KeyUsage::required(&common::DOCUMENT_SIGNING);
        assert!(parsed.verify_for_usage(&[algorithm], &anchors, &[], now, usage, None, None).is_ok());
        assert!(parsed.verify_signature(ML_DSA_65, b"m", &signature).is_ok());

        for more in [0, 1, 2] {
            let other = |len: usize| vec![0; len + more - 1];
            let refused = |kind| (more != 1).then_some(kind);
            assert_eq!(x509::Anchor::new(set, &other(pk.len())).err(), refused(Abort::Malformed));
            assert_eq!(x509::string(&top, &key(other(1952))).err(), refused(Abort::Terms));
        }
    }
}

#[test]
fn kinds_of_keys_are_kept_apart() {
    use harness::stock::{Set as Stock, Signer};
    let (root, leaf) =
        (Signer::from_seed(Stock::MlDsa65, &[1; 32]), Signer::from_seed(Stock::MlDsa65, &[2; 32]));
    let terms = Terms { not_before: 0, not_after: 10, note: vec![] };
    let (pk, key) =
        (root.public_key(), Certified { list: [7; 64], signers: vec![], pk: leaf.public_key(), terms });
    let contexts: [&[u8]; 3] = [&plain::CONTEXT, &plain::FLURRY, &plain::RANGE_KEYS];
    for signed in contexts {
        let credential = plain::credential(&plain::string(&key), &root.sign(signed, &plain::string(&key)));
        for read in contexts {
            assert_eq!(plain::check_under(read, Set::MlDsa65, &pk, &credential).is_ok(), read == signed);
        }
        assert!(!free(signed));
    }
    // A signature that needs no approver, or one of the other format, is no credential.
    for ctx in [&b""[..], b"flurry", b"nilas-root", b"nilas-root/", b"nilas-root/other"] {
        let credential = plain::credential(&plain::string(&key), &root.sign(ctx, &plain::string(&key)));
        let refusal = plain::check_under(ctx, Set::MlDsa65, &pk, &credential).err();
        assert_eq!(refusal, (ctx.len() < 11).then_some(Abort::Malformed));
        assert_eq!(plain::reserved(ctx), ctx.len() >= 11);
    }
    let forms = [x509::string, x509::flurry_string, x509::range_keys_string];
    for (form, unit) in forms.into_iter().zip([None, Some(&b"flurry"[..]), Some(b"range-keys")]) {
        let string = form(&anchor(&pk), &key).unwrap();
        let certificate = x509::certificate(&anchor(&pk), &string, &root.sign(b"", &string));
        assert!(validates(&pk, &certificate, 5, b"m", &leaf.sign(b"", b"m")));
        let at = string[..400].windows(3).position(|w| w == [0x55, 0x04, 11]);
        assert_eq!(at.map(|at| &string[at + 5..at + 5 + string[at + 4] as usize]), unit);
    }
}
