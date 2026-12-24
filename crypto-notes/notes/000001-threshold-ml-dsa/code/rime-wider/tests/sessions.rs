//! Whole runs that end in stock verifiers, runs with a cheating signer or coordinator, and misuse of randomness.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use demo::ran;
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase, stock};
use mldsa::{Poly, PublicKey, Q, Set, ring};
use rime_wider::{Abort, Flagged, Group, HEAD, Heard, LONG_HEAD, Name, Revealed, Row, Session, Signer};

fn row(t: u16, n: u16) -> Row {
    Row::find(t, n, 0).unwrap()
}

#[test]
fn a_dealt_key_signs() {
    let row = row(7, 10);
    let (g, parties) = demo::keygen_dealt(&mut Meter::new(10), &row, Seeds::Fixed("dealt"), 0).unwrap();
    let s = demo::signer_set(&row, 3);
    let sig = (0..40u64)
        .find_map(|k| {
            demo::session(&mut Meter::new(10), &g, &parties, s, b"dealt", |i| fixed("d", 100 * k + i as u64))
                .unwrap()
        })
        .unwrap();
    stock::assert_verifies(g.public_key(), b"", b"dealt", &sig);
}

#[test]
fn signer_sets_sign() {
    for (t, n) in [(7, 10), (9, 13)] {
        let pk = demo::run(&mut Meter::new(usize::from(n)), &row(t, n), 3, Seeds::Fixed("sign")).unwrap();
        assert_eq!(pk.len(), 1952);
    }
    assert!(
        Row::find(8, 10, 0).is_none() && Row::find(9, 13, 5).is_none() && Row::find(17, 25, 30_000).is_some()
    );
}

#[test]
fn key_generation_counts_eight_rounds_and_a_last_delivery() {
    let mut meter = Meter::new(10);
    demo::keygen(&mut meter, &row(7, 10), Seeds::Fixed("rounds"), 0).unwrap();
    let counts = meter.of(Phase::Keygen);
    assert_eq!(counts.rounds, 8);
    // Each party received the entries of all eight rounds, so the last delivery is carried and its bytes count.
    assert!(counts.received.iter().all(|&bytes| bytes == counts.sent.iter().sum::<u64>()));
}

#[test]
fn three_of_twenty_five_sign_on_a_family_of_groups() {
    // A dealt key, of which the three signers alone load, each with the key check on all signer sets that hold it.
    let row = Row::find_form(2, 3, 25, 0, false).unwrap();
    let seeds: Vec<[u8; 64]> = (0..25).map(|i| fixed("family", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(rime_wider::enrol).collect();
    let (record, parcels) = rime_wider::deal(&row, &keys, &fixed("family/dealer", 0)).unwrap();
    let load = |i: usize| Signer::load(&row, &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap();
    let parties: Vec<Signer> = (0..3).map(load).collect();
    let (g, mut meter) = (parties[0].group(), Meter::new(25));
    let mut session =
        |k: u64| demo::session(&mut meter, g, &parties, 0b111, b"family", |i| fixed("f", 100 * k + i as u64));
    let sig = (0..40).find_map(|k| session(k).unwrap()).unwrap();
    stock::assert_verifies(g.public_key(), b"", b"family", &sig);
}

type Change = fn(&mut Vec<u8>);

const NAME: Name = [7; 16];

/// A run at 7 of 10 in which a change meets each message of the given phase and step, to or from party 2, which
/// signs in the first signer set.
fn altered(phase: Phase, step: usize, from_party: bool, change: Change) -> Result<Vec<u8>, String> {
    let mut meter = Meter::new(10);
    meter.tamper(move |hop, mut message| {
        if hop.phase == phase && hop.step == step && hop.party == 1 && hop.from_party == from_party {
            change(&mut message);
        }
        Some(message)
    });
    demo::run(&mut meter, &row(7, 10), 1, Seeds::Fixed("altered"))
}

#[test]
fn each_change_ends_in_its_refusal() {
    use Phase::{Keygen, Offline, Online};
    let cases: [(Phase, usize, bool, Change, &str); 42] = [
        // Key generation: a changed entry fails the relay's test, and a changed reply that of the party. Nobody is
        // named.
        (Keygen, 0, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 0, true, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 0, true, |m| *m.last_mut().unwrap() ^= 1, "Nobody"),
        (Keygen, 0, true, |m| m.push(0), "Nobody"),
        (Keygen, 1, false, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 1, false, |m| m.push(0), "Malformed"),
        (Keygen, 1, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 1, true, |m| *m.last_mut().unwrap() ^= 1, "Nobody"),
        (Keygen, 2, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 2, true, |m| *m.last_mut().unwrap() ^= 1, "Nobody"),
        (Keygen, 3, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 4, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 4, true, |m| *m.last_mut().unwrap() ^= 1, "Nobody"),
        (Keygen, 5, true, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 6, true, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 7, true, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 2, false, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 3, false, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 4, false, |m| m[0] ^= 1, "Nobody"),
        (Keygen, 5, false, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 6, false, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 7, false, |m| m[100] ^= 1, "Nobody"),
        (Keygen, 8, false, |m| m[100] ^= 1, "Nobody"),
        (Offline, 0, true, |m| m.push(0), "Party(2)"),
        (Offline, 0, true, |m| m[HEAD] ^= 1, "Refused"),
        (Online, 0, false, |m| m[HEAD + 8 + 64] ^= 1, "Refused"),
        (Online, 0, false, |m| m[HEAD] ^= 1, "Refused"),
        // A set of six that keeps the party's place.
        (Online, 0, false, |m| m[HEAD] ^= 64, "Refused"),
        (Online, 0, false, |m| m.push(0), "Malformed"),
        (Online, 0, false, |m| m.truncate(1000), "Malformed"),
        (Online, 0, true, |m| m[LONG_HEAD + 47] ^= 1, "Party(2)"),
        (Online, 0, true, |m| m.push(0), "Party(2)"),
        (Online, 1, false, |m| m.push(0), "Malformed"),
        (Online, 1, true, |m| m.push(0), "Party(2)"),
        (Online, 2, true, |m| m.push(0), "Party(2)"),
        (Online, 1, false, |m| m[LONG_HEAD] ^= 1, "Coordinator"),
        (Online, 1, false, |m| m[LONG_HEAD + 48] ^= 1, "Coordinator"),
        (Online, 2, false, |m| *m = [&m[..LONG_HEAD], &[100, 0]].concat(), "Malformed"),
        (Online, 2, true, |m| m[LONG_HEAD..LONG_HEAD + 3].fill(255), "Party(2)"),
        // The request of Commit names the group, and a reply of nothing but its head names its sender.
        (Offline, 0, false, |m| m[15] ^= 1, "Refused"),
        (Offline, 0, false, |m| m.push(0), "Malformed"),
        (Online, 1, true, |m| m.truncate(LONG_HEAD), "Party(2)"),
    ];
    // For contrast with every case: the same run with no change signs.
    assert!(altered(Keygen, 0, true, |_| ()).is_ok());
    for (phase, step, from_party, change, refusal) in cases {
        assert_eq!(
            altered(phase, step, from_party, change).err().as_deref(),
            Some(refusal),
            "{phase:?} {step} {from_party}"
        );
    }
}

#[test]
fn false_values_stop_signing_and_identify_nobody() {
    use Phase::{Offline, Online};
    // A false response, false commitments and accept bits that are all zero.
    let cases: [(Phase, usize, bool, Change); 3] = [
        (Online, 2, true, |m| m[LONG_HEAD..].iter_mut().step_by(3680).for_each(|b| *b ^= 1)),
        (Offline, 0, true, |m| m[HEAD + 64..].iter_mut().step_by(5).for_each(|b| *b ^= 128)),
        (Online, 1, true, |m| m[LONG_HEAD..].fill(0)),
    ];
    for (phase, step, from_party, change) in cases {
        assert_eq!(altered(phase, step, from_party, change).unwrap_err(), "no signature");
    }
}

fn group() -> (Group, Vec<Signer>) {
    let (g, parties, _) =
        demo::keygen_until(&mut Meter::new(10), &row(7, 10), Seeds::Fixed("misuse")).unwrap();
    (g, parties)
}

#[test]
fn calls_out_of_order_and_false_signer_sets_are_refused() {
    let (g, parties) = group();
    let (s, ask) = (demo::signer_set(g.row(), 0), Session::ask(&g, &NAME));
    let values: Vec<Vec<u8>> =
        (0..7).map(|i| parties[i].on_commit(&ask, &fixed("fresh", i as u64)).unwrap().1).collect();
    assert!(matches!(Session::committed(&g, s, &NAME, &values[1..]), Err(Abort::Refused)));
    // A set of the wrong size, and a set with a party beyond N.
    assert!(matches!(Session::committed(&g, s >> 1, &NAME, &values[1..]), Err(Abort::Refused)));
    assert!(matches!(Session::committed(&g, s << 4, &NAME, &values), Err(Abort::Refused)));
    let mut session = Session::committed(&g, s, &NAME, &values).unwrap();
    assert_eq!(session.revealed(&g, &values), Err(Abort::Refused));
    assert_eq!(session.flagged(&g, &values), Err(Abort::Refused));
    assert_eq!(session.responded(&g, &values), Err(Abort::Refused));
    assert_eq!(session.reveal(&g, &[0; 256], b""), Err(Abort::Refused));
    let request = session.reveal(&g, &[0; 255], b"").unwrap();
    // A party outside the set refuses the request, and so does a member whose place a changed set moves.
    let outsider = parties[9].on_commit(&ask, &fixed("fresh", 9)).unwrap().0;
    assert!(matches!(ran(parties[9].on_reveal(outsider, &request, &[0; 255], b"")), Err(Abort::Refused)));
    let member = parties[1].on_commit(&ask, &fixed("fresh", 1)).unwrap().0;
    let mut other = request.clone();
    other[HEAD..HEAD + 8].copy_from_slice(&demo::signer_set(g.row(), 1).to_le_bytes());
    let Ok(Heard::Back(member, Abort::Refused)) = parties[1].on_reveal(member, &other, &[0; 255], b"") else {
        panic!("the state comes back")
    };
    assert!(ran(parties[1].on_reveal(member, &request, &[0; 255], b"")).is_ok());
    // A member that finds its digest at its place refuses a set of the right size with a party beyond N.
    let member = parties[6].on_commit(&ask, &fixed("fresh", 6)).unwrap().0;
    other[HEAD..HEAD + 8].copy_from_slice(&(s << 4).to_le_bytes());
    other.copy_within(HEAD + 8 + 64 * 6..HEAD + 8 + 64 * 7, HEAD + 8 + 64 * 2);
    assert!(matches!(parties[6].on_reveal(member, &other, &[0; 255], b""), Err(Abort::Refused)));
}

#[test]
fn a_message_needs_the_approval_of_every_signer() {
    let (g, parties) = group();
    let s = demo::signer_set(g.row(), 0);
    let signed = |other: &'static [u8]| {
        let approved = |i: usize| if i == 4 { other } else { &b"wanted"[..] };
        let fresh = |i: usize, k: u64| fixed("approval", 100 * k + i as u64);
        let run =
            |k| demo::session_on(&mut Meter::new(10), &g, &parties, s, b"wanted", approved, |i| fresh(i, k));
        (0..12).filter(|&k| matches!(run(k), Ok(Some(_)))).count()
    };
    assert!(signed(b"wanted") > 3);
    assert_eq!(signed(b"another"), 0);
    // The coordinator sets the heads to and from party 5, so that each run goes on. Responses give no signature.
    let forced = |other: &'static [u8], k: u64| {
        let approved = |i: usize| if i == 4 { other } else { &b"wanted"[..] };
        let own = |awaits: Vec<u8>, request: &[u8]| [&awaits[..], &request[LONG_HEAD..]].concat();
        let level = |mut values: Vec<Vec<u8>>| {
            let name = values[0][3..LONG_HEAD].to_vec();
            values[4][3..LONG_HEAD].copy_from_slice(&name);
            values
        };
        let commit =
            |i: usize| parties[i].on_commit(&Session::ask(&g, &NAME), &fixed("forced", 100 * k + i as u64));
        let (states, values): (Vec<_>, Vec<_>) = (0..7).map(|i| commit(i).unwrap()).unzip();
        let mut desk = Session::committed(&g, s, &NAME, &values).unwrap();
        let request = desk.reveal(&g, b"", b"wanted").unwrap();
        let reveal = |(i, c): (usize, _)| ran(parties[i].on_reveal(c, &request, b"", approved(i))).unwrap();
        let (states, values): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(reveal).unzip();
        let request = desk.revealed(&g, &level(values)).unwrap();
        let flag = |(i, r): (usize, Revealed)| {
            let request = own(r.awaits(), &request);
            ran(parties[i].on_flag(r, &request)).unwrap()
        };
        let (states, values): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(flag).unzip();
        let request = desk.flagged(&g, &level(values)).unwrap()?;
        let respond = |(i, f): (usize, Flagged)| {
            let request = own(f.awaits(), &request);
            ran(parties[i].on_respond(f, &request)).unwrap()
        };
        let values = states.into_iter().enumerate().map(respond).collect();
        Some(desk.responded(&g, &level(values)).unwrap().is_some())
    };
    let ends = |other| (0..12).filter_map(|k| forced(other, k)).collect::<Vec<bool>>();
    assert!(ends(b"wanted").iter().filter(|&&x| x).count() > 3);
    let dissent = ends(b"another");
    assert!(dissent.len() > 3 && !dissent.contains(&true), "{dissent:?}");
}

/// The challenge and the response of a signature.
fn parts(sig: &[u8]) -> (Poly, [Poly; 5]) {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(mldsa::encode::sig_decode(Set::MlDsa65, sig, &mut z, &mut h));
    (mldsa::sample::challenge(Set::MlDsa65, &sig[..48]), z)
}

/// (z - z') / (c - c'), which is s1 if both signatures rest on one summed nonce.
fn solve(a: &[u8], b: &[u8]) -> [Poly; 5] {
    let ((mut c, mut z), (d, y)) = (parts(a), parts(b));
    ring::sub_assign(&mut c, &d);
    ring::ntt(&mut c);
    let power = |x: u32| {
        (0..23).rev().fold(1, |r, bit| {
            let square = ring::mul(r, r);
            if (Q - 2) >> bit & 1 == 1 { ring::mul(square, x) } else { square }
        })
    };
    let inverse = c.map(power);
    for l in 0..5 {
        ring::sub_assign(&mut z[l], &y[l]);
        ring::ntt(&mut z[l]);
        z[l] = ring::product(&z[l], &inverse);
        ring::intt(&mut z[l]);
    }
    z
}

/// A signature from s1 alone, by the steps of a stock signer, if one of 200 attempts fits the format.
fn forge(pk: &[u8], s1: &[Poly; 5], message: &[u8]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(Set::MlDsa65, pk).unwrap();
    let mu = mldsa::hash::mu(&key.tr, b"", message).unwrap();
    (0..200).find_map(|k| {
        let (mut y, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; 3309]);
        mldsa::sample::expand_mask(Set::MlDsa65, &[7; 64], 5 * k, &mut y);
        key.a.times(&y, &mut w);
        let w1 = w.map(|p| mldsa::round::high_bits(Set::MlDsa65, &p));
        let hash = mldsa::hash::commitment_hash(Set::MlDsa65, &mu, &w1);
        let c = mldsa::sample::challenge(Set::MlDsa65, &hash[..48]);
        for l in 0..5 {
            ring::add_assign(&mut y[l], &ring::multiply(&c, &s1[l]));
        }
        key.assemble(&hash[..48], &y, &w1, &mut sig).then_some(sig)
    })
}

/// The short solutions among all pairs of signatures from 24 sessions of one signer set, in which the first signers
/// repeat their bytes.
fn keys_found(g: &Group, parties: &[Signer], repeating: usize) -> Vec<[Poly; 5]> {
    let s = demo::signer_set(g.row(), 0);
    let fresh = |i: usize, k: u64| fixed("fresh", 100 * if i < repeating { 0 } else { k + 1 } + i as u64);
    let sigs: Vec<Vec<u8>> = (0..24)
        .filter_map(|k| {
            demo::session(&mut Meter::new(10), g, parties, s, &[k as u8], |i| fresh(i, k)).unwrap()
        })
        .collect();
    assert!(sigs.len() > 9);
    let pairs = sigs.iter().enumerate().flat_map(|(i, a)| sigs[..i].iter().map(move |b| solve(a, b)));
    // The key is a sum of many pieces, so s1 is longer than a stock key's; a solution from two unrelated nonces is
    // about q / 2 in size.
    pairs.filter(|s| ring::vector_norm(s, 5) <= 4096).collect()
}

#[test]
fn fresh_bytes_that_all_signers_repeat_give_the_key() {
    let (g, parties) = group();
    let found = keys_found(&g, &parties, 7);
    let sig = forge(g.public_key(), &found[0], b"nobody approved this").unwrap();
    stock::assert_verifies(g.public_key(), b"", b"nobody approved this", &sig);
    // For contrast: one signer draws anew each time, and no pair of signatures solves.
    assert!(keys_found(&g, &parties, 6).is_empty());
}

#[test]
fn states_of_one_key_or_party_serve_no_other() {
    // Two dealt keys of 7 of 10 over one list of enrolments. A session of key A runs up to each step; at that step
    // party 1 of key B, or party 2 of key A, is handed party 1's state, and refuses it. For contrast, party 2
    // of key A takes its own states through to a response.
    let row = Row::find(7, 10, 0).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| [240 + i as u8; 64]).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(rime_wider::enrol).collect();
    let load = |deal: u8| -> Vec<rime_wider::Signer> {
        let (record, parcels) = rime_wider::deal(&row, &keys, &[deal; 64]).unwrap();
        (0..10)
            .map(|i| {
                rime_wider::Signer::load(&row, &seeds[i], i as u16 + 1, &record, &keys, &parcels[i]).unwrap()
            })
            .collect()
    };
    let (a, b) = (load(1), load(2));
    let g = a[0].group();
    let (s, ask): (rime_wider::Parties, _) = (0b111_1111, Session::ask(g, &NAME));
    for k in 0..40u8 {
        let (states, values): (Vec<_>, Vec<_>) =
            (0..7).map(|i| a[i].on_commit(&ask, &[k + 10 * i as u8; 48]).unwrap()).unzip();
        let mut session = rime_wider::Session::committed(g, s, &NAME, &values).unwrap();
        let request = session.reveal(g, b"", b"m").unwrap();
        let mut moved: Vec<_> = states.into_iter().collect();
        // Reveal: a state of party 1 of key A, at party 1 of key B.
        // The request lists its digest, so the owner alone refuses it, and party 1 of key A then takes it.
        let (c0, _) = a[0].on_commit(&ask, &[k; 48]).unwrap();
        let Ok(rime_wider::Heard::Back(c0, Abort::Refused)) = b[0].on_reveal(c0, &request, b"", b"m") else {
            panic!("the state must come back")
        };
        assert!(ran(a[0].on_reveal(c0, &request, b"", b"m")).is_ok());
        let (revealed, values): (Vec<_>, Vec<_>) = moved
            .drain(..)
            .enumerate()
            .map(|(i, c)| ran(a[i].on_reveal(c, &request, b"", b"m")).unwrap())
            .unzip();
        let request = session.revealed(g, &values).unwrap();
        let mut revealed: Vec<_> = revealed.into_iter().map(Some).collect();
        // Flag: party 1's revealed state at party 2 of key A.
        assert_eq!(
            ran(a[1].on_flag(revealed[0].take().unwrap(), &request)).err(),
            Some(rime_wider::Abort::Refused)
        );
        // Run the session again, in full, to reach Respond.
        let (states, values): (Vec<_>, Vec<_>) =
            (0..7).map(|i| a[i].on_commit(&ask, &[k + 100 + i as u8; 48]).unwrap()).unzip();
        let mut session = rime_wider::Session::committed(g, s, &NAME, &values).unwrap();
        let request = session.reveal(g, b"", b"m").unwrap();
        let (revealed, values): (Vec<_>, Vec<_>) = states
            .into_iter()
            .enumerate()
            .map(|(i, c)| ran(a[i].on_reveal(c, &request, b"", b"m")).unwrap())
            .unzip();
        let request = session.revealed(g, &values).unwrap();
        let (flagged, values): (Vec<_>, Vec<_>) =
            revealed.into_iter().enumerate().map(|(i, r)| ran(a[i].on_flag(r, &request)).unwrap()).unzip();
        let Some(request) = session.flagged(g, &values).unwrap() else { continue };
        let mut flagged: Vec<_> = flagged.into_iter().map(Some).collect();
        // Respond: party 1's flagged state at party 1 of key B; for contrast, party 2's at party 2 of key A.
        let f = flagged[0].take().unwrap();
        assert_eq!(ran(b[0].on_respond(f, &request)).err(), Some(rime_wider::Abort::Refused));
        let f = flagged[1].take().unwrap();
        assert!(ran(a[1].on_respond(f, &request)).is_ok());
        return;
    }
    panic!("no session passed in 40");
}

#[test]
fn the_bench_s_dealt_key_checked_on_one_set_signs() {
    // The path of the bench at 17 of 25, at 7 of 10: a dealt key, each party checked on the one signer set (parties
    // outside it on a quorum of their own), and signatures from that set.
    let row = Row::find(7, 10, 0).unwrap();
    let mut key = demo::run_checking(&mut Meter::new(10), &row, 2, Seeds::Fixed("checking")).unwrap();
    assert!(key.parties.iter().all(Signer::cached));
    // Party 1 then keeps all its pieces, and signs beside the others.
    let mut meter = Meter::new(10);
    key.keep_pieces(&mut meter).unwrap();
    assert!(!key.parties[0].cached() && key.parties[0].stored() > 84 * 11 * 1024);
    let rows = harness::bench::rows("test", &harness::Setting::new(7, 10, 3), &[meter]);
    let record = 5 + 64 + 1952 + 2496 + 3520 + 64 + 64 + 64 * 10;
    let store = 64 + 8 + key.parties[0].stored() + demo::tables(&row) + record;
    assert_eq!(rows.iter().find(|r| r.what == "store").map(|r| r.value as usize), Some(store));
    let seeds = Seeds::Fixed("checking");
    demo::sign_all(&mut Meter::new(10), &row, &key.group, &key.parties, 2, seeds, false).unwrap();
}

#[test]
fn the_sums_of_lengths_are_those_of_key_generation() {
    for row in [row(7, 10), row(9, 13), Row::find_form(2, 3, 10, 0, false).unwrap()] {
        let mut meter = Meter::new(row.parties());
        demo::keygen(&mut meter, &row, Seeds::Fixed("sums"), 0).unwrap();
        let counts = meter.of(Phase::Keygen);
        let (sent, received) = (*counts.sent.iter().max().unwrap() as usize, counts.received[0] as usize);
        assert_eq!(demo::keygen_bytes(&row), (sent, received));
    }
    // The counts of sets stay in range at the widest row, whose run is too long for a test.
    assert!(demo::keygen_bytes(&Row::find_form(2, 3, 64, 0, false).unwrap()).0 > 1568 * 63);
}

#[test]
fn the_commit_of_a_repeat_counts_as_online() {
    let (g, parties) = group();
    let mut meter = Meter::new(10);
    demo::sign_all(&mut meter, g.row(), &g, &parties, 12, Seeds::Fixed("repeats"), false).unwrap();
    let (before, after) = (meter.of(Phase::Offline), meter.of(Phase::Online));
    let commit = (HEAD + 64 + 1920 * 6) as u64;
    assert_eq!((before.begun, before.rounds, before.sent[0]), (12, 12, 12 * commit));
    assert!(after.begun > 12 && after.sent[0] > (after.begun - 12) * commit);
}
