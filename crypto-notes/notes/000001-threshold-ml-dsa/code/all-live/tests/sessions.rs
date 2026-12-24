//! Whole runs that end in stock verifiers, runs with a cheating party or coordinator, and misuse of randomness.
#[allow(dead_code)]
#[path = "../examples/demo.rs"]
mod demo;

use all_live::{Abort, Group, Pieces, Row, Session, Signer};
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase, Setting, bench, stock};
use mldsa::{Poly, PublicKey, Q, Set, ring};

#[test]
fn both_kinds_sign() {
    for (kind, t, n) in [
        (Pieces::Narrow, 5, 9),
        (Pieces::Narrow, 7, 10),
        (Pieces::Narrow, 11, 15),
        (Pieces::Stock, 3, 5),
        (Pieces::Stock, 4, 7),
    ] {
        let pk = demo::run(&mut Meter::new(n), kind, t, n, 2, Seeds::Fixed("sign")).unwrap();
        assert_eq!(pk.len(), 1952);
    }
    assert!(Row::find(Pieces::Narrow, 2, 3).is_none() && Row::find(Pieces::Stock, 17, 25).is_none());
}

type Change = fn(&mut Vec<u8>);

/// The request of Commit.
const CALL: [u8; 32] = [9; 32];

/// A run in which a change meets each message of the given phase and step, to or from party 2.
fn altered(phase: Phase, step: usize, from_party: bool, change: Change) -> Result<Vec<u8>, String> {
    let mut meter = Meter::new(5);
    meter.tamper(move |hop, mut message| {
        if hop.phase == phase && hop.step == step && hop.party == 1 && hop.from_party == from_party {
            change(&mut message);
        }
        Some(message)
    });
    demo::run(&mut meter, Pieces::Stock, 3, 5, 1, Seeds::Fixed("altered"))
}

#[test]
fn each_change_ends_in_its_refusal() {
    use Phase::{Keygen, Offline, Online};
    // Group::read meets changed records in tests/records.rs, since the demo compares each with its own copy.
    // Each request of a session begins with a head of 32 bytes, and each reply with one of 64.
    let cases: [(Phase, usize, bool, Change, &str); 33] = [
        (Keygen, 0, true, |m| m[..2].fill(255), "Party(2)"),
        (Keygen, 0, true, |m| m[1567] ^= 1, "Nobody"),
        (Keygen, 1, false, |m| *m.last_mut().unwrap() ^= 1, "Coordinator"),
        (Keygen, 1, false, |m| *m.iter_mut().nth_back(32).unwrap() ^= 1, "Coordinator"),
        (Keygen, 1, false, |m| m.push(0), "Malformed"),
        (Offline, 0, false, |m| m.push(0), "Malformed"),
        (Offline, 0, false, |m| m[31] ^= 1, "Nobody"),
        (Offline, 0, true, |m| m.push(0), "Party(2)"),
        (Offline, 0, true, |m| m[0] ^= 1, "Nobody"),
        (Offline, 0, true, |m| m[63] ^= 1, "Nobody"),
        (Offline, 0, true, |m| m[64] ^= 1, "Coordinator"),
        (Online, 0, false, |m| m[31] ^= 1, "Refused"),
        (Online, 0, false, |m| m[96] ^= 1, "Coordinator"),
        (Online, 0, false, |m| m[352] ^= 1, "Refused"),
        (Online, 0, false, |m| m.push(0), "Malformed"),
        (Online, 0, false, |m| m.truncate(1000), "Malformed"),
        (Online, 0, false, |m| m.truncate(31), "Malformed"),
        (Online, 0, true, |m| m[31] ^= 1, "Nobody"),
        (Online, 0, true, |m| m[63] ^= 1, "Nobody"),
        (Online, 0, true, |m| m[111] ^= 1, "Party(2)"),
        (Online, 0, true, |m| m.push(0), "Party(2)"),
        (Online, 1, false, |m| m.push(0), "Malformed"),
        (Online, 1, true, |m| m.push(0), "Party(2)"),
        (Online, 2, true, |m| m.push(0), "Party(2)"),
        (Online, 2, true, |m| m.truncate(63), "Nobody"),
        (Online, 2, true, |m| m.truncate(64), "Party(2)"),
        (Online, 1, false, |m| m[0] ^= 1, "Refused"),
        (Online, 1, false, |m| m[32] ^= 1, "Coordinator"),
        (Online, 1, false, |m| m[80] ^= 1, "Coordinator"),
        (Online, 1, true, |m| m[65] |= 128, "Party(2)"),
        (Online, 1, true, |m| (m[64], m[65]) = (!m[64], !m[65] & 31), "Refused"),
        (Online, 2, false, |m| *m = [&m[..32], &[13, 0]].concat(), "Malformed"),
        (Online, 2, true, |m| m[64..67].fill(255), "Party(2)"),
    ];
    for (phase, step, from_party, change, refusal) in cases {
        assert!(altered(phase, step, from_party, |_| ()).is_ok());
        assert_eq!(
            altered(phase, step, from_party, change).err().as_deref(),
            Some(refusal),
            "{phase:?} {step}"
        );
    }
}

#[test]
fn the_row_on_storage_counts_all_that_a_host_keeps() {
    let mut meter = Meter::new(5);
    demo::keygen(&mut meter, Pieces::Stock, 3, 5, Seeds::Fixed("store")).unwrap();
    // The seed with the names and the number under which it is filed, gid, a count, the record and the sealed parcel.
    let bytes = (64 + 2 * 32 + 2) + 64 + 8 + (4451 + 32 * 5) + (3008 + 32 * 5 + 32);
    let row = format!("\"what\":\"store\",\"value\":{bytes},");
    assert!(bench::rows("store", &Setting::new(3, 5, 2), &[meter]).iter().any(|r| r.json().contains(&row)));
}

#[test]
fn false_values_stop_signing_and_identify_nobody() {
    use Phase::{Offline, Online};
    // A false response, false commitments, and accept bits that are all zero.
    let cases: [(Phase, usize, bool, Change); 3] = [
        (Online, 2, true, |m| m[64..].iter_mut().step_by(3680).for_each(|b| *b ^= 1)),
        (Offline, 0, true, |m| m[128..].iter_mut().step_by(5).for_each(|b| *b ^= 128)),
        (Online, 1, true, |m| m[64..].fill(0)),
    ];
    for (phase, step, from_party, change) in cases {
        assert_eq!(altered(phase, step, from_party, change).unwrap_err(), "no signature");
    }
}

fn group() -> (Group, Vec<Signer>) {
    demo::keygen(&mut Meter::new(9), Pieces::Narrow, 5, 9, Seeds::Fixed("misuse")).unwrap()
}

#[test]
fn calls_out_of_order_are_refused() {
    let (g, parties) = group();
    let values: Vec<Vec<u8>> =
        parties.iter().map(|p| p.commit(&CALL, &fixed("fresh", 0)).unwrap().1).collect();
    assert!(matches!(Session::committed(&g, &CALL, &values[1..]), Err(Abort::Refused)));
    let mut s = Session::committed(&g, &CALL, &values).unwrap();
    assert_eq!(s.revealed(&g, &values), Err(Abort::Refused));
    assert_eq!(s.flagged(&g, &values), Err(Abort::Refused));
    assert_eq!(s.responded(&g, &values), Err(Abort::Refused));
    assert_eq!(s.reveal(&g, &[0; 256], b""), Err(Abort::Refused));
    assert!(s.reveal(&g, &[0; 255], b"").is_ok());
    assert_eq!(s.reveal(&g, b"", b""), Err(Abort::Refused));
}

/// The requests and replies of one session whose accept bits ask for responses, step by step.
struct Steps {
    s: Session,
    seeds: Vec<Vec<u8>>,
    bits: Vec<Vec<u8>>,
    responses: Vec<Vec<u8>>,
}

fn steps(g: &Group, parties: &[Signer]) -> Steps {
    for k in 0..20 {
        let fresh = |i: usize| fixed("steps", 100 * k + i as u64);
        let (states, values): (Vec<_>, Vec<_>) =
            parties.iter().enumerate().map(|(i, p)| p.commit(&CALL, &fresh(i)).unwrap()).unzip();
        let mut s = Session::committed(g, &CALL, &values).unwrap();
        let request = s.reveal(g, b"", b"m").unwrap();
        let reveal = |(p, c): (&Signer, _)| p.reveal(c, &request, b"", b"m").unwrap();
        let (states, seeds): (Vec<_>, Vec<_>) = parties.iter().zip(states).map(reveal).unzip();
        // A step that lacks one party's reply is refused, and the whole list is then taken.
        assert_eq!(s.revealed(g, &seeds[1..]), Err(Abort::Refused));
        let request = s.revealed(g, &seeds).unwrap();
        let flag = |(p, r): (&Signer, _)| p.flag(r, &request).unwrap();
        let (states, bits): (Vec<_>, Vec<_>) = parties.iter().zip(states).map(flag).unzip();
        let mut trial = Session::committed(g, &CALL, &values).unwrap();
        trial.reveal(g, b"", b"m").unwrap();
        trial.revealed(g, &seeds).unwrap();
        assert_eq!(trial.flagged(g, &bits[..bits.len() - 1]), Err(Abort::Refused));
        let Some(request) = s.flagged(g, &bits).unwrap() else { continue };
        let respond = |(p, f): (&Signer, _)| p.respond(f, &request).unwrap();
        let responses: Vec<Vec<u8>> = parties.iter().zip(states).map(respond).collect();
        return Steps { s, seeds, bits, responses };
    }
    panic!("no session of 20 asked for responses")
}

#[test]
fn each_step_needs_a_reply_of_every_party_and_runs_once() {
    let (g, parties) = group();
    let Steps { mut s, seeds, bits, responses } = steps(&g, &parties);
    assert_eq!(s.responded(&g, &responses[..responses.len() - 1]), Err(Abort::Refused));
    assert!(s.responded(&g, &responses).is_ok());
    // Once a step is taken, neither it nor an earlier one is taken again.
    assert_eq!(s.responded(&g, &responses), Err(Abort::Refused));
    assert_eq!(s.flagged(&g, &bits), Err(Abort::Refused));
    assert_eq!(s.revealed(&g, &seeds), Err(Abort::Refused));
    assert_eq!(s.reveal(&g, b"", b"m"), Err(Abort::Refused));
}

#[test]
fn the_dealer_needs_one_key_for_each_party() {
    let row = Row::find(Pieces::Narrow, 5, 9).unwrap();
    let keys: Vec<Vec<u8>> = (0..10).map(|i| all_live::enrol(&fixed("party", i))).collect();
    let dealer = fixed("dealer", 0);
    assert!(all_live::deal(&row, &keys[..9], &dealer).is_ok());
    assert_eq!(all_live::deal(&row, &keys[..8], &dealer).err(), Some(Abort::Refused));
    assert_eq!(all_live::deal(&row, &keys, &dealer).err(), Some(Abort::Refused));
    assert_eq!(all_live::deal(&row, &[], &dealer).err(), Some(Abort::Refused));
}

#[test]
fn a_context_is_signed_and_needs_the_approval_of_every_party() {
    let (g, parties) = group();
    let signed = |other: &'static [u8]| -> Vec<Vec<u8>> {
        let approved = |i: usize| if i == 4 { (other, &b"m"[..]) } else { (&b"context"[..], &b"m"[..]) };
        let fresh = |i: usize, k: u64| fixed("context", 100 * k + i as u64);
        let run = |k| {
            demo::session_on(&mut Meter::new(9), &g, &parties, (b"context", b"m"), approved, |i| fresh(i, k))
        };
        (0..12).filter_map(|k| run(k).ok().flatten()).collect()
    };
    let sigs = signed(b"context");
    assert!(sigs.len() > 3);
    for sig in &sigs {
        stock::assert_verifies(g.public_key(), b"context", b"m", sig);
        // The control: the context is part of what is signed.
        stock::assert_refused(g.public_key(), b"", b"m", sig);
    }
    assert!(signed(b"").is_empty() && signed(b"contexts").is_empty());
}

#[test]
fn a_party_refuses_a_context_of_256_bytes() {
    let (g, parties) = group();
    let (states, values): (Vec<_>, Vec<_>) =
        parties.iter().map(|p| p.commit(&CALL, &fixed("long", 0)).unwrap()).unzip();
    let mut s = Session::committed(&g, &CALL, &values).unwrap();
    let request = s.reveal(&g, &[7; 255], b"m").unwrap();
    // Equal fresh bytes give an equal state, so the party can be asked twice.
    let (again, _) = parties[0].commit(&CALL, &fixed("long", 0)).unwrap();
    let mut states = states.into_iter();
    assert_eq!(
        parties[0].reveal(states.next().unwrap(), &request, &[7; 256], b"m").err(),
        Some(Abort::Refused)
    );
    assert!(parties[0].reveal(again, &request, &[7; 255], b"m").is_ok());
}

#[test]
fn the_coordinator_names_a_false_seed() {
    let (g, parties) = group();
    let (states, values): (Vec<_>, Vec<_>) =
        parties.iter().map(|p| p.commit(&CALL, &fixed("fresh", 1)).unwrap()).unzip();
    let mut s = Session::committed(&g, &CALL, &values).unwrap();
    let request = s.reveal(&g, b"", b"m").unwrap();
    let reveal = |(p, c): (&Signer, _)| p.reveal(c, &request, b"", b"m").unwrap().1;
    let mut seeds: Vec<Vec<u8>> = parties.iter().zip(states).map(reveal).collect();
    seeds[6][64] ^= 1;
    assert_eq!(s.revealed(&g, &seeds), Err(Abort::Party(7)));
    seeds[6][64] ^= 1;
    assert!(s.revealed(&g, &seeds).is_ok());
}

#[test]
fn a_message_needs_the_approval_of_every_party() {
    let (g, parties) = group();
    let signed = |other: &'static [u8]| {
        let approved = |i: usize| if i == 4 { (&b""[..], other) } else { (&b""[..], &b"wanted"[..]) };
        let fresh = |i: usize, k: u64| fixed("approval", 100 * k + i as u64);
        let run = |k| {
            demo::session_on(&mut Meter::new(9), &g, &parties, (b"", b"wanted"), approved, |i| fresh(i, k))
        };
        (0..12).filter(|&k| matches!(run(k), Ok(Some(_)))).count()
    };
    assert!(signed(b"wanted") > 3);
    assert_eq!(signed(b"another"), 0);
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

/// The short solutions among all pairs of signatures from 24 sessions, in which the first parties repeat their bytes.
fn keys_found(g: &Group, parties: &[Signer], repeating: usize) -> Vec<[Poly; 5]> {
    let fresh = |i: usize, k: u64| fixed("fresh", 100 * if i < repeating { 0 } else { k + 1 } + i as u64);
    let sigs: Vec<Vec<u8>> = (0..24)
        .filter_map(|k| demo::session(&mut Meter::new(9), g, parties, &[k as u8], |i| fresh(i, k)).unwrap())
        .collect();
    assert!(sigs.len() > 9);
    let pairs = sigs.iter().enumerate().flat_map(|(i, a)| sigs[..i].iter().map(move |b| solve(a, b)));
    pairs.filter(|s| ring::vector_norm(s, 5) <= 36).collect()
}

#[test]
fn fresh_bytes_that_all_parties_repeat_give_the_key() {
    let (g, parties) = group();
    let found = keys_found(&g, &parties, 9);
    let sig = forge(g.public_key(), &found[0], b"nobody approved this").unwrap();
    stock::assert_verifies(g.public_key(), b"", b"nobody approved this", &sig);
    // The control: one party draws anew each time, and no pair of signatures solves.
    assert!(keys_found(&g, &parties, 8).is_empty());
}

#[test]
fn a_long_context_is_not_read_as_a_message() {
    let (g, parties) = group();
    let (mut states, values): (Vec<_>, Vec<_>) =
        parties.iter().map(|p| p.commit(&CALL, &fixed("long", 0)).unwrap()).unzip();
    let mut s = Session::committed(&g, &CALL, &values).unwrap();
    let request = s.reveal(&g, b"", &[&[7; 256][..], b"m"].concat()).unwrap();
    assert_eq!(parties[0].reveal(states.remove(0), &request, &[7; 256], b"m").err(), Some(Abort::Refused));
}
