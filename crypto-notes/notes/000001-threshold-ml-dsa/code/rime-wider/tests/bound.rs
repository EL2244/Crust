//! Bound sessions. Each play of a copied or repeated state is refused beside one good signer, and passes on the plain
//! form or with no good signer. A copy is a new process on the old bytes and the recorded requests.
#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod runs;

use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase};
use mldsa::{Poly, Xof, encode};
use rime_wider::bound::{self, Committed, Group, Offered, Revealed, Session, Signer};
use rime_wider::{Abort, HEAD, Heard, LONG_HEAD, Name, Parties, Row, parts};
use runs::demo::{self, ran};
use std::sync::LazyLock;

const SET: Parties = 0b111_1111;
const NAME: Name = [3; 16];
/// The bytes of Commit, which all copies repeat.
const LATER: [u8; 48] = [8; 48];

fn row() -> Row {
    Row::find(7, 10, 0).unwrap()
}

static BOUND: LazyLock<(Group, Vec<Signer>)> = LazyLock::new(|| {
    runs::until(|r| runs::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("bound"), r, None)).unwrap()
});

static PLAIN: LazyLock<(rime_wider::Group, Vec<rime_wider::Signer>)> =
    LazyLock::new(|| demo::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("plain"), 0).unwrap());

/// The bytes of party i in draw number k.
fn bytes(i: usize, k: u64) -> [u8; 48] {
    fixed("bound/bytes", 100 * k + i as u64)
}

fn places(s: Parties) -> Vec<usize> {
    demo::places(s)
}

fn offered(i: usize, k: u64) -> (Offered, Vec<u8>) {
    BOUND.1[i].on_offer(&Session::ask(&BOUND.0, &NAME), &bytes(i, k)).unwrap()
}

/// A list of the set s in which party i offers on its draw number draw(i): the coordinator after Commit, the request
/// and the replies.
struct List {
    s: Parties,
    draws: Vec<u64>,
    later: [u8; 48],
    request: Vec<u8>,
    offers: Vec<Vec<u8>>,
    replies: Vec<Vec<u8>>,
}

impl List {
    fn new(s: Parties, draw: impl Fn(usize) -> u64) -> List {
        List::on(s, draw, LATER)
    }

    /// The same, with these bytes at Commit.
    fn on(s: Parties, draw: impl Fn(usize) -> u64, later: [u8; 48]) -> List {
        let draws: Vec<u64> = (0..10).map(draw).collect();
        let offers: Vec<_> = places(s).into_iter().map(|i| offered(i, draws[i]).1).collect();
        let request = Session::offered(&BOUND.0, s, &NAME, &offers).unwrap().1;
        let mut list = List { s, draws, later, request, offers, replies: Vec::new() };
        list.replies = places(s).into_iter().map(|i| list.committed(i).1).collect();
        list
    }

    /// A copy of party i after Commit.
    fn committed(&self, i: usize) -> (Committed, Vec<u8>) {
        ran(BOUND.1[i].on_commit(offered(i, self.draws[i]).0, &self.request, &self.later)).unwrap()
    }

    /// The coordinator after the Reveal request on a message, and this request.
    fn desk(&self, msg: &[u8]) -> (Session, Vec<u8>) {
        let mut desk = Session::offered(&BOUND.0, self.s, &NAME, &self.offers).unwrap().0;
        desk.committed(&BOUND.0, &self.replies).unwrap();
        let request = desk.reveal(&BOUND.0, b"", msg).unwrap();
        (desk, request)
    }

    /// A copy of party i after Reveal on a message.
    fn revealed(&self, i: usize, msg: &[u8]) -> (Revealed, Vec<u8>) {
        ran(BOUND.1[i].on_reveal(self.committed(i).0, &self.desk(msg).1, b"", msg)).unwrap()
    }

    fn all_revealed(&self, msg: &[u8]) -> Vec<Vec<u8>> {
        places(self.s).into_iter().map(|i| self.revealed(i, msg).1).collect()
    }

    /// The Flag requests of the session on a message that all signers bound.
    fn flags(&self, msg: &[u8]) -> Vec<Vec<u8>> {
        self.desk(msg).0.revealed(&BOUND.0, &self.all_revealed(msg)).unwrap()
    }
}

/// The high bits of the images of each signer's nonces, with the pads taken off by the seeds that open.
fn images(list: &List) -> Vec<Vec<Poly>> {
    let (flags, attempts) = (list.flags(b"images"), row().attempts());
    let open = |(m, i): (usize, usize)| {
        let (seed, cells) = (&flags[0][LONG_HEAD + 48 * m..][..48], &list.replies[m][HEAD + 64..]);
        let (len, mut out) = (cells.len() / attempts, Vec::new());
        let bits = len as u32 / (32 * 6);
        for k in 0..attempts {
            let x = Xof::labelled(b"rime-wider/commit-pad").with(BOUND.0.id());
            let mut pad = vec![0; len];
            let x = x.with(&(i as u16 + 1).to_le_bytes()).with(seed).with(&(k as u16).to_le_bytes());
            x.finish().squeeze(&mut pad);
            for l in 0..6 {
                let at = 32 * bits as usize * l;
                let (c, p) = (encode::unpack(cells, k * len + at, bits), encode::unpack(&pad, at, bits));
                out.push(std::array::from_fn(|j| c[j].wrapping_sub(p[j]) & ((1 << bits) - 1)));
            }
        }
        out
    };
    places(list.s).into_iter().enumerate().map(open).collect()
}

/// The gate in a reply to Reveal of the signer at place a for the one at place m.
fn gate(reply: &[u8], a: usize, m: usize) -> &[u8] {
    let at = LONG_HEAD + 48 + 32 * if m < a { m } else { m - 1 };
    &reply[at..at + 32]
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

/// The same for the plain form: commitments on draw(i), and the replies to Reveal on a message.
fn plain_committed(i: usize, k: u64) -> (rime_wider::Committed, Vec<u8>) {
    PLAIN.1[i].on_commit(&rime_wider::Session::ask(&PLAIN.0, &NAME), &bytes(i, k)).unwrap()
}

fn plain_revealed(i: usize, msg: &[u8]) -> (rime_wider::Revealed, Vec<u8>) {
    let values: Vec<_> = (0..7).map(|j| plain_committed(j, 0).1).collect();
    let mut desk = rime_wider::Session::committed(&PLAIN.0, SET, &NAME, &values).unwrap();
    let request = desk.reveal(&PLAIN.0, b"", msg).unwrap();
    ran(PLAIN.1[i].on_reveal(plain_committed(i, 0).0, &request, b"", msg)).unwrap()
}

#[test]
fn generated_and_dealt_keys_sign() {
    for row in [row(), Row::find(9, 13, 0).unwrap(), Row::find_form(2, 3, 10, 0, false).unwrap()] {
        let mut meter = Meter::new(row.parties());
        runs::run(&mut meter, &row, 2, Seeds::Fixed("bound/sign")).unwrap();
        assert_eq!(meter.of(Phase::Keygen).rounds, 8);
    }
    runs::sign(&mut Meter::new(10), &BOUND.0, &BOUND.1, SET << 3, 2, Seeds::Fixed("bound/dealt")).unwrap();
    let mut meter = Meter::new(10);
    let dealt = |r| runs::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("bound/one"), r, Some(SET));
    let (g, parties) = runs::until(dealt).unwrap();
    runs::sign(&mut meter, &g, &parties, SET, 1, Seeds::Fixed("bound/one")).unwrap();
}

/// The rows of the bench count what a signer keeps, the coordinator's reading of the description, and repeats.
#[test]
fn the_meter_counts_the_store_the_reading_of_the_description_and_repeats() {
    let row = Row::find_form(2, 3, 10, 0, false).unwrap();
    let store = |meter: Meter| {
        let rows = harness::bench::rows("test", &harness::Setting::new(3, 10, 2), &[meter]);
        rows.into_iter().find(|r| r.what == "store").unwrap().value as usize
    };
    // The record has the row's name and digest, the key, its low part, salt, origin and a digest for each party.
    let record = 5 + 64 + 1952 + 2496 + 64 + 64 + 64 * 10;
    let offer = 64 + 2 + 64 + 48 + size_of::<Name>();
    // The certificate, the description and the count of runs.
    let generated = 64 + 4627 * 10 + 69 + 4160 * 10 + 8;
    let seeds = Seeds::Fixed("bound/meter");
    for dealt in [false, true] {
        let mut meter = Meter::new(10);
        let (_, parties) = runs::until(|r| match dealt {
            false => runs::keygen(&mut meter, &row, seeds, r),
            true => runs::keygen_dealt(&mut meter, &row, seeds, r, None),
        })
        .unwrap();
        let certificate = if dealt { 0 } else { generated };
        let secrets = 64 + 8 + parties.iter().map(Signer::stored).max().unwrap();
        assert_eq!(store(meter), secrets + demo::tables(&row) + record + certificate + offer);
    }
    let mut meter = Meter::new(10);
    let (_, parties) = demo::keygen(&mut meter, &row, seeds, 0).unwrap();
    let secrets = 64 + 8 + parties.iter().map(rime_wider::Signer::stored).max().unwrap();
    assert_eq!(store(meter), secrets + demo::tables(&row) + record + generated);
    // One Offer, then one Commit ahead of each message. The others are those of repeats.
    let mut meter = Meter::new(10);
    runs::sign(&mut meter, &BOUND.0, &BOUND.1, SET, 12, seeds).unwrap();
    assert!(meter.of(Phase::Offline).rounds == 13 && meter.of(Phase::Online).begun > 12);
    // No entry of round 1 arrives, so the coordinator has done nothing but read the description.
    for gated in [false, true] {
        let mut meter = Meter::new(10);
        meter.tamper(|_, _| None);
        let refused = match gated {
            false => demo::keygen(&mut meter, &row, seeds, 0).err(),
            true => runs::keygen(&mut meter, &row, seeds, 0).err(),
        };
        assert_eq!(refused.as_deref(), Some("Dropped"));
        assert!(meter.of(Phase::Keygen).coordinator_cpu > 0.0);
    }
}

#[test]
fn the_option_adds_the_bytes_of_the_specification() {
    let list = List::new(SET, |_| 0);
    let lengths = [list.offers[0].len(), list.request.len(), list.desk(b"m").1.len()];
    assert_eq!(lengths, [HEAD + 48, HEAD + 8 + 48 * 7, HEAD + 64 * 7 + 1920 * 6]);
    assert_eq!(list.replies[0].len(), plain_committed(0, 0).1.len());
    assert_eq!(
        [list.all_revealed(b"m")[0].len(), list.flags(b"m")[0].len()],
        [LONG_HEAD + 48 + 32 * 6, LONG_HEAD + 48 * 7 + 32]
    );
}

/// All signers bind the first message, and their seeds show. Six are corrupt or copied and bind a second one. The good
/// signer does not, and the coordinator hands a copy the seeds that it has seen.
#[test]
fn a_copy_flags_no_session_that_the_good_signer_has_not_bound() {
    let list = List::new(SET, |_| 0);
    let seeds = list.flags(b"first")[0][LONG_HEAD..LONG_HEAD + 48 * 7].to_vec();
    let (first, second) = (list.all_revealed(b"first"), list.all_revealed(b"second"));
    for good in 0..7 {
        let (copy, third) = ((good + 3) % 7, (good + 1) % 7);
        let others = (0..7).filter(|&a| a != good && a != copy);
        let known = others.fold(vec![0; 32], |sum, a| xor(&sum, gate(&second[a], a, copy)));
        let flag = |last: &[u8]| {
            let state = list.revealed(copy, b"second").0;
            let request = [&state.awaits()[..], &seeds, &xor(&known, last)].concat();
            ran(BOUND.1[copy].on_flag(state, &request)).map(|x| x.1)
        };
        // No gate, the gate on the first session, the gate for another signer, and the copy's own gate sent back.
        let (old, aside) = (gate(&first[good], good, copy), gate(&second[good], good, third));
        for last in [&[0; 32], old, aside, gate(&second[copy], copy, good)] {
            assert_eq!(flag(last), Err(Abort::Nobody));
        }
        // For contrast: with this signer copied too the copy answers.
        assert!(flag(gate(&second[good], good, copy)).is_ok());
    }
    // In the plain form it needs nobody.
    let seeds: Vec<u8> = (0..7).flat_map(|j| plain_revealed(j, b"first").1[LONG_HEAD..].to_vec()).collect();
    let state = plain_revealed(0, b"second").0;
    let request = [&state.awaits()[..], &seeds].concat();
    assert!(ran(PLAIN.1[0].on_flag(state, &request)).is_ok());
}

/// A copy of an offer commits again on the same list, with other bytes. The good signer has bound the session of the
/// first commitment, and its gate there does not serve the second.
#[test]
fn a_second_commitment_on_a_list_passes_no_flag() {
    let list = List::new(SET, |_| 12);
    let first = list.all_revealed(b"m");
    for good in 0..7 {
        let copy = (good + 2) % 7;
        let again = || ran(BOUND.1[copy].on_commit(offered(copy, 12).0, &list.request, &[9; 48])).unwrap();
        let mut replies = list.replies.clone();
        replies[copy] = again().1;
        let mut desk = Session::offered(&BOUND.0, SET, &NAME, &list.offers).unwrap().0;
        desk.committed(&BOUND.0, &replies).unwrap();
        let request = desk.reveal(&BOUND.0, b"", b"m").unwrap();
        let state = |m: usize| if m == copy { again().0 } else { list.committed(m).0 };
        let reveal = |m: usize| ran(BOUND.1[m].on_reveal(state(m), &request, b"", b"m")).unwrap();
        let second: Vec<_> = (0..7).map(|m| reveal(m).1).collect();
        // For contrast, with the good signer copied too all seeds open and the copy answers.
        let whole = desk.revealed(&BOUND.0, &second).unwrap().swap_remove(copy);
        assert!(ran(BOUND.1[copy].on_flag(reveal(copy).0, &whole)).is_ok());
        let (head, sum) = whole.split_at(whole.len() - 32);
        let known = xor(sum, gate(&second[good], good, copy));
        let stale = [head, &xor(&known, gate(&first[good], good, copy))].concat();
        assert_eq!(ran(BOUND.1[copy].on_flag(reveal(copy).0, &stale)).err(), Some(Abort::Nobody));
    }
}

/// The test at Flag reads the gate of each other signer, and comes before the test of the seeds.
#[test]
fn flag_needs_the_gate_of_each_signer() {
    let list = List::new(SET, |_| 1);
    let (replies, flags) = (list.all_revealed(b"m"), list.flags(b"m"));
    for m in [0, 3, 6] {
        let flag = |request: &[u8]| ran(BOUND.1[m].on_flag(list.revealed(m, b"m").0, request)).err();
        assert_eq!(flag(&flags[m]), None);
        let (head, sum) = flags[m].split_at(flags[m].len() - 32);
        for a in (0..7).filter(|&a| a != m) {
            assert_eq!(flag(&[head, &xor(sum, gate(&replies[a], a, m))].concat()), Some(Abort::Nobody));
        }
        for at in 0..32 {
            let mut other = flags[m].clone();
            other[head.len() + at] ^= 128;
            assert_eq!(flag(&other), Some(Abort::Nobody));
        }
        // A false seed names the coordinator, and only once the gates have passed.
        let mut other = flags[m].clone();
        other[LONG_HEAD + 48 * m] ^= 1;
        assert_eq!(flag(&other), Some(Abort::Coordinator));
        *other.last_mut().unwrap() ^= 1;
        assert_eq!(flag(&other), Some(Abort::Nobody));
        let mut other = flags[m].clone();
        other[LONG_HEAD + 48 * ((m + 1) % 7)] ^= 1;
        assert_eq!(flag(&other), Some(Abort::Coordinator));
        assert_eq!(flag(&flags[m][..flags[m].len() - 1]), Some(Abort::Malformed));
        assert_eq!(flag(&[&flags[m][..], &[0]].concat()), Some(Abort::Malformed));
    }
}

/// Six signers bind a session on a list whose seeds have not shown. No seed opens without the gates of the seventh.
#[test]
fn a_seed_stays_shut_until_all_have_bound_the_session() {
    let list = List::new(SET, |_| 2);
    let (first, second) = (list.all_revealed(b"first"), list.all_revealed(b"second"));
    let seeds = list.flags(b"first")[0][LONG_HEAD..LONG_HEAD + 48 * 7].to_vec();
    for m in 0..7 {
        // The reply is not the seed, and differs on two sessions. In the plain form it is the seed each time.
        assert_ne!(first[m][LONG_HEAD..LONG_HEAD + 48], seeds[48 * m..48 * m + 48]);
        assert_ne!(first[m][LONG_HEAD..LONG_HEAD + 48], second[m][LONG_HEAD..LONG_HEAD + 48]);
        assert_eq!(plain_revealed(m, b"first").1[LONG_HEAD..], plain_revealed(m, b"second").1[LONG_HEAD..]);
        // One gate toward m, from the other session, keeps its seed shut, and nobody is named.
        for a in (0..7).filter(|&a| a != m) {
            let mut values = second.clone();
            let at = LONG_HEAD + 48 + 32 * if m < a { m } else { m - 1 };
            values[a][at..at + 32].copy_from_slice(gate(&first[a], a, m));
            let mut desk = list.desk(b"second").0;
            assert_eq!(desk.revealed(&BOUND.0, &values), Err(Abort::Nobody));
            assert!(desk.revealed(&BOUND.0, &second).is_ok());
        }
    }
}

/// Six signers repeat their bytes, and the good one draws anew. No nonce returns. In the plain form all six do.
#[test]
fn a_repeated_draw_gives_new_nonces_beside_a_new_handle() {
    let (old, moved) = (List::new(SET, |_| 3), List::new(SET ^ 0b1100_0000, |_| 3));
    // Each polynomial of each image differs once the pads are off.
    let (before, after) = (images(&old), images(&moved));
    let differ = |a: &[Poly], b: &[Poly]| a.iter().zip(b).all(|(x, y)| x != y);
    for good in 0..7 {
        let new = List::new(SET, |i| if i == good { 4 } else { 3 });
        let shown = images(&new);
        for m in (0..7).filter(|&m| m != good) {
            assert!(old.offers[m] == new.offers[m] && differ(&before[m], &shown[m]));
        }
    }
    for m in 0..6 {
        assert!(differ(&before[m], &after[m]));
        let again =
            PLAIN.1[m].on_commit(&rime_wider::Session::ask(&PLAIN.0, &[4; 16]), &bytes(m, 3)).unwrap();
        assert_eq!(again.1[HEAD..], plain_committed(m, 3).1[HEAD..]);
    }
    // All are restored with their offers, and their sources give new bytes.
    let restored = List::on(SET, |_| 3, [9; 48]);
    let shown = images(&restored);
    assert!(restored.request == old.request && (0..7).all(|m| differ(&before[m], &shown[m])));
    // For contrast: on the same list the copies send the same bytes.
    assert_eq!(old.replies, List::new(SET, |_| 3).replies);
    // The token names the set apart from the handles.
    let mut request = old.request.clone();
    request[HEAD..HEAD + 8].copy_from_slice(&moved.s.to_le_bytes());
    assert_ne!(ran(BOUND.1[0].on_commit(offered(0, 3).0, &request, &LATER)).unwrap().1, old.replies[0]);
}

/// Each signer is copied after Commit at a time of its own, on a list with other handles. The copies join no session.
#[test]
fn snapshots_of_different_lists_join_no_session() {
    let join = |draw: &dyn Fn(usize, usize) -> u64| {
        let lists: Vec<List> = (0..7).map(|m| List::new(SET, |i| draw(m, i))).collect();
        let mut desk = Session::offered(&BOUND.0, SET, &NAME, &lists[0].offers).unwrap().0;
        let replies: Vec<_> = (0..7).map(|m| lists[m].replies[m].clone()).collect();
        desk.committed(&BOUND.0, &replies).unwrap();
        let request = desk.reveal(&BOUND.0, b"", b"m").unwrap();
        let reveal =
            |m: usize| ran(BOUND.1[m].on_reveal(lists[m].committed(m).0, &request, b"", b"m")).unwrap().1;
        let mut values: Vec<_> = (0..7).map(reveal).collect();
        // The coordinator may set the heads as it likes.
        let name = values[0][3..LONG_HEAD].to_vec();
        values.iter_mut().for_each(|v| v[3..LONG_HEAD].copy_from_slice(&name));
        desk.revealed(&BOUND.0, &values).err()
    };
    assert_eq!(join(&|m, _| 10 + m as u64), Some(Abort::Nobody));
    for good in 0..7 {
        assert_eq!(join(&|m, i| if m == 5 && i == good { 11 } else { 10 }), Some(Abort::Nobody));
    }
    assert_eq!(join(&|_, _| 10), None);
    // In the plain form commitments of different times join.
    let values: Vec<_> = (0..7).map(|m| plain_committed(m, 10 + m as u64).1).collect();
    let mut desk = rime_wider::Session::committed(&PLAIN.0, SET, &NAME, &values).unwrap();
    let request = desk.reveal(&PLAIN.0, b"", b"m").unwrap();
    let reveal =
        |m: usize| ran(PLAIN.1[m].on_reveal(plain_committed(m, 10 + m as u64).0, &request, b"", b"m"));
    let values: Vec<_> = (0..7).map(|m| reveal(m).unwrap().1).collect();
    assert!(desk.revealed(&PLAIN.0, &values).is_ok());
}

/// A limit: with all signers of a list copied, one list serves two messages.
#[test]
fn a_list_with_no_good_signer_serves_two_sessions() {
    let list = List::new(SET, |_| 5);
    for msg in [&b"first"[..], b"second"] {
        let flags = list.flags(msg);
        assert!((0..7).all(|m| ran(BOUND.1[m].on_flag(list.revealed(m, msg).0, &flags[m])).is_ok()));
    }
}

#[test]
fn handles_read_the_signer_the_name_and_the_bytes() {
    let ask = Session::ask(&BOUND.0, &NAME);
    let handle = |p: &Signer, ask: &[u8], k| p.on_offer(ask, &bytes(0, k)).unwrap().1[HEAD..].to_vec();
    let own = handle(&BOUND.1[0], &ask, 0);
    assert_eq!(own, handle(&BOUND.1[0], &ask, 0));
    assert_ne!(own, handle(&BOUND.1[0], &Session::ask(&BOUND.0, &[9; 16]), 0));
    assert_ne!(own, handle(&BOUND.1[0], &ask, 1));
    assert_ne!(own, handle(&BOUND.1[1], &ask, 0));
    for at in 0..16 {
        let mut other = ask.clone();
        other[at] ^= 1;
        assert_eq!(BOUND.1[0].on_offer(&other, &bytes(0, 0)).err(), Some(Abort::Refused));
    }
    for len in [31, 33] {
        let mut other = ask.clone();
        other.resize(len, 0);
        assert_eq!(BOUND.1[0].on_offer(&other, &bytes(0, 0)).err(), Some(Abort::Malformed));
    }
}

fn back<S, T>(heard: Result<Heard<S, T>, Abort>) -> S {
    match heard {
        Ok(Heard::Back(state, Abort::Refused)) => state,
        _ => panic!("the state must come back"),
    }
}

#[test]
fn a_request_for_another_state_uses_nothing_up() {
    let (list, other, p) = (List::new(SET, |_| 6), List::new(SET, |_| 7), &BOUND.1);
    let flipped = |m: &[u8], at: usize| {
        let mut out = m.to_vec();
        out[at] ^= 1;
        out
    };
    // Commit: another party, another list under the same name, each byte of the head, and a request that is too short.
    let mut state = back(p[1].on_commit(offered(0, 6).0, &list.request, &LATER));
    state = back(p[0].on_commit(state, &other.request, &LATER));
    state = (0..HEAD).fold(state, |s, at| back(p[0].on_commit(s, &flipped(&list.request, at), &LATER)));
    state = back(p[0].on_commit(state, &list.request[..list.request.len() - 1], &LATER));
    state = back(p[0].on_commit(state, &list.request[..HEAD + 7], &LATER));
    let (mut state, out) = ran(p[0].on_commit(state, &list.request, &LATER)).unwrap();
    assert_eq!((out, state.set()), (list.replies[0].clone(), SET));
    let request = list.desk(b"m").1;
    state = back(p[1].on_reveal(state, &request, b"", b"m"));
    state = back(p[0].on_reveal(state, &other.desk(b"m").1, b"", b"m"));
    state = (0..HEAD).fold(state, |s, at| back(p[0].on_reveal(s, &flipped(&request, at), b"", b"m")));
    state = back(p[0].on_reveal(state, &request[..HEAD + 64 * 7 - 1], b"", b"m"));
    let mut state = ran(p[0].on_reveal(state, &request, b"", b"m")).unwrap().0;
    let request = &list.flags(b"m")[0];
    state = back(p[1].on_flag(state, request));
    state = (0..LONG_HEAD).fold(state, |s, at| back(p[0].on_flag(s, &flipped(request, at))));
    assert!(ran(p[0].on_flag(state, request)).is_ok());
    // The last place of each list counts.
    let state = ran(p[6].on_commit(offered(6, 6).0, &list.request, &LATER)).unwrap().0;
    assert!(ran(p[6].on_reveal(state, &list.desk(b"m").1, b"", b"m")).is_ok());
}

#[test]
fn false_lists_are_refused() {
    let list = List::new(SET, |_| 8);
    let commit = |i: usize, request: &[u8]| ran(BOUND.1[i].on_commit(offered(i, 8).0, request, &LATER)).err();
    let with_set = |s: Parties| [&list.request[..HEAD], &s.to_le_bytes(), &list.request[HEAD + 8..]].concat();
    assert_eq!(commit(1, &list.request), None);
    // A set that is too small, too large or passes N uses the offer up.
    for s in [SET >> 1, SET << 1 | 1, SET ^ (1 << 10 | 1 << 6)] {
        assert_eq!(BOUND.1[1].on_commit(offered(1, 8).0, &with_set(s), &LATER).err(), Some(Abort::Refused));
    }
    assert_eq!(commit(1, &[&list.request[..], &[0]].concat()), Some(Abort::Malformed));
    // A set that lacks the party, moves its place or puts it past the list, and the own handle at another place, as a
    // cheater can plant it, give the offer back.
    back(BOUND.1[1].on_commit(offered(1, 8).0, &with_set(SET << 1), &LATER));
    back(BOUND.1[1].on_commit(offered(1, 8).0, &with_set(SET ^ (1 << 7 | 2)), &LATER));
    let past = [&with_set(0xff)[..], &offered(7, 8).1[HEAD..]].concat();
    back(BOUND.1[7].on_commit(offered(7, 8).0, &past, &LATER));
    let mut swapped = list.request.clone();
    swapped[HEAD + 8..HEAD + 8 + 96].rotate_left(48);
    back(BOUND.1[1].on_commit(offered(1, 8).0, &swapped, &LATER));
    let reveal =
        |request: &[u8], ctx: &[u8]| ran(BOUND.1[1].on_reveal(list.committed(1).0, request, ctx, b"m")).err();
    let mut request = list.desk(b"m").1;
    assert_eq!([reveal(&request, &[0; 255]), reveal(&request, &[0; 256])], [None, Some(Abort::Refused)]);
    assert_eq!(reveal(&request[..request.len() - 1], b""), Some(Abort::Malformed));
    assert_eq!(reveal(&[&request[..], &[0]].concat(), b""), Some(Abort::Malformed));
    request[HEAD..HEAD + 128].rotate_left(64);
    back(BOUND.1[1].on_reveal(list.committed(1).0, &request, b"", b"m"));
}

#[test]
fn the_coordinator_keeps_order_and_names_only_false_forms() {
    let (g, list) = (&BOUND.0, List::new(SET, |_| 9));
    let offered = |s: Parties, values: &[Vec<u8>]| Session::offered(g, s, &NAME, values).err();
    assert_eq!([offered(SET, &list.offers[1..]), offered(SET << 4, &list.offers)], [Some(Abort::Refused); 2]);
    type Change<'a> = &'a dyn Fn(&mut Vec<u8>);
    let changed = |values: &[Vec<u8>], change: Change| {
        let mut out = values.to_vec();
        change(&mut out[4]);
        out
    };
    let changes: [(Change, Abort); 6] = [
        (&|v| v.push(0), Abort::Party(5)),
        (&|v| v.truncate(v.len() - 1), Abort::Party(5)),
        (&|v| v.clear(), Abort::Nobody),
        (&|v| v[0] ^= 1, Abort::Nobody),
        (&|v| v[1] ^= 1, Abort::Nobody),
        (&|v| v[HEAD - 1] ^= 1, Abort::Nobody),
    ];
    let (mut desk, revealed) =
        (Session::offered(g, SET, &NAME, &list.offers).unwrap().0, list.all_revealed(b"m"));
    assert_eq!((desk.signers(), desk.passed(), desk.tried()), (&[1, 2, 3, 4, 5, 6, 7][..], 0, 0));
    assert_eq!(desk.reveal(g, b"", b"m"), Err(Abort::Refused));
    assert_eq!(desk.revealed(g, &revealed), Err(Abort::Refused));
    assert_eq!(desk.committed(g, &list.replies[1..]), Err(Abort::Refused));
    for (change, why) in changes {
        assert_eq!(offered(SET, &changed(&list.offers, change)), Some(why));
        assert_eq!(desk.committed(g, &changed(&list.replies, change)), Err(why));
    }
    // Replies to the other of the two steps under one name.
    assert_eq!(offered(SET, &list.replies), Some(Abort::Nobody));
    assert_eq!(desk.committed(g, &list.offers), Err(Abort::Nobody));
    desk.committed(g, &list.replies).unwrap();
    assert_eq!(desk.committed(g, &list.replies), Err(Abort::Refused));
    assert_eq!(desk.revealed(g, &revealed), Err(Abort::Refused));
    desk.reveal(g, b"", b"m").unwrap();
    assert_eq!(desk.flagged(g, &revealed), Err(Abort::Refused));
    assert_eq!(desk.responded(g, &revealed), Err(Abort::Refused));
    assert_eq!(desk.revealed(g, &revealed[1..]), Err(Abort::Refused));
    for (change, why) in changes {
        assert_eq!(desk.revealed(g, &changed(&revealed, change)), Err(why));
    }
    // From here on each byte of ssid counts. A value one byte too long shows that the head was read.
    let long = |at: usize| {
        move |v: &mut Vec<u8>| {
            v[at] ^= 1;
            v.push(0);
        }
    };
    for at in 3..3 + 64 {
        assert_eq!(desk.revealed(g, &changed(&revealed, &long(at))), Err(Abort::Nobody));
    }
    // A false covered seed names nobody. In the plain form a false seed names its sender (tests/sessions.rs).
    assert_eq!(desk.revealed(g, &changed(&revealed, &|v| v[LONG_HEAD] ^= 1)), Err(Abort::Nobody));
    let flags = desk.revealed(g, &revealed).unwrap();
    let flag = |m: usize| ran(BOUND.1[m].on_flag(list.revealed(m, b"m").0, &flags[m])).unwrap().1;
    let bits: Vec<_> = (0..7).map(flag).collect();
    for (change, why) in changes {
        assert_eq!(desk.flagged(g, &changed(&bits, change)), Err(why));
    }
    for at in 3..3 + 64 {
        assert_eq!(desk.flagged(g, &changed(&bits, &long(at))), Err(Abort::Nobody));
    }
    assert_eq!(desk.flagged(g, &changed(&bits, &|v| v[LONG_HEAD] |= 128)), Err(Abort::Party(5)));
    assert!(desk.flagged(g, &bits).is_ok());
    // The first message on which an attempt passes, carried on to Respond.
    let respond = |k: u8| {
        let (mut desk, flags) = (list.desk(&[k]).0, list.flags(&[k]));
        desk.revealed(g, &list.all_revealed(&[k])).unwrap();
        let flag = |m: usize| ran(BOUND.1[m].on_flag(list.revealed(m, &[k]).0, &flags[m])).unwrap();
        let (states, bits): (Vec<_>, Vec<_>) = (0..7).map(flag).unzip();
        let request = desk.flagged(g, &bits).unwrap()?;
        let answer = |(m, f): (usize, _)| ran(BOUND.1[m].on_respond(f, &request)).unwrap();
        Some((desk, states.into_iter().enumerate().map(answer).collect::<Vec<_>>()))
    };
    let (mut desk, answers) = (0..40).find_map(respond).unwrap();
    for (change, why) in changes {
        assert_eq!(desk.responded(g, &changed(&answers, change)), Err(why));
    }
    for at in 3..3 + 64 {
        assert_eq!(desk.responded(g, &changed(&answers, &long(at))), Err(Abort::Nobody));
    }
    assert_eq!(
        desk.responded(g, &changed(&answers, &|v| v[LONG_HEAD..LONG_HEAD + 3].fill(255))),
        Err(Abort::Party(5))
    );
    assert!(desk.responded(g, &answers).is_ok());
    // A session serves its own key alone.
    let other =
        |r| runs::keygen_dealt(&mut Meter::new(10), &row(), Seeds::Fixed("bound/other"), r, Some(SET));
    let mut desk = Session::offered(g, SET, &NAME, &list.offers).unwrap().0;
    assert_eq!(desk.committed(&runs::until(other).unwrap().0, &list.replies), Err(Abort::Refused));
}

#[test]
fn a_message_needs_the_approval_of_every_signer() {
    let (g, parties) = (&BOUND.0, &BOUND.1);
    let run = |other: &'static [u8]| {
        let mut meter = Meter::new(10);
        let offers = runs::offer(&mut meter, g, parties, SET, |i| bytes(i, 20)).unwrap();
        let approved = |i: usize| if i == 4 { other } else { &b"wanted"[..] };
        runs::session(&mut meter, g, parties, SET, offers, b"wanted", approved, |i| bytes(i, 21)).err()
    };
    assert_eq!([run(b"wanted"), run(b"another")], [None, Some("Nobody".to_string())]);
    // The coordinator sets the heads to and from party 5, which approved another message. No seed opens, and the
    // gates of the wanted session do not open its Flag.
    let list = List::new(SET, |_| 22);
    let (mut desk, request) = list.desk(b"wanted");
    let (mut values, flags) = (list.all_revealed(b"wanted"), list.flags(b"wanted"));
    let (state, mut reply) =
        ran(parties[4].on_reveal(list.committed(4).0, &request, b"", b"another")).unwrap();
    reply[..LONG_HEAD].copy_from_slice(&values[4][..LONG_HEAD]);
    let twin = std::mem::replace(&mut values[4], reply);
    assert_eq!(desk.revealed(g, &values), Err(Abort::Nobody));
    let flag = [&state.awaits()[..], &flags[4][LONG_HEAD..]].concat();
    assert_eq!(ran(parties[4].on_flag(state, &flag)).err(), Some(Abort::Nobody));
    values[4] = twin;
    assert!(desk.revealed(g, &values).is_ok());
    assert!(ran(parties[4].on_flag(list.revealed(4, b"wanted").0, &flags[4])).is_ok());
}

/// A signer that answers Commit and makes no next offer is not named.
#[test]
fn a_missing_offer_is_silence() {
    let mut meter = Meter::new(10);
    meter.tamper(|hop, mut m| {
        if hop.from_party && hop.party == 4 && m.len() > 10_000 {
            m.truncate(m.len() - HEAD - 48);
        }
        Some(m)
    });
    let (g, parties) = (&BOUND.0, &BOUND.1);
    let offers = runs::offer(&mut meter, g, parties, SET, |i| bytes(i, 30)).unwrap();
    let run = |meter: &mut Meter, offers, k| {
        runs::session(meter, g, parties, SET, offers, b"m", |_| b"m", |i| bytes(i, k))
    };
    let next = run(&mut meter, offers, 32).unwrap().1;
    assert_eq!(run(&mut meter, next, 34).err().as_deref(), Some("Nobody"));
}

#[test]
fn neither_form_takes_the_keys_of_the_other() {
    let row = Row::find_form(2, 3, 10, 0, false).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("bound/forms", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(rime_wider::enrol).collect();
    let (plain, marked) = (rime_wider::describe(&row, &keys).unwrap(), bound::describe(&row, &keys).unwrap());
    assert_eq!((marked[0], &marked[1..5], &marked[69..]), (plain[0] + 128, &plain[1..5], &plain[69..]));
    // The mark on the first byte alone, with the digest of the plain row, and a description that ends in its name.
    let first_alone = [&marked[..1], &plain[1..]].concat();
    assert_eq!(bound::relay(&first_alone).err(), Some(Abort::Refused));
    assert_eq!(bound::relay(&marked[..68]).err(), Some(Abort::Malformed));
    let malformed = Some(Abort::Malformed);
    assert_eq!(rime_wider::KeyGen::start(&seeds[0], 1, &marked, &[1; 32]).err(), malformed);
    assert_eq!(bound::KeyGen::start(&seeds[0], 1, &plain, &[1; 32]).err(), malformed);
    assert_eq!(
        [rime_wider::Relay::new(&marked).err(), bound::relay(&plain).err(), bound::relay(&[]).err()],
        [malformed; 3]
    );
    // The same seed and bytes give other entries under the option.
    let first = rime_wider::KeyGen::start(&seeds[0], 1, &plain, &[1; 32]).unwrap().1;
    assert_ne!(first[..64], bound::KeyGen::start(&seeds[0], 1, &marked, &[1; 32]).unwrap().1[..64]);
    // Dealt keys.
    let loads = |k| {
        let (record, parcels) = bound::deal(&row, &keys, &fixed("bound/deal", k)).unwrap();
        Signer::load(&row, &seeds[0], 1, &record, &keys, &parcels[0]).is_ok().then_some((record, parcels))
    };
    let (record, parcels) = (0..10).find_map(loads).unwrap();
    assert_eq!((record[0], Group::read(&record).unwrap().row().cover()), (130, row.cover()));
    assert_eq!(rime_wider::Group::read(&record).err(), malformed);
    assert_eq!(rime_wider::Signer::load(&row, &seeds[0], 1, &record, &keys, &parcels[0]).err(), malformed);
    let shown = Group::read(&record).unwrap().row();
    assert_eq!(parts::load(&shown, &seeds[0], 1, &record, &keys, &parcels[0]).err(), malformed);
    assert_eq!(parts::load_checking(&row, &seeds[0], 1, &record, &keys, &parcels[0], &[7]).err(), malformed);
    let (other, others) = rime_wider::deal(&row, &keys, &fixed("bound/deal", 0)).unwrap();
    assert_eq!([Group::read(&other).err(), Group::read(&record[..4]).err()], [malformed; 2]);
    assert_eq!(Signer::load(&row, &seeds[0], 1, &other, &keys, &others[0]).err(), malformed);
    // A record of another row, and one with the digest of another party's parcel changed.
    let ramp = Row::find(7, 10, 0).unwrap();
    assert_eq!(Signer::load(&ramp, &seeds[0], 1, &record, &keys, &parcels[0]).err(), malformed);
    assert_eq!(Signer::load_checking(&ramp, &seeds[0], 1, &record, &keys, &parcels[0], 127).err(), malformed);
    let mut copy = record.clone();
    *copy.last_mut().unwrap() ^= 1;
    let carrier = Some(Abort::Coordinator);
    assert_eq!(Signer::load(&row, &seeds[0], 1, &copy, &keys, &parcels[0]).err(), carrier);
    assert_eq!(Signer::load_checking(&row, &seeds[0], 1, &copy, &keys, &parcels[0], 7).err(), carrier);
    // With the mark taken off, the digest of the row fails.
    let mut bare = record.clone();
    bare[0] -= 128;
    assert_eq!(rime_wider::Group::read(&bare).err(), malformed);
    // Loads test the enrolments and the set, and a row with no test has no bound key.
    let mut moved = keys.clone();
    moved.swap(1, 2);
    assert_eq!(Signer::load(&row, &seeds[0], 1, &record, &moved, &parcels[0]).err(), Some(Abort::Refused));
    let checking = |keys: &[Vec<u8>], i, s| {
        Signer::load_checking(&row, &seeds[0], i, &record, keys, &parcels[0], s).err()
    };
    assert_eq!(checking(&keys, 1, 7), None);
    assert_eq!(
        [checking(&moved, 1, 7), checking(&keys, 1, 14), checking(&keys, 0, 7)],
        [Some(Abort::Refused); 3]
    );
    // A party that was checked on one set commits for no other.
    let p = Signer::load_checking(&row, &seeds[0], 1, &record, &keys, &parcels[0], 7).unwrap();
    for (s, refusal) in [(7u64, None), (11, Some(Abort::Refused))] {
        let (o, out) = p.on_offer(&[&p.id()[..16], &NAME].concat(), &[2; 48]).unwrap();
        let request = [&o.awaits()[..], &s.to_le_bytes(), &out[HEAD..], &[0; 96]].concat();
        assert_eq!(p.on_commit(o, &request, &LATER).err(), refusal);
    }
    let none = Row::groups(3, 10, [153_945, 6_461], &[(5, 0, [813_290, 34_133])]).unwrap();
    assert_eq!(bound::deal(&none, &keys, &[0; 64]).err(), Some(Abort::Refused));
}

/// A certificate holds under the description of its own form alone.
#[test]
fn a_record_is_checked_under_its_own_description() {
    let row = Row::find_form(2, 3, 10, 0, false).unwrap();
    let seeds: Vec<[u8; 64]> = (0..10).map(|i| fixed("bound/record", i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(rime_wider::enrol).collect();
    let (plain, marked) = (rime_wider::describe(&row, &keys).unwrap(), bound::describe(&row, &keys).unwrap());
    let run = |k: u8| {
        let start = |i: usize| bound::KeyGen::start(&seeds[i], i as u16 + 1, &marked, &[k; 32]).unwrap();
        let (mut runs, mut values): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
        let mut relay = bound::relay(&marked).unwrap();
        loop {
            // The relay tests each signature, in round 8 on the identifier of the record that names the option.
            let mut spoiled = values.clone();
            *spoiled[9].last_mut().unwrap() ^= 1;
            assert_eq!(relay.round(&spoiled).err(), Some(Abort::Nobody));
            let reply = relay.round(&values).unwrap();
            values.clear();
            for run in std::mem::take(&mut runs) {
                // A reply of another length, or with a false signature, gives the run back.
                let Ok(Heard::Back(run, Abort::Malformed)) = run.on_reply(&[]) else { panic!("the run") };
                let mut spoiled = reply.clone();
                spoiled[reply.len() - 100] ^= 1;
                let Ok(Heard::Back(run, Abort::Nobody)) = run.on_reply(&spoiled) else { panic!("the run") };
                match ran(run.on_reply(&reply)).ok()? {
                    bound::Next::Send(run, out) => (runs.push(*run), values.push(out)).0,
                    bound::Next::Done(_, record, certificate) => return Some((record, certificate)),
                }
            }
        }
    };
    let (record, certificate) = (0..10).find_map(run).unwrap();
    assert!(bound::check_record(&marked, &record, &certificate).is_ok());
    assert_eq!(rime_wider::check_record(&plain, &record, &certificate).err(), Some(Abort::Malformed));
    assert_eq!(rime_wider::check_record(&marked, &record, &certificate).err(), Some(Abort::Malformed));
    assert_eq!(bound::check_record(&plain, &record, &certificate).err(), Some(Abort::Malformed));
    for at in [0, 63, 64, certificate.len() - 100] {
        let mut other = certificate.clone();
        other[at] ^= 1;
        assert_eq!(bound::check_record(&marked, &record, &other).err(), Some(Abort::Refused));
    }
    assert_eq!(bound::check_record(&marked, &record, &certificate[1..]).err(), Some(Abort::Refused));
    // The record names the option, and reads under the identifier that the parties certified.
    assert_eq!(rime_wider::Group::read(&record).err(), Some(Abort::Malformed));
    let checked = bound::check_record(&marked, &record, &certificate).unwrap();
    assert_eq!(Group::read(&record).unwrap().id(), checked.id());
}
