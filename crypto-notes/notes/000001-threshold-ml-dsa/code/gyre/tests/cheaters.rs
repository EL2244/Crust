//! Faulty parties beside an honest coordinator. Each run must end well, name its cheaters and name no honest party.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::circuit::Form;
use gyre::coordinator::Event;
use gyre::deal::{Dealing, PARCEL_HEAD, Shape, deal};
use gyre::extension::{plus, read, scaled, times};
use gyre::hash;
use gyre::member::{Member, shape_of};
use gyre::message::*;
use gyre::task::{ID_SIG_BYTES, Identity, Kind, Sharing, Task};
use gyre::transport::{SEAL_BYTES, put_objection, seals, unseal_link};
use gyre::wire::{digest_at, pack, packed, unpack};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::ring::{add, sub};
use net::{Cheat, Group, Net, Party, Plot};

fn committee(t: usize, n: usize, f: usize, label: &'static str) -> (Meter, Net, Group) {
    let mut net = Net::new(n, Seeds::Fixed(label));
    let group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
    (Meter::new(n), net, group)
}

fn parties(marks: &[bool]) -> Vec<usize> {
    (1..=marks.len()).filter(|&s| marks[s - 1]).collect()
}

/// Key generation at 3 of 4 with a cheater as party 2. It gives the failed batches, the liars and the silent.
fn keygen_beside(cheat: Option<Cheat>, plot: Option<Plot>) -> (u64, Vec<usize>, Vec<usize>) {
    let (mut meter, mut net, mut group) = committee(3, 4, 1, "keygen beside a cheater");
    (net.parties[1].cheat, net.parties[1].plot) = (cheat, plot);
    let sharing = net.keygen(&mut meter, &mut group).expect("a key");
    assert!(net.parties.iter().all(|p| p.share.as_ref().unwrap().sharing.name == sharing.name));
    (net.failed, parties(&group.book.lied), parties(&group.book.silent))
}

/// A key at 3 of 4, and then one signature or more with a cheater as party 3.
fn signing_beside(cheat: Option<Cheat>, batch: usize, at_once: usize) -> (u64, Vec<usize>, Vec<usize>) {
    let (mut meter, mut net, mut group) = committee(3, 4, 1, "signing beside a cheater");
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    net.parties[2].cheat = cheat;
    let task = Net::task(&group, Kind::Sign, Some(&sharing), batch, at_once);
    net.sign_many(&mut meter, &mut group, &task, 1).expect("a signature");
    (net.failed, parties(&group.book.lied), parties(&group.book.silent))
}

/// The number of earlier answers of this kind in the batch.
fn count(p: &mut Party, answer: &[u8]) -> usize {
    p.notes.push(vec![answer[0]]);
    p.notes.iter().filter(|note| note[..] == answer[..1]).count() - 1
}

/// Adds or takes one from 40 values of answer number K of this kind.
fn spoil<const KIND: u8, const K: usize>(p: &mut Party, _: &[u8], mut answer: Vec<u8>) -> Option<Vec<u8>> {
    if count(p, &answer) == K && answer[0] == KIND {
        for at in (1..answer.len()).step_by(23).take(40) {
            answer[at] ^= 1;
        }
    }
    Some(answer)
}

/// Changes values from byte AT on in answer number K of this kind.
fn spoil_at<const KIND: u8, const K: usize, const AT: usize>(
    p: &mut Party,
    _: &[u8],
    mut answer: Vec<u8>,
) -> Option<Vec<u8>> {
    if count(p, &answer) == K && answer[0] == KIND {
        for at in (AT..answer.len()).step_by(23).take(40) {
            answer[at] ^= 1;
        }
    }
    Some(answer)
}

/// Puts other bytes in place of answer number K of this kind.
fn swap<const KIND: u8, const K: usize, const BY: u8>(
    p: &mut Party,
    _: &[u8],
    answer: Vec<u8>,
) -> Option<Vec<u8>> {
    Some(if count(p, &answer) == K && answer[0] == KIND { vec![BY] } else { answer })
}

/// Gives K answers in a batch, and then none.
fn falls_silent<const K: usize>(p: &mut Party, _: &[u8], answer: Vec<u8>) -> Option<Vec<u8>> {
    p.notes.push(Vec::new());
    (p.notes.len() <= K).then_some(answer)
}

#[test]
fn no_cheat_no_name() {
    assert_eq!(keygen_beside(None, None), (0, vec![], vec![]));
    assert_eq!(signing_beside(None, 6, 1), (0, vec![], vec![]));
}

#[test]
fn a_false_part_costs_one_batch_and_names_its_sender() {
    // Two rounds of products, four folds and the last fold.
    let each: [Cheat; 7] = [
        spoil::<PARTS, 0>,
        spoil::<PARTS, 1>,
        spoil::<PARTS, 2>,
        spoil::<PARTS, 3>,
        spoil::<PARTS, 4>,
        spoil::<PARTS, 5>,
        spoil::<PARTS, 6>,
    ];
    for (k, cheat) in each.into_iter().enumerate() {
        assert_eq!(keygen_beside(Some(cheat), None), (1, vec![2], vec![]), "round {k}");
    }
    assert_eq!(keygen_beside(Some(spoil::<PARTS, 7>), None), (0, vec![], vec![]));
}

#[test]
fn parts_that_void_attempts_are_still_checked() {
    // False squares, slot factors, cubes, slot tests, products of the rounding and a false D.
    let each: [Cheat; 6] = [
        spoil::<PARTS, 0>,
        spoil::<PARTS, 1>,
        spoil_at::<PARTS, 1, 16_285>,
        spoil::<PARTS, 2>,
        spoil::<PARTS, 3>,
        spoil_at::<PARTS, 3, 44_161>,
    ];
    for cheat in each {
        assert_eq!(signing_beside(Some(cheat), 3, 1), (1, vec![3], vec![]));
    }
}

#[test]
fn a_false_complaint_names_the_complainer() {
    assert_eq!(keygen_beside(Some(swap::<PARTS, 0, COMPLAINT>), None), (1, vec![2], vec![]));
    assert_eq!(keygen_beside(Some(swap::<PARTS, 3, COMPLAINT>), None), (1, vec![2], vec![]));
    assert_eq!(keygen_beside(Some(swap::<TAGS, 0, COMPLAINT>), None), (1, vec![2], vec![]));
    // After the echo a complaint stops nothing.
    assert_eq!(keygen_beside(Some(swap::<SHARES, 0, COMPLAINT>), None), (0, vec![2], vec![]));
    assert_eq!(keygen_beside(Some(swap::<TAGS, 1, COMPLAINT>), None).0, 0);
}

#[test]
fn malformed_answers_name_their_sender_and_fail_no_batch() {
    let each: [Cheat; 9] = [
        swap::<DEAL, 0, DEAL>,
        spoil::<DEAL, 0>,
        swap::<PARTS, 1, PARTS>,
        spoil::<DONE, 0>,
        swap::<TAGS, 0, TAGS>,
        swap::<TAGS, 1, TAGS>,
        swap::<TAGS, 1, COMPLAINT>,
        swap::<TAGS, 1, DONE>,
        swap::<SHARES, 1, SHARES>,
    ];
    for (k, cheat) in each.into_iter().enumerate() {
        assert_eq!(keygen_beside(Some(cheat), None), (0, vec![2], vec![]), "cheat {k}");
    }
}

/// One batch of this kind at 3 of 4 beside party 2, while honest party 4 is off the list as silent. It gives whether the
/// batch passed, and the liars.
fn among_three(cheat: Option<Cheat>, kind: Kind) -> (bool, Vec<usize>) {
    let (mut meter, mut net, mut group) = committee(3, 4, 1, "among three");
    let mut task = Net::task(&group, Kind::Keygen, None, 0, 0);
    if kind != Kind::Keygen {
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        let mut next = net.group(&[0, 1, 2, 3], 3, 1);
        net.link(&mut next, sharing.name, group.committee.name());
        task = match kind {
            Kind::Sign => Net::task(&group, kind, Some(&sharing), 8, 8),
            _ => Task { target: Some(next.committee), ..Net::task(&group, kind, Some(&sharing), 0, 0) },
        };
    }
    (group.book.silent[3], net.parties[1].cheat) = (true, cheat);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    let mut passed = !matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Failed);
    if passed && kind == Kind::Sign {
        passed = net.sign(&mut meter, &mut group, &mut batch, b"message").is_some();
    }
    (passed, parties(&batch.book().lied))
}

#[test]
fn malformed_answers_among_t_members_fail_the_batch_and_name_their_sender() {
    let voids_its_vote: Cheat = |p, d, answer| match d.get(8) {
        Some(&VOTE) => Some(vec![TAGS]),
        _ => swap::<PARTS, 0, COMPLAINT>(p, d, answer),
    };
    let each: [(Cheat, Kind); 12] = [
        (swap::<TAGS, 0, TAGS>, Kind::Keygen),
        (swap::<TAGS, 1, TAGS>, Kind::Keygen),
        (swap::<TAGS, 1, COMPLAINT>, Kind::Keygen),
        (swap::<TAGS, 1, DONE>, Kind::Keygen),
        (voids_its_vote, Kind::Keygen),
        (swap::<SHARES, 1, SHARES>, Kind::Keygen),
        (swap::<SHARES, 2, SHARES>, Kind::Keygen),
        (swap::<TAGS, 1, TAGS>, Kind::Sign),
        (swap::<SHARES, 1, SHARES>, Kind::Sign),
        (swap::<MASK, 0, MASK>, Kind::Sign),
        (swap::<TAGS, 0, TAGS>, Kind::Reshare),
        (swap::<TAGS, 1, TAGS>, Kind::Reshare),
    ];
    for (k, (cheat, kind)) in each.into_iter().enumerate() {
        assert_eq!(among_three(Some(cheat), kind), (false, vec![2]), "cheat {k}");
    }
    for kind in [Kind::Keygen, Kind::Sign, Kind::Reshare] {
        assert_eq!(among_three(None, kind), (true, vec![]));
    }
}

#[test]
fn false_shares_among_2f_plus_1_members_name_nobody_until_the_silent_are_listed_again() {
    assert_eq!(among_three(Some(spoil::<SHARES, 1>), Kind::Keygen), (false, vec![]));
    // An objection is no mark, so it does not put off the longer list.
    let objects_too: Cheat = |p, d, answer| match d.get(8) {
        Some(&TEST) => objects::<0b1000>(p, d, answer),
        _ => spoil::<SHARES, 1>(p, d, answer),
    };
    for cheat in [spoil::<SHARES, 1>, objects_too] {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "listed again");
        (group.book.silent[3], net.parties[1].cheat) = (true, Some(cheat));
        net.keygen(&mut meter, &mut group).expect("a key");
        assert_eq!(
            (net.failed, parties(&group.book.lied), parties(&group.book.silent)),
            (1, vec![2], vec![])
        );
    }
}

#[test]
fn false_tags_change_nothing() {
    for cheat in [spoil::<TAGS, 0>, spoil::<TAGS, 1>] as [Cheat; 2] {
        assert_eq!(keygen_beside(Some(cheat), None), (0, vec![], vec![]));
    }
    let tail: Cheat = |_, _, mut answer| {
        if answer[0] == SHARES {
            *answer.last_mut().unwrap() ^= 1;
        }
        Some(answer)
    };
    assert_eq!(keygen_beside(Some(tail), None), (0, vec![], vec![]));
}

#[test]
fn false_shares_are_dropped_and_name_their_sender() {
    for cheat in [spoil::<SHARES, 0>, spoil::<SHARES, 1>, spoil::<SHARES, 2>] as [Cheat; 3] {
        assert_eq!(keygen_beside(Some(cheat), None), (0, vec![2], vec![]));
    }
    for cheat in [spoil::<SHARES, 1>, spoil::<SHARES, 2>, spoil::<MASK, 0>] as [Cheat; 3] {
        assert_eq!(signing_beside(Some(cheat), 6, 2), (0, vec![3], vec![]));
    }
}

#[test]
fn silence_at_any_stage_fails_no_batch() {
    let each: [Cheat; 14] = [
        falls_silent::<0>,
        falls_silent::<1>,
        falls_silent::<2>,
        falls_silent::<3>,
        falls_silent::<4>,
        falls_silent::<5>,
        falls_silent::<6>,
        falls_silent::<7>,
        falls_silent::<8>,
        falls_silent::<9>,
        falls_silent::<10>,
        falls_silent::<11>,
        falls_silent::<12>,
        falls_silent::<13>,
    ];
    for (k, cheat) in each.into_iter().enumerate() {
        assert_eq!(keygen_beside(Some(cheat), None), (0, vec![], vec![2]), "after {k} answers");
    }
    assert_eq!(keygen_beside(Some(falls_silent::<14>), None), (0, vec![], vec![]));
    for cheat in [falls_silent::<1>, falls_silent::<5>, falls_silent::<21>, falls_silent::<23>] as [Cheat; 4]
    {
        assert_eq!(signing_beside(Some(cheat), 6, 1), (0, vec![], vec![3]));
    }
    // A silent dealer shrinks the batch, and a batch of one attempt then has none left.
    assert_eq!(signing_beside(Some(falls_silent::<0>), 6, 1), (0, vec![], vec![3]));
    assert_eq!(signing_beside(Some(falls_silent::<0>), 1, 1), (1, vec![], vec![3]));
}

#[test]
fn a_late_party_catches_up() {
    for from_party in [false, true] {
        for step in 6..16 {
            let (mut meter, mut net, mut group) = committee(3, 4, 1, "late");
            meter.tamper(move |hop, message| {
                (hop.party != 0 || hop.step != step || hop.from_party != from_party).then_some(message)
            });
            net.keygen(&mut meter, &mut group).unwrap();
            // No resharing follows, since all four hold shares. A round of products runs twice.
            let rounds = if step < 13 { 19 } else { 18 };
            assert_eq!(meter.of(Phase::Keygen).rounds, rounds, "step {step}");
            assert!(
                net.failed == 0 && parties(&group.book.lied).is_empty() && parties(&group.book.silent) == [1]
            );
        }
    }
}

#[test]
fn cheaters_that_take_turns_fail_at_most_f_batches() {
    let (mut meter, mut net, mut group) = committee(5, 7, 2, "turns");
    net.parties[0].cheat = Some(|_, _, answer| (answer[0] != SEED).then_some(answer));
    net.parties[6].cheat = Some(spoil::<PARTS, 6>);
    net.keygen(&mut meter, &mut group).unwrap();
    // The first batch names the party that shows no seed, and the second the sender of the false part.
    assert_eq!((net.failed, parties(&group.book.lied), parties(&group.book.silent)), (2, vec![7], vec![1]));
}

#[test]
fn a_false_seed_or_a_return_after_the_vote_escapes_no_name() {
    let both: Cheat = |p, d, answer| spoil::<PARTS, 0>(p, d, answer).and_then(|a| spoil::<SEED, 1>(p, d, a));
    assert_eq!(keygen_beside(Some(both), None), (1, vec![2], vec![]));
    // Silent at the vote, back at the next round.
    let dodge: Cheat = |p, d, answer| spoil::<PARTS, 0>(p, d, answer).filter(|_| d.get(8) != Some(&VOTE));
    assert_eq!(keygen_beside(Some(dodge), None), (1, vec![], vec![2]));
}

/// The limit that B.8 prints. The end that a notice gives needs no proof, and a strike lists the cheater again.
#[test]
fn a_notice_in_place_of_a_seed_names_no_liar() {
    let ends: Cheat = |p, d, answer| {
        if answer[0] == SEED { Some(vec![DONE]) } else { spoil::<PARTS, 0>(p, d, answer) }
    };
    for (cheat, lied, gone) in [(ends, vec![], vec![3]), (spoil::<PARTS, 0> as Cheat, vec![3], vec![])] {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "notice");
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        net.parties[2].cheat = Some(cheat);
        for _ in 0..1 + gone.len() {
            group.book.gone.fill(false);
            let mut batch = net.open(&mut meter, &group, &task).unwrap();
            assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Failed));
            assert_eq!((parties(&group.book.lied), parties(&group.book.gone)), (lied.clone(), gone.clone()));
        }
    }
}

/// How a cheater deals: from a seed of its choice, with the first item moved, or with a false seal for party 1.
const TRUE: u8 = 0;
const MOVED: u8 = 1;
const SEALED: u8 = 2;
/// With a false seal for party 1, and its item under the key of zeros.
const UNKEYED: u8 = 3;
/// The same, with the name of the key of zeros.
const NAMED: u8 = 4;
/// With a false seal for party 1, and its item moved.
const BOTH: u8 = 5;

fn own_dealing(p: &Party, start: &[u8], how: u8) -> (Shape, Dealing) {
    let (task, party, link) = p.joined.as_ref().unwrap();
    let (shape, party) = (shape_of(task, &start[9..]).unwrap(), *party);
    let mut sealed = seals(&shape, &task.committee, party, &[9; 32], link);
    sealed[SEAL_BYTES - 1] ^= (how >= SEALED) as u8;
    let mut dealing = deal(&shape, party, &[9; 32], &sealed);
    if how == MOVED || how >= UNKEYED {
        let victim = shape.listed.iter().position(|&s| s != party && !shape.seeded(party, s)).unwrap();
        let at: usize = shape.listed[..victim].iter().map(|&s| shape.parcel_len(party, s)).sum();
        dealing.parcels[at + PARCEL_HEAD] ^= (how == MOVED || how == BOTH) as u8;
        if how == NAMED {
            dealing.parcels[SEAL_BYTES..PARCEL_HEAD].copy_from_slice(&hash::key_name(
                &[0; 32],
                &shape.session,
                party,
                1,
            ));
        }
        if how == UNKEYED || how == NAMED {
            let stream = |key| hash::points(key, &shape.session, party, 1, shape.len);
            let (item, old, new) = (
                unpack(&dealing.parcels, PARCEL_HEAD, shape.len).unwrap(),
                stream(&dealing.links[0]),
                stream(&[0; 32]),
            );
            let moved: Vec<_> = (0..shape.len).map(|c| sub(add(item[c], old.0[c]), new.0[c])).collect();
            dealing.parcels[PARCEL_HEAD..shape.parcel_len(party, 1)].copy_from_slice(&packed(&moved));
        }
        let parcel = &dealing.parcels[at..at + shape.parcel_len(party, shape.listed[victim])];
        dealing.header[64 * victim..64 * (victim + 1)].copy_from_slice(&hash::digest(OF_PARCEL, parcel));
        dealing.header.truncate(64 * shape.listed.len());
        // The sum is made anew, so that all parties but the victim pass the test.
        let (gamma, mut sums) =
            (hash::challenge(&shape.named(OF_DEALING, party, &dealing.header)), Vec::new());
        for (i, &to) in shape.listed.iter().enumerate().filter(|pair| shape.seeded(party, *pair.1)) {
            let points = hash::points(&dealing.links[i], &shape.session, party, to, shape.len);
            let (mut sum, mut power) = (read(&points.0, shape.len - 16), gamma);
            for &point in &points.0[..shape.len - 16] {
                sum = plus(&sum, &scaled(point, &power));
                power = times(&power, &gamma);
            }
            sums.extend(sum);
        }
        pack(&mut dealing.header, &sums, 0, sums.len());
    }
    (shape, dealing)
}

/// Sends its own dealing under a true signature, and goes on faithfully from it. Later it shows the seed SHOWN.
fn deals<const HOW: u8, const SHOWN: u8>(p: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let (task, party, link) = p.joined.clone().unwrap();
    if delivery.get(8) == Some(&START) {
        let (shape, dealing) = own_dealing(p, delivery, HOW);
        p.notes = vec![delivery.to_vec()];
        let sig = p.identity.sign_any(HEADER, &shape.named(OF_HEADER, party, &dealing.header), &[0; 64]);
        return Some([&[DEAL], &dealing.header[..], &sig, &dealing.parcels].concat());
    }
    if delivery.get(8) != Some(&TEST) {
        return None;
    }
    let ((shape, dealing), body) = (own_dealing(p, &p.notes[0], HOW), &delivery[9..]);
    let d = body[0] as usize;
    let (mut at, mut keys) = (1 + d + d * (shape.header_len() + ID_SIG_BYTES), Vec::new());
    for dealer in body[1..1 + d].iter().map(|&s| s as u32) {
        let key =
            || unseal_link(&shape, dealer, party, &link, &body[at..], &digest_at(body, at + SEAL_BYTES));
        keys.push(if dealer == party { [0; 32] } else { key().unwrap() });
        at += shape.parcel_len(dealer, party);
    }
    p.member.insert(Member::replay(task, party, shape, [SHOWN; 32], dealing, keys)).step(None, delivery).ok()
}

#[test]
fn a_dealer_that_cheats_one_receiver_is_named() {
    assert_eq!(keygen_beside(None, Some(deals::<MOVED, 9>)), (1, vec![2], vec![]));
    // The same dealing with no point moved is a good one.
    assert_eq!(keygen_beside(None, Some(deals::<TRUE, 9>)), (0, vec![], vec![]));
}

#[test]
fn a_dealer_with_another_seed_gets_no_honest_party_named() {
    assert_eq!(keygen_beside(Some(spoil::<PARTS, 1>), Some(deals::<TRUE, 8>)), (1, vec![2], vec![]));
}

/// Objects to the parties in the bits of AGAINST, in place of its answer to the test.
fn objects<const AGAINST: u8>(p: &mut Party, delivery: &[u8], answer: Vec<u8>) -> Option<Vec<u8>> {
    if delivery.get(8) != Some(&TEST) {
        return Some(answer);
    }
    let ((task, party, _), mut out) = (p.joined.as_ref().unwrap(), vec![OBJECT]);
    for dealer in (1..8).filter(|s| AGAINST >> s & 1 == 1) {
        put_objection(&mut out, &p.identity, &task.committee, *party, dealer, &[0; 64]);
    }
    Some(out)
}

/// One batch of key generation at 3 of 4 beside party 2: whether it passed, its rounds, and the book.
fn one_batch(cheat: Option<Cheat>, plot: Option<Plot>) -> (bool, u64, Vec<usize>, Vec<usize>, usize) {
    let (mut meter, mut net, mut group) = committee(3, 4, 1, "one batch");
    (net.parties[1].cheat, net.parties[1].plot) = (cheat, plot);
    meter.begin(Phase::Keygen);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    let passed = matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Key(..));
    let book = &group.book;
    (
        passed,
        meter.of(Phase::Keygen).rounds,
        parties(&book.lied),
        parties(&book.silent),
        book.objections.len(),
    )
}

#[test]
fn an_objection_costs_two_rounds() {
    assert_eq!(one_batch(None, None), (true, 15, vec![], vec![], 0));
    // A true one, against the false seal of party 2, and a false one by party 2.
    assert_eq!(one_batch(None, Some(deals::<SEALED, 9>)), (true, 17, vec![], vec![], 1));
    assert_eq!(one_batch(Some(objects::<0b1000>), None), (true, 17, vec![], vec![], 1));
}

#[test]
fn a_dealer_must_answer_truly() {
    let none: Cheat = |_, _, answer| (answer[0] != ANSWER).then_some(answer);
    let plot = Some(deals::<SEALED, 9> as Plot);
    assert_eq!(one_batch(Some(none), plot), (false, 4, vec![], vec![2], 1));
    assert_eq!(one_batch(Some(swap::<ANSWER, 0, ANSWER>), plot), (false, 4, vec![2], vec![], 1));
    assert_eq!(one_batch(Some(spoil::<ANSWER, 0>), plot), (false, 7, vec![2], vec![], 1));
    // A member that holds no key from a dealer takes no points from it, even if they fit the key of zeros.
    for plot in [deals::<UNKEYED, 9>, deals::<NAMED, 9>] as [Plot; 2] {
        assert_eq!(one_batch(Some(spoil::<ANSWER, 0>), Some(plot)), (false, 7, vec![2], vec![], 1));
    }
    for cheat in [none, spoil::<ANSWER, 0>] {
        assert_eq!(keygen_beside(Some(cheat), plot).0, 1);
    }
}

#[test]
fn points_are_tested_after_a_true_answer() {
    // Party 1 objects to the seal, takes the true key, finds its points off the sum, and complains with no part sent.
    assert_eq!(one_batch(None, Some(deals::<BOTH, 9>)), (false, 7, vec![2], vec![], 1));
}

#[test]
fn bad_objections_name_their_sender() {
    let spoiled: Cheat = |p, d, answer| objects::<0b1000>(p, d, answer).and_then(|a| tail::<OBJECT>(p, d, a));
    let late: Cheat = |p, d, answer| match d.get(8) {
        Some(&SUMS) => objects::<0b1000>(p, &[0, 0, 0, 0, 0, 0, 0, 0, TEST], answer),
        _ => Some(answer),
    };
    // More than f, none, against itself, with a false signature, and after the test.
    for cheat in [objects::<0b1010>, objects::<0>, objects::<0b100>, spoiled, late] {
        let (passed, _, lied, silent, filed) = one_batch(Some(cheat), None);
        assert_eq!((passed, lied, silent, filed), (true, vec![2], vec![], 0));
    }
    // An objector that complains after a true answer.
    let complains: Cheat = |p, d, answer| match d.get(8) {
        Some(&ANSWERED) => Some(vec![COMPLAINT]),
        _ => objects::<0b1000>(p, d, answer),
    };
    assert_eq!(one_batch(Some(complains), None), (false, 7, vec![2], vec![], 1));
}

#[test]
fn one_objection_sent_twice_names_its_sender() {
    let twice: Cheat = |p, d, answer| {
        let once = objects::<0b1000>(p, d, answer)?;
        Some(if once[0] == OBJECT { [&once[..], &once[1..]].concat() } else { once })
    };
    // At f = 2 a party may make two objections, if they differ.
    for (cheat, lied, filed) in [(objects::<0b11000> as Cheat, vec![], 2), (twice, vec![2], 0)] {
        let (mut meter, mut net, mut group) = committee(5, 7, 2, "twice");
        net.parties[1].cheat = Some(cheat);
        let task = Net::task(&group, Kind::Keygen, None, 0, 0);
        assert!(net.until(&mut meter, &mut group, &task).is_some() && net.failed == 0);
        assert_eq!((parties(&group.book.lied), group.book.objections.len()), (lied, filed));
    }
}

#[test]
fn an_objection_lasts_for_later_batches() {
    for (plot, cheat, lied) in [
        (None, None, vec![]),
        (None, Some(objects::<0b1000> as Cheat), vec![2]),
        (Some(deals::<SEALED, 9> as Plot), None, vec![2]),
    ] {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "lasting");
        // Party 2 objects to party 3, or gives party 1 cause to object.
        (net.parties[1].cheat, net.parties[1].plot) =
            if plot.is_some() { (None, plot) } else { (Some(objects::<0b1000> as Cheat), None) };
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        (net.parties[1].cheat, net.parties[1].plot) = (cheat, plot);
        // A replayed member knows no link seed, so the cheater adds its own.
        **net.parties[1].share.as_mut().unwrap().link = group.links[1];
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        net.prepare(&mut meter, &mut group, &task).unwrap();
        // The pair now takes a fresh encapsulation, at no round. A second objection is a lie, and so is a false seal.
        assert_eq!((parties(&group.book.lied), group.book.objections.len()), (lied, 1));
        assert_eq!(net.failed, plot.is_some() as u64);
        if plot.is_none() && cheat.is_none() {
            assert_eq!(meter.of(Phase::Offline).rounds, 20);
        }
    }
}

#[test]
fn a_late_objector_is_silent_and_a_complainer_still_answers() {
    let (mut meter, mut net, mut group) = committee(5, 7, 2, "late objector");
    net.parties[6].plot = Some(deals::<SEALED, 9>);
    meter.tamper(|hop, message| (hop.party != 0 || hop.step != 2).then_some(message));
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    meter.begin(Phase::Keygen);
    net.until(&mut meter, &mut group, &task).unwrap();
    assert_eq!((net.failed, parties(&group.book.lied), group.book.objections.len()), (0, vec![], 0));
    // Party 7 cheats party 4, which complains, and party 6 objects to party 4.
    let (mut meter, mut net, mut group) = committee(5, 7, 2, "complainer");
    net.parties[6].plot = Some(deals::<MOVED, 9>);
    net.parties[5].cheat = Some(objects::<0b10000>);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Failed));
    assert_eq!(
        (parties(&group.book.lied), parties(&group.book.silent), group.book.objections.len()),
        (vec![7], vec![], 1)
    );
}

/// Says that it lacks tags whenever a message of this kind comes.
fn lacks<const KIND: u8>(_: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    (delivery.get(8) == Some(&KIND)).then(|| [&[LACK], &delivery[..4]].concat())
}

#[test]
fn a_false_claim_to_lack_tags() {
    // At votes it is met by signatures, and then named.
    assert_eq!(one_batch(Some(spoil::<PARTS, 1>), Some(lacks::<VOTED>)), (false, 15, vec![2], vec![2], 0));
    // No honest party lacks tags at these messages.
    for plot in [lacks::<START>, lacks::<TEST>, lacks::<SUMS>] as [Plot; 3] {
        assert_eq!(keygen_beside(None, Some(plot)), (0, vec![2], vec![]));
    }
    // Before the lock a disclosure may need its seed, so it is met by signatures here too.
    assert_eq!(keygen_beside(None, Some(lacks::<ECHOED>)), (0, vec![2], vec![]));
    // Here the others go on without it.
    assert_eq!(keygen_beside(None, Some(lacks::<OPENED>)), (0, vec![], vec![]));
}

#[test]
fn false_tags_among_t_members_name_no_honest_party() {
    fn false_tags(mut answer: Vec<u8>) -> Vec<u8> {
        if answer[0] == TAGS || answer[0] == SHARES {
            let len = answer.len();
            answer[len - 64..].fill(0);
        }
        answer
    }
    let plays: [(Cheat, bool, Vec<usize>, Vec<usize>); 3] = [
        (|_, _, a| Some(false_tags(a)), true, vec![], vec![]),
        (|p, d, a| spoil::<ATTESTED, 0>(p, d, false_tags(a)), false, vec![2], vec![]),
        (|_, _, a| Some(false_tags(a)).filter(|a| a[0] != ATTESTED), false, vec![], vec![2]),
    ];
    for (cheat, passes, lied, silent) in plays {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "three members");
        net.parties[1].cheat = Some(cheat);
        meter.tamper(|hop, message| (hop.party != 3).then_some(message));
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        let passed = matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Key(..));
        assert_eq!((passed, parties(&group.book.lied), parties(&group.book.silent)), (passes, lied, silent));
    }
}

/// A key at 3 of 4 among the first four of eight parties, with the stored share as party 1 spoiled on request.
fn keyed(spoiled: bool) -> (Meter, Net, Group, Sharing) {
    let (mut meter, mut net) = (Meter::new(8), Net::new(8, Seeds::Fixed("stored")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    net.parties[0].share.as_mut().unwrap().s1.0[5] ^= spoiled as u32;
    (meter, net, group, sharing)
}

#[test]
fn a_false_stored_share_neither_stops_signing_nor_bends_a_resharing() {
    for spoiled in [false, true] {
        let (mut meter, mut net, mut group, sharing) = keyed(spoiled);
        let mut next = net.group(&[4, 5, 6, 7], 3, 1);
        let (moved, erase) = net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
        let task = Net::task(&next, Kind::Sign, Some(&moved), 6, 1);
        net.sign_many(&mut meter, &mut next, &task, 1).unwrap();
        assert!(erase && parties(&next.book.lied).is_empty() && net.parties[1].share.is_none());
        let (mut meter, mut net, mut group, sharing) = keyed(spoiled);
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 6, 1);
        net.sign_many(&mut meter, &mut group, &task, 1).unwrap();
        assert_eq!((net.failed, parties(&group.book.lied)), (0, if spoiled { vec![1] } else { vec![] }));
    }
}

#[test]
fn cheaters_in_a_resharing() {
    let plays: [(Cheat, u64); 3] =
        [(swap::<TAGS, 0, COMPLAINT>, 1), (spoil::<GIVE, 0>, 0), (spoil::<DEAL, 0>, 0)];
    for (cheat, failed) in plays {
        let (mut meter, mut net, mut group, sharing) = keyed(false);
        net.parties[3].cheat = Some(cheat);
        let mut next = net.group(&[3, 4, 5, 6, 7], 3, 1);
        assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
        assert_eq!((net.failed, parties(&group.book.lied)), (failed, vec![4]));
    }
}

#[test]
fn an_objection_in_a_resharing() {
    let (mut meter, mut net, mut group, sharing) = keyed(false);
    net.parties[3].cheat = Some(objects::<0b10>);
    let mut next = net.group(&[4, 5, 6, 7], 3, 1);
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    assert_eq!((net.failed, parties(&group.book.lied), meter.of(Phase::Reshare).rounds), (0, vec![], 11));
}

#[test]
fn a_missing_newcomer_holds_back_erasure() {
    let (mut meter, mut net, mut group, sharing) = keyed(false);
    meter.tamper(|hop, message| (hop.party != 7).then_some(message));
    let mut next = net.group(&[4, 5, 6, 7], 3, 1);
    assert!(!net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    assert!(net.parties[7].share.is_none());
}

#[test]
fn repeated_fresh_bytes_disclose_another_seed_in_another_batch() {
    let disclosed = |without_fourth: bool| {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "repeated");
        net.parties[1].cheat = Some(swap::<PARTS, 0, COMPLAINT>);
        let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let kept = seen.clone();
        meter.tamper(move |hop, message| {
            if hop.party == 0 && hop.from_party && message.len() == 33 {
                *kept.borrow_mut() = message.clone();
            }
            (hop.party != 3 || !without_fourth).then_some(message)
        });
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Failed));
        seen.take()
    };
    assert!(disclosed(false)[0] == SEED && disclosed(false) == disclosed(false));
    assert_ne!(disclosed(false), disclosed(true));
}

/// The kinds of message that have a place after an answer. The marks say that the member has locked or voted.
fn in_turn(answer: u8, locked: bool, voted: bool, signing: bool) -> &'static [u8] {
    match (answer, locked) {
        (0, _) => &[START],
        (DEAL, _) => &[TEST],
        (OBJECT, _) => &[OBJECTED, ANSWERED],
        (PARTS, _) => &[SUMS, AGAIN, VOTE, OBJECTED, ANSWERED],
        (COMPLAINT, _) => &[VOTE, OBJECTED, ANSWERED],
        (TAGS, false) if voted => &[VOTED],
        (TAGS, false) => &[ECHOED, VOTE, OBJECTED, ANSWERED],
        (SHARES, false) => &[OPENED, VOTE, OBJECTED],
        (TAGS, true) => &[ECHOED],
        (SHARES, true) => &[OPENED],
        (MASK | DONE, true) if signing => &[SIGN, SIGN_APPROVED],
        _ => &[],
    }
}

/// An honest party that is offered each message under every kind that has no place, before and after it takes it.
fn probed(p: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let (kind, member) = (p.joined.as_ref().unwrap().0.kind, p.member.as_mut().unwrap());
    if p.notes.is_empty() {
        p.notes.push(vec![0; 4]);
    }
    let (mut at, mut answer) = (0, None);
    while at < delivery.len() {
        let len = u32::from_le_bytes(delivery[at + 4..at + 8].try_into().unwrap()) as usize;
        let (message, state) = (&delivery[at..at + 8 + len], &mut p.notes[0]);
        at += 8 + len;
        if message[0] < state[3] {
            continue;
        }
        let probe = |member: &mut Member, state: &[u8]| {
            let allowed = in_turn(state[0], state[1] == 1, state[2] == 1, kind == Kind::Sign);
            for other in (0..17).filter(|other| !allowed.contains(other)) {
                let offered = [&[state[3]], &message[1..8], &[other], &message[9..]].concat();
                assert_eq!(
                    member.step(Some(&p.identity), &offered),
                    Err(Abort::OutOfTurn),
                    "{other} after {state:?}"
                );
            }
        };
        probe(member, state);
        let bytes = member.step(Some(&p.identity), message).unwrap();
        let locks = if kind == Kind::Reshare { ECHOED } else { OPENED };
        state[1] |= (message[8] == locks && bytes[0] != COMPLAINT) as u8;
        state[2] |= (message[8] == VOTE) as u8;
        state[0] = if bytes[0] == ANSWER { state[0] } else { bytes[0] };
        state[3] += 1;
        probe(member, state);
        answer = Some(bytes);
    }
    answer
}

#[test]
fn each_message_has_its_turn() {
    let (short, wide) = (Form::Short, Form::Wide);
    for (plot, form) in [
        (None, short),
        (None, wide),
        (Some(deals::<MOVED, 9> as Plot), short),
        (Some(deals::<SEALED, 9>), short),
    ] {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "turns of messages");
        group.form = form;
        (net.parties[0].plot, net.parties[1].plot) = (Some(probed as Plot), plot);
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        if plot.is_none() {
            let task = Net::task(&group, Kind::Sign, Some(&sharing), 4, 1);
            net.sign_many(&mut meter, &mut group, &task, 2).unwrap();
            net.parties[3].cheat = Some(objects::<0b10>);
            let mut next = net.group(&[0, 1, 2, 3], 3, 1);
            net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
        }
        assert!(!group.book.lied[0] && !group.book.silent[0]);
    }
}

/// Changes the last byte but one of an answer of this kind. Each answer must have two bytes or more.
fn tail<const KIND: u8>(_: &mut Party, _: &[u8], mut answer: Vec<u8>) -> Option<Vec<u8>> {
    let last = answer.len() - 2;
    answer[last] ^= (answer[0] == KIND) as u8;
    Some(answer)
}

#[test]
fn the_coordinator_tests_each_parcel_gift_and_objection() {
    // At 3 of 4 the first parcel or gift follows four digests, and a dealing has two sums of 46 bytes.
    let parcel = spoil_at_one::<DEAL, { 1 + 256 + 92 + ID_SIG_BYTES }>;
    assert_eq!(keygen_beside(Some(parcel), None), (0, vec![2], vec![]));
    let short: Cheat = |_, _, answer| Some(answer[..answer.len() - (answer[0] == GIVE) as usize].to_vec());
    let long: Cheat = |_, _, answer| Some([&answer[..], &vec![0; (answer[0] == GIVE) as usize]].concat());
    for cheat in [spoil_at_one::<GIVE, { 1 + 256 + ID_SIG_BYTES }>, short, long] {
        let (mut meter, mut net, mut group, sharing) = keyed(false);
        net.parties[3].cheat = Some(cheat);
        let mut next = net.group(&[4, 5, 6, 7], 3, 1);
        assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
        assert_eq!(parties(&group.book.lied), [4]);
    }
    // Party 2 sends an objection of party 1 ahead of its own.
    let (mut meter, mut net, mut group) = committee(5, 7, 2, "relayed");
    net.parties[1].cheat = Some(|p, delivery, answer| {
        let other = Identity::new(&Seeds::Fixed("relayed").get("identity", 0, 0))?;
        let (who, mut out) = (&p.joined.as_ref()?.0.committee, vec![OBJECT]);
        put_objection(&mut out, &other, who, 1, 3, &[0; 64]);
        put_objection(&mut out, &p.identity, who, 2, 3, &[0; 64]);
        Some(if delivery.get(8) == Some(&TEST) { out } else { answer })
    });
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    assert!(net.until(&mut meter, &mut group, &task).is_some());
    assert_eq!((parties(&group.book.lied), group.book.objections.len()), (vec![2], 0));
    // A lack of tags at a message that is yet to come.
    let ahead: Cheat = |_, delivery, answer| match delivery.get(8) {
        Some(&TEST) => Some(vec![LACK, 2, 0, 0, 0]),
        _ => Some(answer),
    };
    assert_eq!(keygen_beside(Some(ahead), None), (0, vec![2], vec![]));
}

/// Flips one bit of byte AT in each answer of this kind.
fn spoil_at_one<const KIND: u8, const AT: usize>(
    _: &mut Party,
    _: &[u8],
    mut answer: Vec<u8>,
) -> Option<Vec<u8>> {
    if answer[0] == KIND {
        answer[AT] ^= 1;
    }
    Some(answer)
}

#[test]
fn the_coordinator_filters_what_it_relays() {
    // A parcel that does not fit its header, and a gift that does not fit its digest.
    assert_eq!(keygen_beside(Some(tail::<DEAL>), None), (0, vec![2], vec![]));
    let (mut meter, mut net, mut group, sharing) = keyed(false);
    net.parties[3].cheat = Some(tail::<GIVE>);
    let mut next = net.group(&[4, 5, 6, 7], 3, 1);
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    assert_eq!(parties(&group.book.lied), [4]);
    // A false hello is not listed, so the others go on.
    for at in [0, 100, 3000] {
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "hello");
        meter.tamper(move |hop, mut message| {
            if hop.party == 1 && hop.step == 0 && hop.from_party {
                message[at] ^= 1;
            }
            Some(message)
        });
        meter.begin(Phase::Keygen);
        let task = Net::task(&group, Kind::Keygen, None, 0, 0);
        let Some((_, Event::Key(_, holders, _))) = net.until(&mut meter, &mut group, &task) else {
            panic!("no key")
        };
        assert_eq!((holders, net.failed), (vec![1, 3, 4], 0));
    }
}

#[test]
fn objections_are_counted_across_batches() {
    let (mut meter, mut net, mut group) = committee(3, 4, 1, "counted");
    net.parties[1].cheat = Some(objects::<0b1000>);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    net.parties[1].cheat = Some(objects::<0b10>);
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
    net.prepare(&mut meter, &mut group, &task).unwrap();
    assert_eq!((parties(&group.book.lied), group.book.objections.len()), (vec![2], 1));
}

#[test]
fn too_few_gifts_or_certificates_fail_the_batch() {
    for count in [1, 2] {
        let (mut meter, mut net, mut group, sharing) = keyed(false);
        (0..count).for_each(|i| net.parties[i].cheat = Some(tail::<GIVE>));
        let mut next = net.group(&[4, 5, 6, 7], 3, 1);
        net.link(&mut next, sharing.name, group.committee.name());
        let task =
            Task { target: Some(next.committee), ..Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0) };
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        assert_eq!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Gifts), count == 1);
        let (mut meter, mut net, mut group) = committee(3, 4, 1, "certificates");
        meter.tamper(move |hop, mut message| {
            if hop.party < count && hop.from_party && message.len() == 1 + ID_SIG_BYTES {
                message[9] ^= 1;
            }
            Some(message)
        });
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        assert_eq!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Key(..)), count == 1);
    }
}
