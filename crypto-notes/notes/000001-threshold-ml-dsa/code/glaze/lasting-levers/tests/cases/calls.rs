//! From Weigh to Answer: views, Check, proofs, marks, bytes and rounds.
use crate::common::LEVERS;
use crate::common::host::{Ask, Disk};
use crate::common::play::{self, Play, refusals, sent, why};
use crate::common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_joined::wire;
use glaze_lasting_levers::beside;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::coordinator::{Block, commit_request};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pool::{Levers, Request};
use glaze_lasting_levers::zq::Zq;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use moulin_mpc::engine::Plain;

const STATE: Option<Abort> = Some(Abort::State);
const FORM: Option<Abort> = Some(Abort::Form);
const CLASS: Option<Abort> = Some(Abort::LaneClass);
const COLUMN: Option<Abort> = Some(Abort::Column);
const TAG: Option<Abort> = Some(Abort::Tag);
const PROOF: Option<Abort> = Some(Abort::Proof);

/// Changes value x among count packed values that begin at byte at.
fn changed(bytes: &mut [u8], at: usize, count: usize, x: usize, change: impl Fn(Fp) -> Fp) {
    let end = at + (44 * count).div_ceil(8);
    let mut values = wire::get_fps(&bytes[at..end], count).expect("values");
    values[x] = change(values[x]);
    bytes[at..end].copy_from_slice(&wire::put_fps(&values));
}

/// Bytes of a message of Check, and of the listed part of a proof after its path.
const KB: usize = 179;
const LISTED: usize = 4318;

#[test]
fn a_failed_test_of_the_view_spends_the_block() {
    let mut p = Play::new(5, 1, 8, 8);
    p.ready();
    let (parts, sums) = (p.parts(), 12 + 110);
    let flip = |at: usize| move |r: &mut Vec<u8>| r[at] ^= 1;
    let fill = |at: usize| move |r: &mut Vec<u8>| r[at..at + 6].fill(0xff);
    #[allow(clippy::type_complexity)]
    let cases: [(&dyn Fn(&mut Vec<u8>), _); 5] = [
        (&flip(12 + 21), STATE),
        (&fill(12 + 44), FORM),
        (&fill(sums), FORM),
        (&|r| r.push(0), FORM),
        (&|r| r.truncate(100), FORM),
    ];
    for (b, (change, due)) in cases.into_iter().enumerate() {
        let mut block = p.scored(&parts, b);
        let (_, request) = p.proved(&mut block, b);
        let mut false_one = request.clone();
        change(&mut false_one);
        assert_eq!(
            (p.one(0, Ask::Weigh, &false_one).err(), p.one(0, Ask::Weigh, &request).err()),
            (due, STATE)
        );
        assert!(p.one(1, Ask::Weigh, &request).is_ok());
    }
    assert_eq!(p.pooled(), [true; 5]);
}

#[test]
fn false_sums_end_the_pool_and_mark_nobody() {
    let mut p = Play::new(5, 1, 1, 1);
    let (count, sums) = (5 * p.layout().squares(), 12 + 110);
    // A difference at all parties or at one, a share of the link at one, and shares off their leaf.
    for case in 0..6 {
        p.again();
        p.ready();
        let parts = p.parts();
        match case {
            4 => p.hosts[2].signer.bend_share(Some(0), 0, 1),
            5 => p.hosts[2].signer.bend_share(None, 0, 1),
            _ => {}
        }
        let mut block = p.scored(&parts, 0);
        let mut each = vec![p.proved(&mut block, 0).1; 5];
        match case {
            0 => each.iter_mut().for_each(|r| changed(r, sums, count, count - 1, |x| x + Fp::ONE)),
            1 => changed(&mut each[0], sums, count, 0, |x| x + Fp::ONE),
            2 => changed(&mut each[0], 12 + 44, 4, 1, |x| x + Fp::ONE),
            3 => each[0][sums - 23] ^= 1,
            _ => {}
        }
        let replies = sent(p.ask(Ask::Weigh, &each));
        let said = p.ask(Ask::Answer, &block.answer_requests(&replies).expect("requests"));
        let mut due = [[CLASS, TAG, TAG, TAG, PROOF, PROOF][case]; 5];
        due[2] = if case < 4 { due[2] } else { CLASS };
        assert_eq!(refusals(&said), due, "case {case}");
        assert_eq!((p.pooled(), p.marks()), (vec![false; 5], vec![vec![]; 5]));
    }
}

#[test]
fn a_false_coin_is_refused_at_its_call_alone() {
    let mut p = Play::new(5, 1, 2, 2);
    let l = p.layout();
    // An opened square, a first opening, a spare sum and a last opening.
    for case in 0..4 {
        p.again();
        p.upto([5, 6, 6, 6 + l.rounds()][case]);
        let mut replies = p.close();
        let count = [2 * l.sources(), 2 * l.openings(0) + 10, 2 * l.openings(0) + 10, 2][case];
        for r in replies.iter_mut() {
            match case {
                0 => changed(r, 0, count, count - 1, |x| x * Fp::new(4)),
                1 => changed(r, 0, count, count - 11, |x| x + Fp::ONE),
                _ => changed(r, 0, count, count - 1, |x| x + Fp::ONE),
            }
        }
        assert_eq!(p.deliver(&replies), [None; 5]);
        p.ready();
        let parts = p.parts();
        let (mut first, mut second) = (p.scored(&parts, 0), p.scored(&parts, 1));
        assert_eq!(refusals(&p.called(&mut first, 0)), [None; 5], "case {case}");
        assert_eq!(refusals(&p.called(&mut second, 1)), [CLASS; 5], "case {case}");
    }
}

/// The request for Answer with other listed or handed parts.
#[allow(clippy::type_complexity)]
fn parted(request: &[u8], path: usize, change: &dyn Fn(&mut [Vec<u8>], &mut [Vec<u8>])) -> Vec<u8> {
    let (from, each) = (12 + 4 * KB, path + LISTED);
    let mut listed = Vec::from_iter(request[from..from + 4 * each].chunks(each).map(<[u8]>::to_vec));
    let handed = beside::read(&request[from + 4 * each..], 4).expect("frames");
    let mut handed = Vec::from_iter(handed.into_iter().map(<[u8]>::to_vec));
    change(&mut listed, &mut handed);
    let mut out = [&request[..from], &listed.concat()].concat();
    handed.iter().for_each(|one| beside::put(one, &mut out));
    out
}

#[test]
fn a_changed_proof_ends_the_pool_and_marks_nobody() {
    let mut p = Play::new(5, 2, 1, 1);
    #[allow(clippy::type_complexity)]
    let cases: [(&dyn Fn(&mut [Vec<u8>], &mut [Vec<u8>]), _); 12] = [
        (&|_, _| (), None),
        (&|l, _| l[0][0] ^= 1, PROOF),
        (&|l, _| l[3][48] ^= 1, PROOF),
        (&|l, _| l[1][48 + 32 + 900] ^= 1, PROOF),
        (&|l, _| l[2][48 + 32 + 3000] ^= 1, TAG),
        (&|l, _| l[2][48 + 32 + 4000] ^= 1, TAG),
        (&|l, _| l[2][48 + LISTED - 30] ^= 1, TAG),
        (&|_, h| h[0][5] ^= 1, TAG),
        (&|_, h| *h[3].last_mut().expect("a byte") ^= 1, TAG),
        (&|_, h| h[1].truncate(31), FORM),
        (&|_, h| h[1].truncate(200), PROOF),
        (&|l, h| (l.swap(0, 1), h.swap(0, 1)).0, PROOF),
    ];
    for (x, (change, due)) in cases.into_iter().enumerate() {
        p.again();
        p.ready();
        let parts = p.parts();
        let mut block = p.scored(&parts, 0);
        let (_, request) = p.proved(&mut block, 0);
        let mut each = p.weighed(&block, &request);
        each[0] = parted(&each[0], 48, change);
        each[1].push(0);
        assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [due, FORM, None, None, None], "case {x}");
        assert_eq!((p.pooled()[..2].to_vec(), p.marks()), (vec![due.is_none(), false], vec![vec![]; 5]));
    }
}

#[test]
fn a_false_proof_under_true_tags_marks_its_prover() {
    // Party 2 adds 0.014 nat to its scores, and proves from its true witness.
    let mut p = Play::new(5, 2, 1, 1);
    p.ready();
    let parts = p.parts();
    let (mut block, request) = p.revealed(&parts, 0);
    let mut scores = sent(p.ask(Ask::Score, &[request]));
    (0..2).for_each(|k| changed(&mut scores[2], 0, 2, k, |x| x + Fp::new(1 << 33)));
    assert!(block.take_scores(&scores));
    let request = block.prove_request(0, 0);
    let cheat = |x, h: &mut crate::common::host::Host| match x {
        2 => Ok(h.signer.prove_listed(&h.loaded, &request, &[7; 32])?),
        _ => h.block(Ask::Prove, &request, &[7; 32]),
    };
    let replies = sent(p.each(cheat));
    let request = block.weigh_request(&p.hub, &replies).expect("a request");
    let each = p.weighed(&block, &request);
    assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [COLUMN, COLUMN, None, COLUMN, COLUMN]);
    assert_eq!(p.marks(), [vec![2], vec![2], vec![], vec![2], vec![2]]);
    // A false long tag spoils a proof, and a false joined tag a Check. Each gives the same refusal and mark, alone or
    // with the other, and all provers are tested.
    for (proofs, checks) in [(&[1][..], &[][..]), (&[], &[1]), (&[1], &[1]), (&[1, 3], &[4])] {
        let mut p = Play::new(5, 2, 1, 1);
        p.ready();
        let parts = p.parts();
        let mut block = p.scored(&parts, 0);
        proofs.iter().for_each(|&x| p.hosts[x].loaded.store().parts(0).0.long[256 * 19] += 1);
        let (_, request) = p.proved(&mut block, 0);
        checks.iter().for_each(|&x| p.hosts[x].loaded.store().parts(0).0.joined[7] += Zq::ONE);
        let each = p.weighed(&block, &request);
        assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [COLUMN, None, None, None, None]);
        let due = Vec::from_iter((0..5).filter(|x| proofs.contains(x) || checks.contains(x)));
        assert_eq!((p.marks(), p.pooled()[0]), (vec![due, vec![], vec![], vec![], vec![]], false));
    }
    // A false tag of Check is found before any digit is read.
    let mut twin = Play::new(5, 2, 1, 1);
    twin.ready();
    let parts = twin.parts();
    let mut block = twin.scored(&parts, 0);
    twin.hosts[1].loaded.store().parts(0).0.long[256 * 19] += 1;
    let (_, request) = twin.proved(&mut block, 0);
    let mut each = twin.weighed(&block, &request);
    each[0][12 + KB - 1] ^= 1;
    assert_eq!((twin.one(0, Ask::Answer, &each[0]).err(), twin.marks()), (TAG, vec![vec![]; 5]));
}

#[test]
fn a_short_or_false_message_of_check_ends_the_pool() {
    let mut p = Play::new(5, 1, 1, 1);
    p.ready();
    let (parts, size) = (p.parts(), KB);
    let mut block = p.scored(&parts, 0);
    let (_, request) = p.proved(&mut block, 0);
    // After the early test, parties 1 and 3 hold a false tag toward party 2.
    for x in [1, 3] {
        p.hosts[x].loaded.store().parts(2).0.joined[0] += Zq::ONE;
    }
    let mut each = p.weighed(&block, &request);
    each[0].truncate(11 + 4 * size);
    each[1][12 + 4 * size - 40] ^= 1;
    let h = &mut p.hosts[4];
    let write = h.signer.answer(&mut h.loaded, &each[4]).expect("a write");
    assert_eq!(h.signer.resume(&h.loaded).err(), Some(Abort::Unwritten));
    assert_eq!(h.block(Ask::Answer, &each[4], &[7; 32]).map_err(why).err(), Some(Abort::Unwritten));
    h.loaded.written(write).expect("the list that is owed");
    assert_eq!(h.block(Ask::Answer, &each[4], &[7; 32]).map_err(why).err(), STATE);
    assert!(h.signer.resume(&h.loaded).is_ok());
    assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [FORM, TAG, Some(Abort::Column), None, STATE]);
    assert_eq!(p.pooled(), [false, false, false, true, true]);
    assert_eq!(p.marks(), [vec![], vec![], vec![1, 3], vec![], vec![]]);
}

#[test]
fn calls_run_side_by_side_and_keep_their_messages_apart() {
    let mut p = Play::new(5, 2, 2, 2);
    p.ready();
    let parts = p.parts();
    let (mut a, mut b) = (p.scored(&parts, 0), p.scored(&parts, 1));
    let ((ka, first), (kb, second)) = (p.proved(&mut a, 1), p.proved(&mut b, 0));
    let (second, first) = (p.weighed(&b, &second), p.weighed(&a, &first));
    // One answer waits for its resume, and no other starts before it.
    let h = &mut p.hosts[0];
    let write = h.signer.answer(&mut h.loaded, &first[0]).expect("a write");
    h.loaded.written(write).expect("the list that is owed");
    assert_eq!(h.block(Ask::Answer, &second[0], &[7; 32]).map_err(why).err(), STATE);
    let mut responses = vec![h.signer.resume(&h.loaded).expect("a response")];
    responses.extend((1..5).map(|x| p.one(x, Ask::Answer, &first[x]).expect("a response")));
    let signed = [a.combine(ka, &responses), b.combine(kb, &sent(p.ask(Ask::Answer, &second)))];
    signed.iter().for_each(|s| {
        harness::stock::assert_verifies(&parts.0.public.pk, &[], b"m", s.as_ref().expect("signed"))
    });
    p.again();
    p.ready();
    let parts = p.parts();
    let (mut a, mut b) = (p.scored(&parts, 0), p.scored(&parts, 1));
    let (first, second) = (p.proved(&mut a, 1).1, p.proved(&mut b, 0).1);
    let (first, second) = (p.weighed(&a, &first), p.weighed(&b, &second));
    let cut = 12 + 4 * KB;
    let mixed = [&first[0][..12], &second[0][12..cut], &first[0][cut..]].concat();
    assert_eq!(p.one(0, Ask::Answer, &mixed).err(), TAG);
    assert_eq!(p.one(1, Ask::Answer, &[&first[1][..cut], &second[1][cut..]].concat()).err(), PROOF);
}

#[test]
fn fewer_verifiers_than_signers() {
    let mut p = Play::new(3, 2, 2, 2);
    p.ready();
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    let (k, request) = p.proved(&mut block, 0);
    let each = p.weighed(&block, &request);
    let signature = block.combine(k, &sent(p.ask(Ask::Answer, &each))).expect("a signature");
    harness::stock::assert_verifies(&parts.0.public.pk, &[], b"m", &signature);
    // The proof of party 1 goes to parties 2 and 3 alone.
    let mut block = p.scored(&parts, 1);
    let mut replies = sent(p.ask(Ask::Prove, &[block.prove_request(0, 1)]));
    let at = 22 + (55 * p.layout().squares()).div_ceil(2);
    replies[1][at] ^= 1;
    let request = block.weigh_request(&p.hub, &replies).expect("a request");
    let replies = sent(p.ask(Ask::Weigh, &[request]));
    let said = p.ask(Ask::Answer, &block.answer_requests(&replies).expect("requests"));
    assert_eq!(refusals(&said), [None, None, PROOF, PROOF, None]);
}

#[test]
fn bytes_and_rounds_are_those_of_the_tables() {
    let mut p = Play::new(5, 4, 3, 2);
    let l = p.layout();
    let (plan, entry) = (l.plan(), 48 * 3 + 64);
    let upload = 128 + entry + 870 + 73 * 32 * plan.samples + 4 * (518 + 34);
    let multiply = 4 * 32 * plan.products.len() + 44 * l.sources();
    let mut due = vec![64, upload, 96 + 128, 435, 4 * 179, multiply];
    due.extend((0..=l.rounds()).map(|r| 11 * l.openings(r) + if r == 0 { 55 } else { 0 }));
    due.push(0);
    for round in 0..due.len() {
        p.upto(round);
        // The counters of Upload take 8 bytes or more toward each partner.
        let over = if round == 1 { 32..64 } else { 0..1 };
        assert!(p.messages.iter().all(|m| over.contains(&(m.len() - due[round]))), "round {round}");
    }
    p.ready();
    let (parts, db) = (p.parts(), (55 * l.squares()).div_ceil(2));
    let mut block = p.scored(&parts, 0);
    let request = block.prove_request(0, 0);
    assert_eq!(request.len(), 14 + wire::cells_bytes(&parts.0) + 128 + 160 + 28 + 2);
    let proved = sent(p.ask(Ask::Prove, &[request]));
    let request = block.weigh_request(&p.hub, &proved).expect("a request");
    assert_eq!(request.len(), 12 + 5 * 22 + db);
    let replies = sent(p.ask(Ask::Weigh, &[request]));
    assert!(replies.iter().all(|r| r.len() == 4 * KB));
    let each = block.answer_requests(&replies).expect("requests");
    let handed = |x: usize| beside::read(&proved[x][22 + db + 96 + LISTED..], 4).expect("frames");
    for x in 0..5 {
        let got: usize = (1..5).map(|i| handed((x + 5 - i) % 5)[i - 1].len() + 2).sum();
        assert_eq!(each[x].len(), 12 + 4 * (KB + 96 + LISTED) + got);
        assert!(handed(x).iter().all(|one| (400..460).contains(&one.len())));
    }
    assert!(sent(p.ask(Ask::Answer, &each)).iter().all(|r| r.len() == 640 * 7));
    // If the first block signs, a first signature takes R + 10 rounds, or R + 9 in a hashed class.
    for (class, more) in [(Class::A, 10), (Class::HashedA, 9)] {
        p.under(Levers { class, ..LEVERS });
        let (mut meter, mut counts, seeds) =
            (Meter::new(5), Counts::default(), harness::seed::Seeds::Fixed("rounds"));
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &parts.0, hosts: &mut p.hosts, seeds };
        desk.first(&p.request, b"m", 0, 0, &mut counts).expect("a signature");
        assert_eq!((counts.blocks, meter.of(Phase::Online).rounds as usize), (1, l.rounds() + more));
    }
}

#[test]
fn five_sign_in_the_true_window_in_each_class() {
    let (group, mut hosts) = crate::common::five(Kind::PLAIN, 5, 2, crate::common::SMALL, 0);
    let (classes, mut counts) =
        ([Class::A, Class::B, Class::C, Class::HashedA, Class::HashedB, Class::HashedC], Counts::default());
    for (x, class) in classes.into_iter().enumerate() {
        let (levers, loaded) = (Levers { class, tree: x % 3 != 1, ahead: x % 3 == 0 }, &hosts[0].loaded);
        let request = Request::new(&group, loaded.name(), loaded.form(), &[0, 1, 2, 3, 4], 6, 3, levers);
        let (request, mut meter) = (request.expect("a request"), Meter::new(5));
        meter.begin(Phase::Online);
        let seeds = harness::seed::Seeds::Fixed("signs");
        let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
        desk.first(&request, b"m", 100 * x as u64, 2, &mut counts).expect("a signature");
    }
    assert!(counts.blocks > 3 * counts.pools, "{counts:?}");
}

#[test]
fn five_sign_on_the_stores_of_a_set_up() {
    let (group, keys) = play::keys(5, 4, false);
    let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    let (mut disks, seeds) =
        (Vec::from_iter((0..5).map(|_| Disk::memory())), harness::seed::Seeds::Fixed("made"));
    crate::common::made::<Plain>(&mut Meter::new(5), &members, &mut disks, crate::common::SMALL, seeds);
    let (mut hosts, mut meter) = (crate::common::hosts(&group, disks, keys), Meter::new(5));
    let request = crate::common::request(&group, &hosts, 3, 2);
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
}

#[test]
fn a_block_reads_no_pool_on_blocks_of_another_size() {
    let (mut p, mut short, mut long) = (Play::new(5, 2, 1, 1), Play::new(5, 1, 1, 1), Play::new(5, 3, 1, 1));
    [&mut p, &mut short, &mut long].into_iter().for_each(Play::ready);
    let parts = p.parts();
    let block = p.scored(&parts, 0);
    assert_eq!(block.passing(&p.hub), [0, 1]);
    assert!(block.passing(&short.hub).is_empty() && block.passing(&long.hub).is_empty());
}

#[test]
fn the_coordinator_refuses_replies_of_another_count_or_length() {
    let mut p = Play::on(play::hosts(5, 2, true), 1, 1);
    assert_eq!((p.hub.close().err(), p.hub.ready(0)), (STATE, false));
    assert!(p.hub.take(0, &p.messages[0][1..]).is_err() && p.hub.take(5, &p.messages[0]).is_err());
    p.upto(1);
    let m = p.messages[0].clone();
    for (place, bytes, why) in [(5, &m[..], STATE), (0, &m[..999], FORM), (0, &m[..m.len() - 1], FORM)] {
        assert_eq!(p.hub.take(place, bytes).err(), why);
    }
    p.ready();
    assert_eq!((p.hub.close().err(), p.hub.take(0, &[]).err(), p.hub.ready(0)), (STATE, STATE, true));
    assert!(!p.hub.ready(1) && p.hub.over());
    let parts = p.parts();
    let cells = sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 0)]));
    let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
    p.approve(b"m");
    assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, &[block.reveal_request()]))));
    // The second attempt has no pick, so it is never called.
    let request = block.score_request(vec![block.steer(0), None]);
    let scores = sent(p.ask(Ask::Score, &[request]));
    assert!(!block.take_scores(&scores[1..]) && block.take_scores(&scores) && block.passing(&p.hub) == [0]);
    // A block outside the pool has no attempt that passes.
    for b in [1, 7, usize::MAX] {
        let mut outside = Block::new(&parts.0, &parts.1, b, &cells).expect("cells");
        outside.score_request(vec![block.steer(0), None]);
        assert!(outside.take_scores(&scores) && outside.passing(&p.hub).is_empty());
        assert_eq!(outside.call(&p.hub), None);
    }
    let proved = sent(p.ask(Ask::Prove, &[block.prove_request(0, 0)]));
    let bent = |all: &[Vec<u8>], at: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut out = all.to_vec();
        change(&mut out[at]);
        out
    };
    assert!(block.answer_requests(&vec![vec![0; 4 * KB]; 5]).is_none());
    assert!(block.weigh_request(&p.hub, &proved[1..]).is_none());
    for at in [1, 4] {
        let mut refused =
            |change: &dyn Fn(&mut Vec<u8>)| block.weigh_request(&p.hub, &bent(&proved, at, change)).is_none();
        assert!(refused(&|r| r.truncate(90)) && refused(&|r| r[80..90].fill(0xff)));
        assert!(refused(&|r| r[..6].fill(0xff)) && refused(&|r| r.push(0)));
    }
    let request = block.weigh_request(&p.hub, &proved).expect("a request");
    let replies = sent(p.ask(Ask::Weigh, &[request]));
    assert!(block.answer_requests(&replies[1..]).is_none());
    for at in [1, 4] {
        assert!(block.answer_requests(&bent(&replies, at, &|r| r.truncate(99))).is_none());
        assert!(block.answer_requests(&bent(&replies, at, &|r| r.push(0))).is_none());
    }
    // New picks drop the sums of the old ones.
    block.score_request(vec![block.steer(0)]);
    assert!(block.passing(&p.hub).is_empty());
}
