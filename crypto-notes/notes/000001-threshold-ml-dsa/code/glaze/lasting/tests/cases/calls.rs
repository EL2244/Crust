//! From Weigh to Answer: views, Check, proofs, marks, bytes and rounds.
use crate::both;
use crate::common::host::{Ask, Disk};
use crate::common::play::{self, Play, refusals, sent, why};
use crate::common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_joined::wire;
use glaze_lasting::coordinator::{Block, commit_request};
use glaze_lasting::error::Abort;
use glaze_lasting::layout::Layout;
use glaze_lasting::member::Member;
use glaze_lasting::zq::Zq;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use moulin_mpc::engine::Plain;

const STATE: Option<Abort> = Some(Abort::State);
const FORM: Option<Abort> = Some(Abort::Form);
const CLASS: Option<Abort> = Some(Abort::LaneClass);
const TAG: Option<Abort> = Some(Abort::Tag);
const PROOF: Option<Abort> = Some(Abort::Proof);

/// Changes value x among count packed values that begin at byte at.
fn changed(bytes: &mut [u8], at: usize, count: usize, x: usize, change: impl Fn(Fp) -> Fp) {
    let end = at + (44 * count).div_ceil(8);
    let mut values = wire::get_fps(&bytes[at..end], count).expect("values");
    values[x] = change(values[x]);
    bytes[at..end].copy_from_slice(&wire::put_fps(&values));
}

fn layout(p: &Play) -> Layout {
    let (row, [blocks, groups]) = (&p.group.row, p.request.counts());
    Layout::new(row.core.per_block, blocks, groups, row.core.chain, row.comb, true).expect("a layout")
}

fn check_bytes(p: &Play) -> usize {
    if p.tossed() { 1169 } else { 1202 }
}

#[test]
fn a_failed_test_of_the_view_spends_the_block() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 1, 9, 9);
        p.ready();
        let (parts, sums) = (p.parts(), 12 + 110 + if kind.tossed() { 240 } else { 0 });
        let flip = |at: usize| move |r: &mut Vec<u8>| r[at] ^= 1;
        let fill = |at: usize| move |r: &mut Vec<u8>| r[at..at + 6].fill(0xff);
        #[allow(clippy::type_complexity)]
        let cases: [(&dyn Fn(&mut Vec<u8>), _); 5] = [
            (&flip(12 + 21), STATE),
            (&fill(12 + 44), FORM),
            (&fill(sums), FORM),
            (&|r| r.push(0), FORM),
            (&flip(122 + 47), STATE),
        ];
        for (b, (change, due)) in cases.into_iter().take(4 + kind.tossed() as usize).enumerate() {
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
        // Requests that end inside a field.
        let mut block = p.scored(&parts, 8);
        let (_, request) = p.proved(&mut block, 8);
        for (x, end) in [12, 50, 130, sums + 3].into_iter().enumerate() {
            assert_eq!(p.one(x, Ask::Weigh, &request[..end]).err(), FORM);
        }
        // A call secret, a half, and the length at Open.
        for (b, (at, due)) in [(12 + 80, Some(Abort::Opening)), (12 + 399, Some(Abort::Opening)), (412, FORM)]
            .into_iter()
            .enumerate()
        {
            if kind.tossed() {
                let mut block = p.scored(&parts, 5 + b);
                let (_, request) = p.proved(&mut block, 5 + b);
                let request = block.open_request(&sent(p.ask(Ask::Weigh, &[request]))).expect("a request");
                let mut false_one = [&request[..], &[0]].concat();
                false_one[at] ^= 1;
                false_one.truncate(412.max(at + 1));
                assert_eq!(
                    (p.one(0, Ask::Open, &false_one).err(), p.one(0, Ask::Open, &request).err()),
                    (due, STATE)
                );
                assert!(p.one(1, Ask::Open, &request).is_ok());
            }
        }
        assert_eq!(p.pooled(), [true; 5]);
    });
}

#[test]
fn the_own_pair_is_tested_at_open() {
    let mut p = Play::new(Kind::TOSSED, 5, 1, 2, 2);
    p.ready();
    let parts = p.parts();
    for (b, at) in [12, 12 + 40].into_iter().enumerate() {
        let mut block = p.scored(&parts, b);
        let (_, request) = p.proved(&mut block, b);
        let request = block.open_request(&sent(p.ask(Ask::Weigh, &[request]))).expect("a request");
        let mut false_one = request.clone();
        false_one[at] ^= 1;
        assert_eq!(p.one(0, Ask::Open, &false_one).err(), Some(Abort::Opening));
        assert!(p.one(1, Ask::Open, &request).is_ok());
    }
}

#[test]
fn false_sums_end_the_pool_and_mark_nobody() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 1, 1, 1);
        let (count, sums) = (5 * layout(&p).squares(), 12 + 110 + if kind.tossed() { 240 } else { 0 });
        // A difference at all parties or at one, a share of the link or a string at one, and shares off their leaf.
        for case in 0..6 {
            p.again();
            p.ready();
            let parts = p.parts();
            match case {
                4 => p.hosts[2].signer.bend_share(Some(0), 0),
                5 => p.hosts[2].signer.bend_share(None, 0),
                _ => {}
            }
            let mut block = p.scored(&parts, 0);
            let mut each = vec![p.proved(&mut block, 0).1; 5];
            match case {
                0 => each.iter_mut().for_each(|r| changed(r, sums, count, count - 1, |x| x + Fp::ONE)),
                1 => changed(&mut each[0], sums, count, 0, |x| x + Fp::ONE),
                2 => changed(&mut each[0], 12 + 44, 4, 1, |x| x + Fp::ONE),
                3 => each[0][sums - 1 - 22 * !kind.tossed() as usize] ^= 1,
                _ => {}
            }
            let mut replies = sent(p.ask(Ask::Weigh, &each));
            if kind.tossed() {
                replies = sent(p.ask(Ask::Open, &[block.open_request(&replies).expect("a request")]));
            }
            let said = p.ask(Ask::Answer, &block.answer_requests(&p.hub, &replies).expect("requests"));
            assert_eq!(refusals(&said), [if (1..4).contains(&case) { TAG } else { CLASS }; 5], "case {case}");
            assert_eq!((p.pooled(), p.marks()), (vec![false; 5], vec![vec![]; 5]));
        }
    });
}

#[test]
fn a_false_coin_is_refused_at_its_call_alone() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 1, 2, 2);
        let (l, last) = (layout(&p), p.request.rounds() - 1);
        let opened = 2 * l.sources();
        // An opened square, one hidden slot at its party, a first opening, a spare sum, a last opening.
        for case in 0..5 {
            p.again();
            let round = [6, 6, 7, 7, last][case];
            p.upto(round);
            let mut replies = p.close();
            let count = if round == 6 { opened } else { l.openings(round - 7) };
            for (place, r) in replies.iter_mut().enumerate() {
                let (private, mask) = ((44 * opened).div_ceil(8), l.mask(1, 3));
                let hidden = 8 * (r.len() - private.min(r.len())) / 44;
                let before = (0..mask).filter(|&s| !l.plan(5).opened[s] && s % 5 == place).count();
                match case {
                    0 => changed(r, 0, count, opened - 1, |x| x * Fp::new(4)),
                    1 if mask % 5 == place => changed(r, private, hidden, before, |x| x + Fp::ONE),
                    1 => {}
                    2 => changed(r, 0, count, count - 11, |x| x + Fp::ONE),
                    3 => changed(r, 0, count, count - 1, |x| x + Fp::ONE),
                    _ => changed(r, 0, count, 1, |x| x + Fp::ONE),
                }
            }
            assert_eq!(p.deliver(&replies), [None; 5]);
            p.ready();
            let parts = p.parts();
            let (mut first, mut second) = (p.scored(&parts, 0), p.scored(&parts, 1));
            assert_eq!(refusals(&p.called(&mut first, 0)), [None; 5], "case {case}");
            assert_eq!(refusals(&p.called(&mut second, 1)), [CLASS; 5], "case {case}");
        }
    });
}

#[test]
fn a_false_proof_gets_no_response() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 2, 7, 7);
        p.ready();
        let (parts, from) = (p.parts(), 12 + 4 * check_bytes(&p));
        let length = |r: &[u8], at: usize| u16::from_le_bytes([r[at], r[at + 1]]) as usize;
        for b in 0..5 {
            let mut block = p.scored(&parts, b);
            let (_, request) = p.proved(&mut block, b);
            let mut each = p.weighed(&block, &request);
            let (r, mut due) = (&mut each[0], PROOF);
            let second = from + 2 + length(r, from);
            match b {
                0 => r[from + 2] ^= 1,
                1 => *r.last_mut().expect("a byte") ^= 1,
                2 => r[from..].rotate_left(second - from),
                3 => drop(r.splice(from..second, [1, 0, 0])),
                _ => (r.push(0), due = FORM).0,
            }
            assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [due, None, None, None, None], "case {b}");
        }
        // Requests that end before a length, inside one, and inside a proof.
        let mut block = p.scored(&parts, 6);
        let (_, request) = p.proved(&mut block, 6);
        let mut each = p.weighed(&block, &request);
        let second = from + 2 + length(&each[2], from);
        for (r, end) in each.iter_mut().zip([from, from + 1, second + 1, from + 99]) {
            r.truncate(end);
        }
        assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [FORM, FORM, FORM, FORM, None]);
        assert_eq!(p.pooled(), [true; 5]);
        // Party 2 adds 0.014 nat to its scores, and proves from its true witness.
        let (mut block, request) = p.revealed(&parts, 5);
        let mut scores = sent(p.ask(Ask::Score, &[request]));
        (0..2).for_each(|k| changed(&mut scores[2], 0, 2, k, |x| x + Fp::new(1 << 33)));
        assert!(block.take_scores(&scores));
        let request = block.prove_request(0, 5);
        let cheat = |x, h: &mut crate::common::host::Host| match x {
            2 => Ok(h.signer.prove_listed(&request, &[7; 32])?),
            _ => h.block(Ask::Prove, &request, &[7; 32]),
        };
        let replies = sent(p.each(cheat));
        let request = block.weigh_request(&p.hub, &replies).expect("a request");
        let each = p.weighed(&block, &request);
        assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [PROOF, PROOF, None, PROOF, PROOF]);
    });
}

#[test]
fn a_first_part_must_fit_the_string_in_the_view() {
    let mut p = Play::new(glaze_joined::form::Form::TOSSED, 5, 1, 1, 1);
    p.ready();
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    let mut request = p.proved(&mut block, 0).1;
    request[12 + 110 + 96] ^= 1;
    p.hosts[2].signer.bend_string(0);
    let each = p.weighed(&block, &request);
    assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [PROOF, PROOF, None, PROOF, PROOF]);
}

#[test]
fn a_short_or_false_message_of_check_ends_the_pool() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 1, 1, 1);
        p.ready();
        let (parts, size) = (p.parts(), check_bytes(&p));
        let mut block = p.scored(&parts, 0);
        let (_, request) = p.proved(&mut block, 0);
        // After the early test, parties 1 and 3 hold a false tag toward party 2.
        for x in [1, 3] {
            p.hosts[x].loaded.store().parts(2).0.tags.data[0] += Zq::ONE;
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
    });
}

#[test]
fn calls_run_side_by_side_and_keep_their_messages_apart() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 2, 2, 2);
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
        assert_eq!(p.one(0, Ask::Answer, &[&first[0][..12], &second[0][12..]].concat()).err(), TAG);
    });
}

#[test]
fn fewer_verifiers_than_signers() {
    both(|kind| {
        let mut p = Play::new(kind, 3, 2, 2, 2);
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
        let flip = |r: &mut Vec<u8>| *r.last_mut().expect("a byte") ^= 1;
        if !kind.tossed() {
            flip(&mut replies[1]);
        }
        let request = block.weigh_request(&p.hub, &replies).expect("a request");
        let mut replies = sent(p.ask(Ask::Weigh, &[request]));
        if kind.tossed() {
            replies = sent(p.ask(Ask::Open, &[block.open_request(&replies).expect("a request")]));
            flip(&mut replies[1]);
        }
        let said = p.ask(Ask::Answer, &block.answer_requests(&p.hub, &replies).expect("requests"));
        assert_eq!(refusals(&said), [None, None, PROOF, PROOF, None]);
    });
}

#[test]
fn bytes_and_rounds_are_those_of_the_tables() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 4, 3, 2);
        let (l, tossed, kb) = (layout(&p), kind.tossed() as usize, check_bytes(&p));
        let (n, rows, entry) =
            (l.plan(5).opened.len(), (48 + 4 * (5 - 2 * tossed)).div_ceil(12), 48 * 3 + 64);
        let upload = 256 + entry + 75 * n / 8 + 4 * ((33 * (31 * rows + 9)).div_ceil(2) + 32);
        let mut due =
            vec![64, upload, 96 + 128, 438 + tossed * entry, 64 + 32 * tossed + 128, 4 * 476, 47 * n / 8];
        due.extend((0..=l.rounds()).map(|r| (11 * l.openings(r)).div_ceil(2)));
        for round in 0..due.len() {
            p.upto(round);
            assert_eq!(Vec::from_iter(p.messages.iter().map(Vec::len)), [due[round]; 5], "round {round}");
        }
        assert_eq!(due.len(), p.request.rounds());
        p.ready();
        let (parts, db) = (p.parts(), (55 * l.squares()).div_ceil(2));
        let mut block = p.scored(&parts, 0);
        let request = block.prove_request(0, 0);
        assert_eq!(request.len(), 14 + wire::cells_bytes(&parts.0) + 128 + 160 + 28 + 2);
        let proved = sent(p.ask(Ask::Prove, &[request]));
        let request = block.weigh_request(&p.hub, &proved).expect("a request");
        assert_eq!(request.len(), 12 + 5 * (22 + 48 * tossed) + db);
        let (mut replies, mut proofs) = (sent(p.ask(Ask::Weigh, &[request])), Vec::new());
        if kind.tossed() {
            assert!(proved.iter().all(|r| r.len() == 70 + db) && replies.iter().all(|r| r.len() == 80));
            let request = block.open_request(&replies).expect("a request");
            assert_eq!(request.len(), 412);
            replies = sent(p.ask(Ask::Open, &[request]));
            proofs.extend(replies.iter().map(|r| r.len() - 4 * kb));
        } else {
            assert!(replies.iter().all(|r| r.len() == 4 * kb));
            proofs.extend(proved.iter().map(|r| r.len() - 22 - db));
        }
        let each = block.answer_requests(&p.hub, &replies).expect("requests");
        for x in 0..5 {
            assert_eq!(each[x].len(), 12 + 4 * kb + 8 + proofs.iter().sum::<usize>() - proofs[x]);
            assert!(proofs[x].abs_diff(96 + [32_375, 21_115][tossed]) < 1_500, "{proofs:?}");
        }
        assert!(sent(p.ask(Ask::Answer, &each)).iter().all(|r| r.len() == 640 * 7));
        // If the first block signs, a first signature takes R + 11 rounds, and one more under tosses.
        let (mut meter, mut counts, seeds) =
            (Meter::new(5), Counts::default(), harness::seed::Seeds::Fixed("rounds"));
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &parts.0, hosts: &mut p.hosts, seeds };
        desk.first(&p.request, b"m", 0, 0, &mut counts).expect("a signature");
        assert_eq!((counts.blocks, meter.of(Phase::Online).rounds as usize), (1, l.rounds() + 11 + tossed));
    });
}

#[test]
fn five_sign_in_the_true_window() {
    both(|kind| {
        let (group, mut hosts) = crate::common::five(kind, 5, 4, crate::common::SMALL, 0);
        let (request, mut meter) = (crate::common::request(&group, &hosts, 3, 2), Meter::new(5));
        meter.begin(Phase::Online);
        let seeds = harness::seed::Seeds::Fixed("signs");
        let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
        desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
    });
}

#[test]
fn five_sign_on_the_stores_of_a_set_up() {
    let (group, keys) = play::keys(glaze_joined::form::Form::TOSSED, 5, 4, false);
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
fn the_coordinator_refuses_replies_of_another_count_or_length() {
    both(|kind| {
        let mut p = Play::on(play::hosts(kind, 5, 2, true), 1, 1);
        assert_eq!((p.hub.close().err(), p.hub.ready()), (STATE, false));
        assert!(p.hub.take(0, &p.messages[0][1..]).is_err() && p.hub.take(5, &p.messages[0]).is_err());
        p.ready();
        assert_eq!((p.hub.close().err(), p.hub.take(0, &[]).err(), p.hub.ready()), (STATE, STATE, true));
        let parts = p.parts();
        let cells = sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 0)]));
        let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
        p.approve(b"m");
        assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, &[block.reveal_request()]))));
        // The second attempt has no pick, so it is never called.
        let request = block.score_request(vec![block.steer(0), None]);
        let scores = sent(p.ask(Ask::Score, &[request]));
        assert!(
            !block.take_scores(&scores[1..]) && block.take_scores(&scores) && block.passing(&p.hub) == [0]
        );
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
        assert!(block.answer_requests(&p.hub, &vec![vec![0; 4 * check_bytes(&p)]; 5]).is_none());
        assert!(block.weigh_request(&p.hub, &proved[1..]).is_none());
        for at in [1, 4] {
            let mut refused = |change: &dyn Fn(&mut Vec<u8>)| {
                block.weigh_request(&p.hub, &bent(&proved, at, change)).is_none()
            };
            assert!(refused(&|r| r.truncate(90)) && refused(&|r| r[80..90].fill(0xff)));
            assert!(refused(&|r| r[..6].fill(0xff)) && refused(&|r| r.push(0)) == kind.tossed());
        }
        let request = block.weigh_request(&p.hub, &proved).expect("a request");
        let mut replies = sent(p.ask(Ask::Weigh, &[request]));
        if kind.tossed() {
            assert!(block.open_request(&replies[1..]).is_none());
            for at in [1, 4] {
                assert!(block.open_request(&bent(&replies, at, &|r| r.truncate(79))).is_none());
                assert!(block.open_request(&bent(&replies, at, &|r| r.push(0))).is_none());
            }
            replies = sent(p.ask(Ask::Open, &[block.open_request(&replies).expect("a request")]));
        }
        assert!(block.answer_requests(&p.hub, &replies[1..]).is_none());
        for at in [1, 4] {
            let refused = |change: &dyn Fn(&mut Vec<u8>)| {
                block.answer_requests(&p.hub, &bent(&replies, at, change)).is_none()
            };
            assert!(refused(&|r| r.truncate(99)) && refused(&|r| r.resize(80_000, 0)));
            assert_eq!(refused(&|r| r.push(0)), !kind.tossed());
        }
        // New picks drop the sums of the old ones.
        block.score_request(vec![block.steer(0)]);
        assert!(block.passing(&p.hub).is_empty());
    });
}
