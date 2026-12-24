//! One block ahead: words, ready blocks and the digest of a block.
use crate::common::host::Ask;
use crate::common::play::{self, Play, refusals, why};
use crate::common::{self, LEVERS};
use glaze_joined::wire;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pairs::Pairs;
use glaze_lasting_levers::pool::Levers;
use glaze_lasting_levers::{beside, session, zq};
use moulin_mpc::wire::Vector;
use std::sync::Arc;

const STATE: Option<Abort> = Some(Abort::State);
const FORM: Option<Abort> = Some(Abort::Form);

#[test]
fn a_block_is_proved_only_after_its_own_last_openings() {
    let mut p = Play::new(5, 1, 4, 4);
    let end = 7 + p.layout().rounds();
    p.upto(end);
    assert!(p.messages.iter().all(Vec::is_empty) && p.hub.idle() && !p.hub.over());
    let parts = p.parts();
    let (mut first, mut third, fourth) = (p.scored(&parts, 0), p.scored(&parts, 2), p.scored(&parts, 3));
    // The word opens block 2, which takes R + 2 rounds. A call on block 0 runs beside them.
    let replies = p.worded(true);
    assert!(replies.iter().all(|r| *r == [1]));
    assert_eq!(p.deliver(&replies), [None; 5]);
    let (_, request) = p.proved(&mut first, 0);
    for round in 0..end - 5 {
        assert_eq!((p.one(0, Ask::Prove, &third.prove_request(0, 1)).err(), p.hub.ready(2)), (STATE, false));
        p.upto(end + 2 + round);
    }
    let each = p.weighed(&first, &request);
    assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [None; 5]);
    assert_eq!(refusals(&p.called(&mut third, 1)), [None; 5]);
    assert_eq!((p.one(0, Ask::Prove, &fourth.prove_request(0, 2)).err(), p.hub.ready(3)), (STATE, false));
    assert!(fourth.passing(&p.hub).is_empty());
    p.ready();
    assert!(p.one(0, Ask::Prove, &fourth.prove_request(0, 2)).is_ok());
    assert_eq!(p.hosts[0].round(&[1]).map_err(why).err(), STATE);
}

#[test]
fn a_word_has_its_place_and_form() {
    let mut p = Play::new(5, 1, 3, 1);
    let end = 7 + p.layout().rounds();
    // The coordinator gives no word before Multiply, none on an open round, and no empty reply.
    p.messages.iter().enumerate().for_each(|(x, m)| p.hub.take(x, m).expect("a message"));
    assert_eq!(p.hub.replies(false).err(), STATE);
    p.hub.close().expect("a closed round");
    assert_eq!((p.hub.takes_word(), p.hub.waiting(), p.hub.replies(true).err()), (false, true, STATE));
    p.again();
    p.upto(end);
    p.messages.iter().enumerate().for_each(|(x, m)| p.hub.take(x, m).expect("a message"));
    p.hub.close().expect("a closed round");
    assert_eq!(p.hub.replies(false).err(), STATE);
    let said = [&[0][..], &[2], &[], &[1, 1], &[1]].into_iter().enumerate();
    let said = Vec::from_iter(said.map(|(x, r)| p.hosts[x].round(r).map_err(why).err()));
    assert_eq!(
        (said, p.pooled()),
        (vec![FORM, FORM, FORM, FORM, None], vec![false, false, false, false, true])
    );
    // In a round with values the byte is 0 or 1, and it falls once all blocks are open.
    p.again();
    p.upto(6);
    let mut replies = p.worded(true);
    *replies[0].last_mut().expect("a word") = 2;
    replies[1][..6].fill(0xff);
    assert_eq!(p.deliver(&replies), [FORM, FORM, None, None, None]);
    p.under(Levers { ahead: false, ..LEVERS });
    p.upto(end);
    assert!(p.hub.over() && p.hub.ready(2));
    p.again();
    p.upto(6);
    let mut replies = p.worded(true);
    replies[0].push(1);
    assert_eq!(p.deliver(&replies), [FORM, None, None, None, None]);
}

#[test]
fn a_word_opens_a_block_in_each_class_and_at_each_count_of_rounds() {
    let classes = [Class::A, Class::B, Class::C, Class::HashedA, Class::HashedB, Class::HashedC];
    let mut rounds = std::collections::BTreeSet::new();
    let all = Vec::from_iter(classes.into_iter().flat_map(|class| [(class, true), (class, false)]));
    for (chain, choices) in [(None, &all[..]), (Some(13), &all[..1]), (Some(9), &all[1..2])] {
        let (mut group, keys) = play::keys(5, 1, true);
        let row = &mut Arc::get_mut(&mut group).expect("one owner").row;
        row.core.chain = chain.unwrap_or(row.core.chain);
        let (chain, comb) = (row.core.chain, row.comb);
        let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
        let hosts = common::hosts(&group, common::dealt(common::SMALL, &members, &[3; 32]), keys);
        let mut p = Play::on((group, hosts), 3, 1);
        for &(class, tree) in choices {
            p.under(Levers { class, tree, ahead: true });
            p.ready();
            let parts = p.parts();
            let mut third = p.scored(&parts, 2);
            assert_eq!(refusals(&p.called(&mut third, 0)), [None; 5], "{class:?} {tree}");
            rounds.insert(Layout::new(1, 3, 1, chain, comb, tree, class).expect("a layout").rounds());
        }
    }
    assert!(rounds.into_iter().eq([2, 3, 4]));
}

#[test]
fn a_repeated_reply_of_the_chain_ends_the_pool_or_the_call_and_marks_nobody() {
    // Blocks 2 and 3 run alone, so party 0 can be handed a reply on block 2 that has the length of one on block 3.
    let (mut p, mut ends) = (Play::new(5, 1, 5, 1), Vec::new());
    for round in 6..19 {
        p.again();
        p.upto(5);
        let mut old = Vec::new();
        while p.round < round {
            let replies = p.worded(p.messages[0].is_empty());
            old.push(replies[0].clone());
            assert_eq!(p.deliver(&replies), [None; 5]);
        }
        let mut replies = p.worded(p.messages[0].is_empty());
        let fits = old.iter().find(|x| x.len() == replies[0].len() && **x != replies[0]);
        replies[0] = fits.or(old.last()).expect("a reply").clone();
        let mut end = p.deliver(&replies)[0];
        while end.is_none() && !p.hub.ready(3) {
            let replies = p.worded(true);
            end = p.deliver(&replies)[0];
        }
        if end.is_none() {
            let parts = p.parts();
            let mut block = p.scored(&parts, 3);
            end = refusals(&p.called(&mut block, 0))[0];
        }
        ends.push(end);
        assert_eq!(p.marks(), vec![vec![]; 5]);
    }
    // A reply of another length is refused at once, and one that fits ends the pool later or the call.
    assert!(ends[..9] == [FORM; 9] && ends[9..].iter().all(|x| x.is_some() && *x != FORM));
    assert_eq!(ends[12], Some(Abort::Tag));
}

#[test]
fn a_word_for_one_party_splits_its_digest_and_marks_nobody() {
    // Party 0 alone hears the word with the last openings of block 0.
    let mut p = Play::new(5, 1, 3, 1);
    p.upto(6 + p.layout().rounds());
    let mut replies = p.close();
    *replies[0].last_mut().expect("a word") = 1;
    assert_eq!(p.deliver(&replies), [None; 5]);
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    assert_eq!(refusals(&p.called(&mut block, 0)), [Some(Abort::Tag); 5]);
    assert_eq!(p.marks(), vec![vec![]; 5]);
}

#[test]
fn a_refusal_in_the_chain_ends_an_open_call() {
    let mut p = Play::new(5, 1, 3, 1);
    p.upto(7 + p.layout().rounds());
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    let (_, request) = p.proved(&mut block, 0);
    let replies = p.worded(true);
    assert_eq!(p.deliver(&replies), [None; 5]);
    // A square of block 2 that is zero.
    let mut replies = p.close();
    replies[0][..6].fill(0);
    assert_eq!(p.deliver(&replies), [Some(Abort::Square), None, None, None, None]);
    assert_eq!((p.one(0, Ask::Weigh, &request).err(), p.one(1, Ask::Weigh, &request).err()), (STATE, None));
}

#[test]
fn a_zero_square_of_the_first_of_two_blocks_is_refused() {
    let mut p = Play::new(5, 1, 3, 1);
    p.upto(5);
    let mut replies = p.close();
    replies[0][..6].fill(0);
    assert_eq!(p.deliver(&replies), [Some(Abort::Square), None, None, None, None]);
}

#[test]
fn false_values_of_a_later_block_or_of_carries_fail_the_check() {
    let mut p = Play::new(5, 1, 3, 2);
    let (l, class) = (p.layout(), Some(Abort::LaneClass));
    let end = 7 + l.rounds();
    // The last opening of block 2, at all parties.
    p.upto(end);
    let replies = p.worded(true);
    assert_eq!(p.deliver(&replies), [None; 5]);
    p.upto(2 * end - 5);
    let mut replies = p.close();
    replies.iter_mut().for_each(|r| r[0] ^= 1);
    assert_eq!(p.deliver(&replies), [None; 5]);
    let parts = p.parts();
    let (mut first, mut third) = (p.scored(&parts, 0), p.scored(&parts, 2));
    assert_eq!(refusals(&p.called(&mut first, 0)), [None; 5]);
    assert_eq!(refusals(&p.called(&mut third, 1)), [class; 5]);
    // A carry of the first cross, in its range, and one past it.
    let (plan, values) = (l.plan(), 11 * l.sources() + 1);
    let (rank, before) = (plan.samples % 5, plan.samples / 5);
    for (to, due) in [(None, None), (Some(7), FORM)] {
        p.again();
        p.upto(5);
        let mut replies = p.close();
        let byte = &mut replies[rank][values + 96 * before];
        *byte = *byte & !7 | to.unwrap_or((*byte & 7 == 0) as u8);
        assert_eq!(p.deliver(&replies)[rank], due);
        if due.is_none() {
            p.upto(end);
            let parts = p.parts();
            let mut block = p.scored(&parts, 0);
            assert_eq!((refusals(&p.called(&mut block, 0)), p.marks()), (vec![class; 5], vec![vec![]; 5]));
        }
    }
}

#[test]
fn sums_enter_the_digest_and_the_coordinator_tests_each_part() {
    let mut p = Play::new(5, 1, 1, 1);
    p.upto(1);
    let replies = p.close();
    assert_eq!(p.hosts[0].round(&replies[0][..5 * (128 + 112 + 870) + 9]).map_err(why).err(), FORM);
    p.again();
    p.upto(1);
    let mut replies = p.close();
    replies[0][5 * (128 + 112 + 870)] ^= 1;
    assert_eq!(p.deliver(&replies), [None; 5]);
    let replies = p.close();
    assert_eq!(p.deliver(&replies), [Some(Abort::Engine(moulin_mpc::error::Abort::Echo)); 5]);
    p.again();
    for round in [1, 5, 6] {
        p.upto(round);
        let m = p.messages[0].clone();
        let mut over = m.clone();
        over[m.len() - 12..m.len() - 1].fill(0xff);
        assert_eq!(
            (p.hub.take(0, &m[1..]).err(), p.hub.take(0, &[&m[..], &[0]].concat()).err()),
            (FORM, FORM)
        );
        assert!(round == 1 || p.hub.take(0, &over).err() == FORM);
        assert_eq!(p.hub.take(0, &m[..3]).err(), FORM);
    }
    let m = p.messages[0].clone();
    assert_eq!((p.hub.take(0, &m).err(), p.hub.take(0, &m).err()), (None, STATE));
    p.messages.iter().enumerate().skip(1).for_each(|(x, m)| p.hub.take(x, m).expect("a message"));
    p.hub.close().expect("a closed round");
    let replies = p.hub.replies(false).expect("replies");
    assert_eq!(p.deliver(&replies), [None; 5]);
    p.ready();
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    assert_eq!(refusals(&p.called(&mut block, 0)), [None; 5]);
}

#[test]
fn a_hashed_matrix_reads_the_sums() {
    // Equal runs, but for one bit of the sums. The own y and phase stay, so z moves only through G.
    let z = |flip: u8| {
        let mut p = Play::new(5, 1, 1, 1);
        p.under(Levers { class: Class::HashedA, ..LEVERS });
        p.upto(1);
        let mut replies = p.close();
        let at = 5 * (128 + 112 + 1295);
        replies.iter_mut().for_each(|r| r[at] ^= flip);
        assert_eq!(p.deliver(&replies), [None; 5]);
        p.messages[0][p.messages[0].len() - 600..].to_vec()
    };
    assert!(z(0) == z(0) && z(0) != z(1));
}

#[test]
fn a_hashed_matrix_reads_the_listed_samples_of_y() {
    // Equal runs, but for one bit in the samples that party 1 lists, under a true tag.
    let (class, size) = (Class::HashedA, 1295);
    let z = |flip: u8| {
        let mut p = Play::new(5, 1, 1, 1);
        p.under(Levers { class, ..LEVERS });
        p.upto(1);
        let (row, c) = (&p.group.row, class.constants());
        let plan = Layout::new(1, 1, 1, row.core.chain, row.comb, true, class).expect("a layout").plan();
        let (before, y) = (p.hosts[0].signer.seen().1, p.hosts[0].signer.session().masks_of_z().to_vec());
        let (mut reply, at, cut) = (p.close().remove(0), 5 * (128 + 112) + size, 5 * (128 + 112 + size));
        let (end, mut tagged) = (cut + session::summed(&plan, 5), Vec::new());
        let from = end + session::quotients(&plan, 5, 0);
        let (first, last) = beside::spans(&reply[from..], 4).expect("frames")[0];
        reply[at] ^= flip;
        let member = Member::of(&p.group, p.hosts[1].signer.key()).expect("a member");
        let (context, message) =
            (session::upload_context(&before, &reply[at..at + size]), &reply[from + first..from + last - 32]);
        Pairs::new(&member, p.request.set()).hand(0, 1, &context, message, &mut tagged);
        reply[from + first..from + last].copy_from_slice(&tagged);
        let sent = p.hosts[0].round(&reply).expect("all tags hold");
        // z is y plus G times the phase, where G comes from the digest on all listed fields and then the sums.
        let listed = moulin_core::hash::hash(moulin_mpc::labels::VIEW, &[&before, &reply[..cut]]);
        let seed = wire::digest("glaze-levers/fold", &[&listed, &reply[cut..end]]);
        let moved =
            Matrix::read(class, &seed, 256 * plan.samples).times(p.hosts[0].signer.session().inner().1);
        let due = moved.iter().zip(y).map(|(g, y)| (g + y.low_i128() + (1 << (c.z_bits - 1))) as u128);
        let form = Vector::integers(c.rows, c.z_bits);
        let z = form.read_wide(&sent[sent.len() - form.len()..]);
        assert!(due.eq(z.iter().copied()));
        z
    };
    assert!(z(0).iter().zip(z(1)).all(|(a, b)| *a != b));
}

#[test]
fn the_weights_of_the_early_test_read_the_sum_z() {
    // Equal runs, but for one bit of the sum z. The three claims read chi and beta, and the column test reads the toss.
    for (class, round, at) in [(Class::A, 3, 0), (Class::HashedA, 2, 5 * 96)] {
        let sent = |flip: u8| {
            let mut p = Play::new(5, 1, 1, 1);
            p.under(Levers { class, ..LEVERS });
            p.upto(round);
            let mut replies = p.close();
            replies.iter_mut().for_each(|r| r[at] ^= flip);
            assert_eq!(p.deliver(&replies), [None; 5]);
            zq::unpack(&p.messages[0][..zq::bytes(5)], 5).expect("five values")
        };
        let same = |a: Vec<_>, b: Vec<_>| Vec::from_iter(a.iter().zip(&b).map(|(x, y)| x == y));
        assert_eq!(same(sent(0), sent(0)), [true; 5]);
        assert_eq!(same(sent(0), sent(1)), [false, false, false, true, true]);
    }
}

#[test]
fn a_call_reads_the_digest_of_its_block_and_not_the_newest() {
    // Party 0 takes the next reply of the chain before Prove, and party 1 before Answer.
    let mut p = Play::new(5, 1, 3, 1);
    p.upto(7 + p.layout().rounds());
    let parts = p.parts();
    let (mut block, replies) = (p.scored(&parts, 0), p.worded(true));
    p.hosts[0].round(&replies[0]).expect("the squares");
    let (_, request) = p.proved(&mut block, 0);
    let each = p.weighed(&block, &request);
    p.hosts[1].round(&replies[1]).expect("the squares");
    assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [None; 5]);
}
