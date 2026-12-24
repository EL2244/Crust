//! Tests on receipt, one reply at a time: each false form is dropped and changes nothing, beside the true form.
use super::*;
use crate::keygen::Party;
#[cfg(feature = "cheat")]
use crate::keygen::{Lie, Step};
use crate::oracle::RULES;

/// The library as it ships has no lie.
#[cfg(not(feature = "cheat"))]
#[derive(Clone, Copy)]
enum Lie {}

#[cfg(feature = "cheat")]
fn tell(party: &mut Party, lie: Lie) {
    party.cheat(lie);
}

#[cfg(not(feature = "cheat"))]
fn tell(_: &mut Party, lie: Lie) {
    match lie {}
}

/// The identity key pair of a party (0 to 3), of the named coordinators (4 and 5) or of a stranger.
fn secret(i: usize) -> (Vec<u8>, zeroize::Zeroizing<Vec<u8>>) {
    ext::identity(&[i as u8 + 1; 32])
}

/// The purpose of these tests.
fn purpose() -> Purpose {
    let identities = [0, 1, 2, 3].map(|i| secret(i).0);
    Purpose { task: b"tests on receipt".to_vec(), identities, rules: RULES }
}

/// A coordinator and four parties.
fn world(lies: &[(usize, Lie)]) -> (Coordinator, Vec<Party>) {
    let purpose = purpose();
    let mut parties = Vec::new();
    for i in 0..4 {
        parties.push(Party::new(i, &purpose, &secret(i).1, &[7; 32]).unwrap());
        parties[i].name_coordinator(&secret(4).0).unwrap();
    }
    for &(i, l) in lies {
        tell(&mut parties[i], l);
    }
    let mut c = Coordinator::new(&purpose, &secret(4).0, &secret(4).1, &[8; 32]).unwrap();
    c.coordinators.push(ext::identity_hash(&secret(5).0));
    (c, parties)
}

/// Makes the deliveries, and hands in this outcome of party p under the name of its delivery, if it has one.
fn deliver(c: &mut Coordinator, p: usize, outcome: Result<(), Abort>) {
    let sent = c.deliveries().into_iter().find(|x| x.0 == p);
    let names = sent.map_or([0; 64], |x| wire::answers(&c.pi, p, &x.1));
    c.delivered(p, &names, outcome);
}

/// The list of two dealers.
fn list_of(c: &Coordinator, a: usize, b: usize) -> Listed {
    vec![c.dealt.headers[a].clone().unwrap(), c.dealt.headers[b].clone().unwrap()]
}

/// Signatures of parties 1, 2 and 3 on a list.
fn signed_by_three(c: &Coordinator, list: &Listed, kind: &[u8]) -> Signatures {
    let lambda = seeds::list_digest(&c.pi, list);
    [1, 2, 3].map(|i| (i, seeds::sign(&secret(i).1, &c.ids, &c.pi, i, kind, &lambda).unwrap())).to_vec()
}

/// A mark on the list of two dealers, under the signature of this key.
fn mark_on(c: &Coordinator, a: usize, b: usize, signer: usize) -> Option<(Listed, Box<Certificate>)> {
    let (list, (key, sk)) = (list_of(c, a, b), secret(signer));
    let accepts = signed_by_three(c, &list, b"accept");
    let made = Certificate::make(&c.pi, &seeds::list_digest(&c.pi, &list), accepts, &key, &sk);
    Some((list, Box::new(made.unwrap())))
}

/// Runs until a party is asked for a step, and gives its reply, with that round not yet weighed.
fn until(c: &mut Coordinator, parties: &mut [Party], party: usize, ask: Ask) -> Reply {
    for _ in 0..30 {
        for (p, m) in c.requests() {
            let reply = parties[p].answer(&m);
            c.take(p, reply);
        }
        if c.asked[party] == Some(ask) {
            return c.replies[party].clone().expect("a reply");
        }
    }
    panic!("never asked");
}

#[test]
fn a_prover_gives_one_proof_on_a_view() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Ends);
    let (proof, tags) = c.circuit.check.proofs[0].clone().unwrap();
    let mut other = proof.clone();
    other.rounds[1] = other.rounds[1].add(&Fq16::ONE);
    assert!(!c.take_proof(0, other, tags));
    assert_eq!(c.circuit.check.proofs[0].as_ref().unwrap().0, proof);
    assert!(c.take_proof(0, proof, tags));
}

#[cfg(feature = "cheat")]
#[test]
fn a_complaint_of_macs_names_other_provers_whose_signatures_were_not_shown() {
    let (mut c, mut parties) = world(&[(3, Lie::Late(Step::Accept))]);
    until(&mut c, &mut parties, 0, Ask::Ends);
    c.circuit.check.sigs[2] = Some(Vec::new());
    for bad in [vec![], vec![0], vec![3], vec![2], vec![1, 2]] {
        assert!(!c.take_complain(0, &bad), "{bad:?}");
    }
    assert!(!c.waits(0) && c.named == [false; 4]);
    assert!(c.take_complain(0, &[1]) && c.waits(0) && c.signature_due(1));
}

#[cfg(feature = "cheat")]
#[test]
fn a_signature_on_a_proof_must_verify() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseProofTags)]);
    let Reply::ProofSig(sig) = until(&mut c, &mut parties, 1, Ask::Sign) else { panic!("a signature") };
    let mut bad = sig.clone();
    bad[9] ^= 1;
    assert!(!c.take_signature(1, bad) && c.circuit.check.sigs[1].is_none() && !c.named[1]);
    assert!(c.take_signature(1, sig));
}

#[cfg(feature = "cheat")]
#[test]
fn a_forward_names_the_list_the_receiver_and_its_key() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    let Reply::Forward(f) = until(&mut c, &mut parties, 0, Ask::Forward(2)) else { panic!("a forward") };
    let changes: [fn(&mut Forward); 4] =
        [|f| f.list[0] ^= 1, |f| f.item.to = 3, |f| f.item.key_hash[0] ^= 1, |f| f.item.masked.push(0)];
    for (k, change) in changes.iter().enumerate() {
        let mut bad = f.clone();
        change(&mut bad);
        bad.resign(&secret(0).1, &c.ids, &c.pi).unwrap();
        assert!(!c.take_forward(0, 2, bad), "change {k}");
    }
    let mut unsigned = f.clone();
    unsigned.sig[9] ^= 1;
    assert!(!c.take_forward(0, 2, unsigned));
    let mut to_other = f.clone();
    to_other.item.to = 3;
    to_other.item.key_hash = seeds::key_hash(&c.dealt.hellos[3].as_ref().unwrap().keys[0]);
    to_other.resign(&secret(0).1, &c.ids, &c.pi).unwrap();
    assert!(!c.take_forward(0, 2, to_other));
    let mut from_other = f.clone();
    from_other.from = 3;
    from_other.resign(&secret(3).1, &c.ids, &c.pi).unwrap();
    assert!(!c.take_forward(0, 2, from_other));
    assert!(c.chosen.forwards[2].is_empty() && c.owes_forward(0, 2));
    assert!(c.take_forward(0, 2, f) && !c.owes_forward(0, 2));
    assert!(c.chosen.missing[2] && c.owes_forward(3, 2), "one forward holds half of the bytes");
    c.dealt.items[3][2] = Vec::new();
    assert!(!c.owes_forward(3, 2), "a holder that dealt nothing to the hello does not serve it");
}

#[test]
fn a_hello_or_dealing_of_another_party_is_not_taken() {
    let (mut c, mut parties) = world(&[]);
    let Reply::Deal(d) = until(&mut c, &mut parties, 1, Ask::Deal) else { panic!("a dealing") };
    let h = c.dealt.hellos[1].clone().unwrap();
    let mut unsigned = h.clone();
    unsigned.draw += 1;
    assert!(!c.take_hello(0, h.clone()) && !c.take_hello(1, unsigned) && c.take_hello(1, h));
    assert!(!c.take_deal(0, d.clone()) && c.take_deal(1, d));
    let (mut fresh, _) = world(&[]);
    let h = c.dealt.hellos[1].clone().unwrap();
    assert!(!fresh.take_hello(0, h.clone()) && fresh.dealt.hellos[0].is_none() && fresh.take_hello(1, h));
}

#[test]
fn the_first_item_of_a_table_and_the_highest_draw_stand() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    for (dealer, listed) in [(0, 1), (3, 0)] {
        let (header, item) = c.dealt.items[dealer][2][0].clone();
        let mut again = item.clone();
        again.masked[0] ^= 1;
        c.keep_item(&header, &again);
        assert_eq!(c.dealt.items[dealer][2], vec![(header.clone(), item.clone())]);
        for (draw, kept) in [(3, 3), (2, 3), (4, 4)] {
            let mut newer = header.clone();
            (newer.draw, newer.table[2][0]) = (draw, header.table[2][0] ^ draw);
            c.keep_item(&newer, &again);
            let held = &c.dealt.items[dealer][2];
            assert_eq!((held.len(), held[listed].0.draw), (listed + 1, kept), "dealer {dealer}");
        }
    }
}

#[test]
fn items_of_a_named_dealer_go_under_its_listed_table_alone() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    assert_eq!(c.deals_for(2).len(), 3);
    assert!(c.pair_list(0, 1).is_some());
    c.named = [true, false, false, false];
    assert!(c.pair_list(0, 1).is_none() && c.pair_list(1, 2).is_some(), "a named dealer is not listed");
    c.named = [true, false, false, true];
    let from: Vec<usize> = c.deals_for(2).iter().map(|d| d.0.from).collect();
    assert_eq!(from, vec![0, 1]);
}

#[test]
fn windows_hold_paired_parties_that_missed_least() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    assert_eq!(c.choose(false), Some([true; 4]));
    c.misses = [0, 2, 1, 0];
    assert_eq!(c.choose(false), Some([true, false, true, true]));
    c.misses = [0; 4];
    c.dealt.unseen[0][3] = true;
    assert_eq!((c.choose(false), c.choose(true)), (Some([true; 4]), Some([true, true, true, false])));
    c.dealt.items[1][2] = Vec::new();
    assert_eq!(c.choose(false), Some([true, true, false, true]));
    c.open[0][slot(Ask::Ends)] = true;
    assert_eq!(c.choose(false), Some([true, true, false, true]));
    c.open[0][slot(Ask::Prove)] = true;
    assert_eq!(c.choose(false), None);
}

#[cfg(feature = "cheat")]
#[test]
fn only_open_requests_of_the_products_and_the_check_keep_a_party_out() {
    let (mut c, mut parties) = world(&[(0, Lie::Silent(Step::Cubes)), (1, Lie::Late(Step::Ends))]);
    until(&mut c, &mut parties, 2, Ask::Cubes);
    assert!(c.late(1) && !c.late(0));
    until(&mut c, &mut parties, 2, Ask::Key);
    assert!(!c.late(1) && !c.late(0) && c.fails[0][slot(Ask::Cubes)] > 0);
    c.open[2][slot(Ask::Sign)] = true;
    assert!(!c.late(2));
    c.circuit.check.waits[3][2] = true;
    assert!(c.late(2));
}

#[cfg(feature = "cheat")]
#[test]
fn other_replies_close_the_open_requests() {
    for lie in [Lie::FalsePoint(1), Lie::FalseProof] {
        let (mut c, mut parties) = world(&[(0, lie)]);
        until(&mut c, &mut parties, 1, Ask::Prove);
        until(&mut c, &mut parties, 1, Ask::List(true));
        c.open[0][slot(Ask::Ends)] = true;
        c.requests();
        assert_eq!(c.open[0][slot(Ask::Ends)], lie == Lie::FalseProof);
    }
}

#[test]
fn marks_move_a_coordinator_that_took_over_by_their_count() {
    // Party 3 shows a mark, then another; parties 2 and 1 then show one on that other list.
    let shown = [(3, 2), (3, 1), (2, 1), (1, 1)];
    let cases = [
        (false, Ask::List(true), [0, 0, 0, 0]),
        (true, Ask::List(true), [2, 2, 2, 1]),
        (true, Ask::Commit(true), [0, 0, 0, 1]),
    ];
    for (took_over, step, lower) in cases {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, step);
        c.took_over = took_over;
        for (k, (party, a)) in shown.into_iter().enumerate() {
            c.take_marks(party, mark_on(&c, a, 3, 5), None);
            assert_eq!(c.chosen.list[0].from, lower[k], "{took_over}, {step:?}, mark {k}");
        }
    }
}

#[test]
fn given_tags_name_three_parties_and_have_the_length_of_their_kind() {
    let good = Given { from: 0, to: 1, about: 2, full: false, body: vec![0; 64 + TAG] };
    let (mut c, _) = world(&[]);
    let changes: [fn(&mut Given); 6] = [
        |g| g.from = 3,
        |g| g.to = 0,
        |g| g.about = 0,
        |g| g.about = 1,
        |g| g.full = true,
        |g| g.body.push(0),
    ];
    for change in changes {
        let mut bad = good.clone();
        change(&mut bad);
        c.keep_all_given(0, &[bad]);
    }
    assert!(c.ending.given.is_empty());
    c.keep_all_given(0, &[good.clone(), good]);
    assert_eq!(c.ending.given.len(), 1);
}

#[test]
fn a_set_in_full_answers_its_own_request() {
    let set = |to, about| Given { from: 0, to, about, full: true, body: vec![0; key::given_len(true) + TAG] };
    let hash = Given { from: 0, to: 1, about: 2, full: false, body: vec![0; 64 + TAG] };
    let short = Given { body: vec![0; 9], ..set(1, 2) };
    for (reply, kept) in [(set(1, 3), 0), (set(3, 2), 0), (hash, 0), (short, 0), (set(1, 2), 1)] {
        let (mut c, _) = world(&[]);
        c.ending.wanted = vec![(0, 1, 2)];
        c.asked[0] = Some(Ask::Tags(1, 2));
        c.replies[0] = Some(Reply::Given(reply));
        c.after_tags();
        assert_eq!((c.ending.given.len(), c.ending.wanted.len()), (kept, 0));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_failure_of_a_request_that_rests_on_memory_makes_all_later_ones_whole() {
    for (step, whole) in [(Step::Accept, false), (Step::Commit, true), (Step::Ends, true)] {
        let (mut c, mut parties) = world(&[(0, Lie::Late(step)), (1, Lie::Silent(Step::Cubes))]);
        until(&mut c, &mut parties, 0, Ask::Key);
        assert_eq!(c.whole, [whole, true, false, false], "{step:?}");
        for ask in [Ask::Commit(false), Ask::Prove, Ask::Ends, Ask::Sign, Ask::Cubes, Ask::Key] {
            let steps = match c.request(0, ask) {
                Some(Request::Whole(steps)) => steps.len(),
                _ => 0,
            };
            assert_eq!(steps, if whole { rests_on(ask) + 1 } else { 0 }, "{step:?}, {ask:?}");
        }
        assert!(matches!(c.request(0, Ask::List(false)), Some(Request::List { .. })));
    }
}

#[test]
fn a_mark_needs_a_valid_list_three_accepts_and_a_named_coordinator() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    (c.took_over, c.marks_due) = (true, [true; 4]);
    let before = c.lambda;
    let (list, good) = mark_on(&c, 2, 3, 5).unwrap();
    let (mut two, mut unsigned, mut bad_list) = (good.clone(), good.clone(), list.clone());
    two.accepts.pop();
    unsigned.sig[9] ^= 1;
    bad_list[0].sig[9] ^= 1;
    let other = mark_on(&c, 1, 3, 5).unwrap().1;
    let stranger = mark_on(&c, 2, 3, 6).unwrap().1;
    let member = mark_on(&c, 2, 3, 3).unwrap().1;
    for bad in [two, unsigned, other, stranger, member] {
        c.marks_due[1] = true;
        assert!(c.take_marks(1, Some((list.clone(), bad)), None) && !c.marks_due[1]);
        assert!(c.lambda == before && c.marks[1].is_none());
    }
    assert!(!c.take_marks(1, Some((bad_list, good.clone())), None) && c.marks[1].is_none());
    assert!(c.take_marks(1, Some((list, good.clone())), None) && c.lambda != before);
    assert_eq!(c.chosen.certificate, Some(good));
}

#[test]
fn no_set_is_wanted_of_a_named_giver() {
    for named in [false, true] {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::Final);
        c.requests();
        (c.named[2], c.ending.given) = (named, Vec::new());
        c.want_sets(0);
        assert_eq!(c.ending.wanted.iter().any(|x| x.0 == 2), !named);
        assert!(c.ending.wanted.iter().any(|x| x.0 == 1));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_forward_of_a_party_that_is_not_listed_leaves_the_list() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2))), (3, Lie::FalseForward)]);
    until(&mut c, &mut parties, 3, Ask::Forward(2));
    assert!(c.chosen.refuted && c.named == [false, true, false, false]);
    c.chosen.refuted = false;
    for (p, m) in c.requests() {
        let reply = parties[p].answer(&m);
        c.take(p, reply);
    }
    c.advance();
    assert!(c.named[3] && !c.chosen.refuted);
}

#[test]
fn final_states_count_in_answer_to_any_request() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Final);
    let mut marks = |p: usize| {
        let reply = parties[p].answer(&Request::Marks.encode()).unwrap();
        Some(Reply::decode_named(&reply).unwrap().1)
    };
    assert!(!c.weigh(0, Ask::Prove, marks(0)) && signers(&c.circuit.finals) == 0);
    assert!(c.weigh(1, Ask::Prove, marks(1)) && signers(&c.circuit.finals) == 2);
    assert!(!c.weigh(1, Ask::Prove, marks(1)));
}

#[test]
fn a_move_keeps_two_items_of_a_dealer_for_a_party() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    let (first, hellos) = (c.dealt.items[0][3][0].clone(), c.shown.clone());
    let again = |draw: u8| {
        let made = Dealing::make(0, draw, &[draw; 64], &secret(0).1, &c.ids, &c.pi, &hellos).unwrap();
        (made.header.clone(), made.items[2].clone())
    };
    let (second, third) = (again(2), again(1));
    c.keep_item(&second.0, &second.1);
    assert_eq!(c.dealt.items[0][3], [first, second.clone()]);
    c.set_list(vec![third.0.clone(), c.dealt.headers[1].clone().unwrap()]);
    c.keep_item(&third.0, &third.1);
    assert_eq!(c.dealt.items[0][3], [second.clone(), third.clone()]);
    c.set_list(vec![third.0.clone(), c.dealt.headers[2].clone().unwrap()]);
    assert_eq!(c.dealt.items[0][3], [second.clone(), third.clone()]);
    c.set_list(vec![second.0.clone(), c.dealt.headers[2].clone().unwrap()]);
    assert_eq!(c.dealt.items[0][3], [second, third], "the listed item has the highest draw");
}

#[test]
fn a_certificate_keeps_its_list_and_goes_out_until_the_commits_are_in() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Commit(true));
    let (lambda, own) = (c.lambda, c.chosen.certificate.clone());
    assert!(own.is_some() && c.certificate_sent() == own);
    until(&mut c, &mut parties, 0, Ask::Prove);
    assert!(c.certificate_sent().is_none() && c.chosen.certificate == own);
    (c.chosen.refuted, c.chosen.accepts, c.named[0]) = (true, [None, None, None, None], true);
    c.list_if_due();
    assert_eq!(c.lambda, lambda);
    c.chosen.certificate = None;
    c.list_if_due();
    assert_ne!(c.lambda, lambda);
}

#[test]
fn a_coordinator_that_holds_commits_signs_no_certificate() {
    for bound in [true, false] {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::List(true));
        c.chosen.bound = bound;
        c.requests();
        assert_eq!(c.chosen.certificate.is_none(), bound);
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_complaint_counts_only_on_a_deal_under_the_listed_table() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    let Reply::Complaint(x) = until(&mut c, &mut parties, 2, Ask::List(true)) else { panic!("a complaint") };
    let listed = c.chosen.list.clone();
    c.chosen.list = list_of(&c, 0, 3);
    assert!(!c.take_complaint(2, &x) && c.named == [false; 4]);
    c.chosen.list = listed;
    assert!(!c.take_complaint(3, &x) && c.take_complaint(2, &x) && c.named[1]);
}

#[test]
fn a_holder_for_which_items_are_lacking_is_asked_to_forward_alone() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    c.whole[1] = true;
    assert!(c.goes_whole(1, Ask::Forward(2)) && c.take_missing(1) && c.owes_forward(1, 2));
    assert!(!c.goes_whole(1, Ask::Forward(2)) && c.goes_whole(1, Ask::Prove));
    c.handed(1);
    assert!(c.goes_whole(1, Ask::Forward(2)));
}

#[test]
fn a_whole_request_hands_items_on_only_if_its_list_passed_in_the_first_pass() {
    let (mut c, mut parties) = world(&[]);
    let reply = until(&mut c, &mut parties, 0, Ask::Prove);
    let cases = [(None, false, true), (Some(reply.clone()), true, true), (Some(reply), false, false)];
    for (r, second, due) in cases {
        c.dealt.unseen[0][3] = true;
        c.weigh_whole(0, Ask::Prove, r, second);
        assert_eq!(c.dealt.unseen[0][3], due);
    }
    c.dealt.unseen[0][3] = true;
    assert!(c.weigh_whole(0, Ask::Prove, Some(Reply::Missing(Vec::new())), false) && c.dealt.unseen[0][3]);
}

#[cfg(feature = "cheat")]
#[test]
fn a_complaint_or_commits_answer_a_whole_request() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    let reply = until(&mut c, &mut parties, 2, Ask::List(true));
    assert!(!c.weigh(2, Ask::Prove, Some(reply.clone())) && !c.named[1]);
    assert!(c.weigh_whole(2, Ask::Prove, Some(reply), false) && c.named[1]);
    let list = list_of(&c, 2, 3);
    let (lambda, commits) = (seeds::list_digest(&c.pi, &list), signed_by_three(&c, &list, b"commit"));
    let shown = |n: usize| Reply::Marks {
        mark: None,
        commits: Some((list.clone(), commits[..n].to_vec())),
        last: None,
    };
    assert!(!c.weigh_whole(2, Ask::Cubes, Some(shown(2)), true) && c.lambda != lambda);
    assert!(c.weigh_whole(2, Ask::Cubes, Some(shown(3)), true) && c.lambda == lambda);
}

#[test]
fn a_complaint_of_macs_answers_a_whole_request_from_the_ends_on_and_holds_its_later_steps() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Key);
    c.whole[0] = true;
    for (ask, taken) in [(Ask::Prove, false), (Ask::Sign, false), (Ask::Ends, true), (Ask::Key, true)] {
        c.circuit.check.waits[0] = [false; 4];
        assert_eq!(c.weigh_whole(0, ask, Some(Reply::Complain(vec![1])), false), taken, "{ask:?}");
        assert_eq!(c.next_step(0), if taken { None } else { Some(Ask::Key) });
    }
    c.circuit.check.again[0] = [false, true, false];
    assert!(c.choices(0).is_empty());
    c.whole[0] = false;
    assert_eq!(c.choices(0), vec![Ask::Key, Ask::Cubes]);
}

#[test]
fn two_final_signatures_send_each_other_party_to_its_last_step_or_to_repair() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Final);
    (c.level[2], c.circuit.finals[0]) = (CUBED, Some(Vec::new()));
    assert_eq!((c.next_step(2), c.next_step(3)), (Some(Ask::Key), Some(Ask::Final)));
    c.circuit.finals[1] = Some(Vec::new());
    assert_eq!([0, 2, 3].map(|j| c.next_step(j)), [None, Some(Ask::Repair), Some(Ask::Final)]);
    c.whole[3] = true;
    assert_eq!(c.next_step(3), Some(Ask::Repair));
}

#[test]
fn points_have_the_number_and_lengths_of_the_windows() {
    let w = cut(&[true, true, true, false], 0);
    let good: Vec<Vec<u32>> = w.iter().map(|x| vec![0; x.hi - x.lo]).collect();
    let (mut more, mut fewer, mut longer) = (good.clone(), good.clone(), good.clone());
    more.push(Vec::new());
    fewer.pop();
    longer[0].push(0);
    assert!(
        shaped(&w, 0, &good) && !shaped(&w, 0, &more) && !shaped(&w, 0, &fewer) && !shaped(&w, 0, &longer)
    );
    assert!(shaped(&w, 3, &[]) && !shaped(&w, 3, &good));
}

#[test]
fn a_move_to_another_list_counts_no_accept_of_the_same_round_as_late() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    let list = list_of(&c, 2, 3);
    let (lambda, commits) = (seeds::list_digest(&c.pi, &list), signed_by_three(&c, &list, b"commit"));
    c.replies[0] = Some(Reply::Marks { mark: None, commits: Some((list, commits)), last: None });
    c.requests();
    assert_eq!((c.lambda, c.misses), (lambda, [0; 4]));
}

#[test]
fn commits_outrank_a_later_mark_and_keep_the_list_after_a_proof() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    let shown = |a: usize, b: usize| {
        let list = list_of(&c, a, b);
        let commits = signed_by_three(&c, &list, b"commit");
        Some((list, commits))
    };
    let (commits, mark, other) = (shown(2, 3), mark_on(&c, 1, 3, 5), shown(1, 2));
    c.took_over = true;
    assert!(c.take_marks(2, None, commits));
    let bound = c.lambda;
    c.take_marks(1, mark, None);
    c.take_marks(1, None, other);
    c.chosen.refuted = true;
    c.named[2] = true;
    c.list_if_due();
    assert_eq!(c.lambda, bound);
    c.chosen.bound = false;
    c.list_if_due();
    assert_ne!(c.lambda, bound);
}

#[test]
fn parties_that_enter_windows_have_no_open_request() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    let prove = slot(Ask::Prove);
    c.drop_round(1);
    (c.misses[0], c.open[0][prove], c.open[2][prove]) = (1, true, true);
    c.mend_windows(false);
    assert!(member(&c.circuit.windows[1], 2) && !c.open[2][prove] && c.open[0][prove]);
    c.open[1][prove] = true;
    c.cut_anew(&[false, true, true, true]);
    assert!(!c.open[1][prove] && c.open[0][prove]);
}

#[test]
fn a_part_that_is_due_holds_back_tags_and_stays_due_after_a_final_signature() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    let given = [Given { from: 1, to: 3, about: 2, full: false, body: vec![0; 64 + TAG] }];
    let sig = c.chosen.accepts[1].clone().unwrap();
    c.dealt.unseen[1][3] = true;
    c.circuit.finals[1] = Some(Vec::new());
    assert!(c.take_accept(1, false, sig.clone(), Vec::new()) && c.dealt.unseen[1][3]);
    c.keep_all_given(1, &given);
    assert!(c.ending.given.is_empty());
    c.circuit.finals[1] = None;
    assert!(c.take_accept(1, false, sig, Vec::new()) && !c.dealt.unseen[1][3]);
    c.keep_all_given(1, &given);
    assert_eq!(c.ending.given.len(), 1);
}

#[test]
fn a_party_that_always_lacks_key_tags_holds_nothing_up() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Final);
    for _ in 0..30 {
        if c.status() == Status::Going {
            c.requests();
        } else {
            for p in 0..4 {
                deliver(&mut c, p, if p == 0 { Err(Abort::Tag) } else { Ok(()) });
            }
        }
    }
    assert_eq!(c.status(), Status::Done);
}

#[test]
fn a_coordinator_needs_a_purpose_of_this_version_and_its_own_key_pair() {
    let (key, sk) = secret(4);
    let refused =
        |p: &Purpose, key: &[u8], sk: &[u8]| Coordinator::new(p, key, sk, &[8; 32]).err() == Some(Abort::Key);
    assert!(!refused(&purpose(), &key, &sk));
    assert!(refused(&Purpose { rules: RULES + 1, ..purpose() }, &key, &sk));
    assert!(refused(&purpose(), &key, &secret(5).1));
    assert!(refused(&purpose(), &key[1..], &sk));
    assert_eq!(Coordinator::new(&purpose(), &key, &sk, &[0; 32]).err(), Some(Abort::Key));
}

#[test]
fn each_request_and_delivery_bears_a_stamp_of_its_own() {
    let (mut c, mut parties) = world(&[]);
    let mut stamps = Vec::new();
    while c.status() == Status::Going {
        for (p, m) in c.requests() {
            stamps.push(m[..=wire::STAMP].to_vec());
            c.take(p, parties[p].answer(&m));
        }
    }
    for _ in 0..2 {
        stamps.extend(c.deliveries().iter().map(|x| x.1[..=wire::STAMP].to_vec()));
    }
    stamps.extend(restarted(&c).unwrap().requests().iter().map(|x| x.1[..=wire::STAMP].to_vec()));
    let other = Purpose { task: Vec::new(), ..purpose() };
    let mut second = Coordinator::new(&other, &secret(4).0, &secret(4).1, &[8; 32]).unwrap();
    stamps.extend(second.requests().iter().map(|x| x.1[..=wire::STAMP].to_vec()));
    let count = stamps.len();
    stamps.sort();
    stamps.dedup();
    assert_eq!((stamps.len(), count), (36 + 8 + 4 + 4, 52));
}

#[test]
fn an_outcome_counts_once_and_only_for_the_last_delivery_to_its_party() {
    let mut c = delivering();
    let names = |c: &mut Coordinator| -> Vec<View> {
        c.deliveries().iter().map(|x| wire::answers(&c.pi, x.0, &x.1)).collect()
    };
    let (old, new) = (names(&mut c), names(&mut c));
    for other in [old[0], new[1]] {
        c.delivered(0, &other, Err(Abort::Link));
        assert!(c.refusals().is_empty());
    }
    for _ in 0..2 {
        c.delivered(0, &new[0], Err(Abort::Link));
        assert_eq!((c.refusals().len(), c.ending.tries[0]), (1, 1));
    }
    c.named[1] = true;
    c.make_due(1);
    c.delivered(1, &new[1], Err(Abort::Link));
    assert_eq!(c.refusals().len(), 1);
}

#[test]
fn only_an_answer_that_names_the_open_message_ends_the_wait_on_a_party() {
    let waits = |c: &Coordinator| [0, 1, 2, 3, 4].map(|p| c.awaits(p));
    let (mut c, mut parties) = world(&[]);
    assert_eq!(waits(&c), [false; 5]);
    let old = parties[0].answer(&c.requests()[0].1);
    let new = parties[0].answer(&c.requests()[0].1);
    for other in [old, Err(Abort::Order), Ok(vec![1])] {
        c.take(0, other);
        assert_eq!(waits(&c), [true, true, true, true, false]);
    }
    c.take(0, new);
    assert_eq!(waits(&c), [false, true, true, true, false]);
    let mut c = delivering();
    assert!(c.requests().is_empty());
    assert_eq!(waits(&c), [false; 5]);
    let [old, new] = [c.deliveries(), c.deliveries()].map(|sent| wire::answers(&c.pi, 0, &sent[0].1));
    c.delivered(0, &old, Ok(()));
    assert_eq!(waits(&c), [true, true, true, true, false]);
    c.delivered(0, &new, Err(Abort::Link));
    c.named[1] = true;
    c.make_due(1);
    assert_eq!(waits(&c), [false, false, true, true, false]);
}

/// The final signature and the key tags of each party.
type Finals = Vec<(Vec<u8>, Vec<Given>)>;

/// A run up to the final signatures, which are not yet weighed.
fn at_the_end() -> (Coordinator, Finals) {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Final);
    let mut finals = Vec::new();
    for j in 0..4 {
        let Some(Reply::Final { sig, given }) = c.replies[j].take() else { panic!("a final signature") };
        finals.push((sig, given));
    }
    (c, finals)
}

#[test]
fn the_key_is_shown_and_the_windows_rest_once_two_final_signatures_hold() {
    let (mut c, finals) = at_the_end();
    assert!(!c.take_final(0, finals[1].0.clone(), Vec::new(), false) && c.circuit.finals[0].is_none());
    for j in 0..2 {
        assert!(c.published().is_none());
        c.circuit.windows[0] = Vec::new();
        c.settle(false);
        assert!(!c.circuit.windows[0].is_empty());
        assert!(c.take_final(j, finals[j].0.clone(), Vec::new(), false));
    }
    assert!(c.published().unwrap().proved(&purpose()).is_some());
    c.circuit.windows[0] = Vec::new();
    c.settle(false);
    assert!(c.circuit.windows[0].is_empty() && c.status() == Status::Going);
}

#[test]
fn a_final_state_counts_with_two_signatures_on_one_key_and_ends_the_run_with_three() {
    let (done, finals) = at_the_end();
    let (list, replies) = (done.chosen.list.clone(), done.replies());
    let shown = |who: &[usize]| who.iter().map(|&i| (i, finals[i].0.clone())).collect::<Signatures>();
    let (mut c, _) = world(&[]);
    c.set_list(list.clone());
    assert!(c.take_last(1, Some((list.clone(), replies.clone(), shown(&[0, 1])))));
    assert!(c.published().is_none(), "no commits were shown");
    c.take_marks(1, None, Some((list.clone(), signed_by_three(&c, &list, b"commit"))));
    assert_eq!(c.chosen.holders, [false, true, true, true]);
    let mut other = replies.clone();
    other[3][0] ^= 1;
    let (_, body) = crate::keygen::ending(&c.pi, &c.lambda, &other).unwrap();
    let false_one = vec![(3, seeds::sign(&secret(3).1, &c.ids, &c.pi, 3, b"final", &body).unwrap())];
    assert!(c.take_last(3, Some((list.clone(), other, false_one))));
    assert!(!c.take_last(2, Some((list.clone(), replies[..3].to_vec(), shown(&[0, 1])))));
    let swapped = vec![(0, finals[2].0.clone()), (2, finals[0].0.clone())];
    assert!(c.take_last(2, Some((list.clone(), replies.clone(), swapped))));
    assert!(c.take_last(1, Some((list.clone(), replies.clone(), shown(&[1])))));
    assert!(signers(&c.circuit.finals) == 0 && c.circuit.stands == [false; 2] && !c.chosen.holders[0]);
    assert!(c.take_last(2, Some((list.clone(), replies.clone(), shown(&[0])))));
    assert!(c.published().is_some() && c.circuit.stands == [true; 2] && c.chosen.holders[0]);
    assert!(!c.chosen.ended);
    assert!(c.take_last(2, Some((list, replies, shown(&[0, 2])))) && c.chosen.ended);
    c.settle(false);
    assert_eq!(c.status(), Status::Done);
}

#[test]
fn a_pairing_counts_only_beside_a_final_signature_that_holds() {
    for (signer, taken) in [(2, false), (1, true)] {
        let (mut c, finals) = at_the_end();
        c.ending.repairing = Some(3);
        (c.dealt.unseen[1][3], c.ending.short[1][3], c.ending.gave) = (true, true, true);
        c.asked = [None, Some(Ask::Pair), None, None];
        c.replies[1] = Some(Reply::Final { sig: finals[signer].0.clone(), given: finals[1].1.clone() });
        c.after_pairs();
        assert_eq!((c.dealt.unseen[1][3], c.ending.short[1][3]), (!taken, !taken));
        assert_eq!((c.ending.given.is_empty(), c.ending.due), (!taken, [false, taken, false, true]));
    }
}

#[test]
fn a_party_that_lacks_bytes_though_all_went_out_is_asked_for_its_hello() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    let (own, other) = (c.dealt.hellos[2].clone().unwrap(), c.dealt.hellos[1].clone().unwrap());
    assert!(c.take_missing(2) && c.run_ask(2) == Some(Ask::Hello));
    assert!(!c.take_hello(2, other) && c.run_ask(2) == Some(Ask::Hello));
    assert!(c.take_hello(2, own) && c.run_ask(2).is_none());
    c.dealt.items[0][3] = Vec::new();
    assert!(c.take_missing(3) && c.run_ask(3) == Some(Ask::Forward(2)));
}

#[test]
fn marks_are_asked_again_while_the_run_stands_still_short_of_two_final_signatures() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Cubes);
    let commits = c.chosen.commits.clone();
    c.chosen.commits = [None, None, None, None];
    c.idle = false;
    assert!(c.choices(0).is_empty());
    c.idle = true;
    assert_eq!(c.choices(0), vec![Ask::Marks]);
    c.level[1] = PROVED;
    assert_eq!(c.choices(1), vec![Ask::Ends]);
    for (failed, marks, both) in [(3, 0, false), (4, 0, true), (6, 1, false), (7, 1, true)] {
        (c.fails[1][slot(Ask::Ends)], c.fails[1][slot(Ask::Marks)]) = (failed, marks);
        assert_eq!(c.choices(1).contains(&Ask::Marks), both, "{failed} {marks}");
    }
    (c.level[1], c.chosen.commits) = (CUBED, commits);
    assert_eq!(c.choices(1), vec![Ask::Marks]);
    c.circuit.finals[1] = Some(Vec::new());
    assert_eq!(c.choices(1), vec![Ask::Marks]);
    c.circuit.finals[2] = Some(Vec::new());
    assert!(c.choices(1).is_empty());
    c.circuit.finals = [None, None, None, None];
    (c.level[1], c.chosen.commits) = (ENDED, [None, None, None, None]);
    (c.idle, c.asked) = (false, [None; 4]);
    assert_eq!(c.requests().len(), 4);
    assert_eq!((c.status(), c.asked), (Status::Going, [Some(Ask::Marks); 4]));
}

#[test]
fn a_round_that_brings_nothing_new_stands_still() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    c.idle = true;
    c.after_run();
    assert!(!c.idle);
    c.after_run();
    assert!(c.idle);
}

#[test]
fn an_item_is_named_by_its_header_and_lies_under_the_kept_hello() {
    let (mut c, mut parties) = world(&[]);
    let Reply::Deal(d) = until(&mut c, &mut parties, 1, Ask::Deal) else { panic!("a dealing") };
    assert!(c.item_fits(&d.header, &d.items[0]));
    let mut unnamed = d.items[0].clone();
    unnamed.masked[0] ^= 1;
    assert!(!c.item_fits(&d.header, &unnamed));
    let changes: [fn(&mut Item); 3] = [|x| x.key_hash[0] ^= 1, |x| x.masked.push(0), |x| x.to = 1];
    for (k, change) in changes.iter().enumerate() {
        let mut bad = d.clone();
        change(&mut bad.items[0]);
        bad.resign(&secret(1).1, &c.ids, &c.pi).unwrap();
        assert!(!c.item_fits(&bad.header, &bad.items[0]), "change {k}");
    }
    let mut unsigned = d.clone();
    unsigned.header.sig[9] ^= 1;
    assert!(!c.take_deal(1, unsigned) && c.dealt.headers[1].is_none() && c.take_deal(1, d));
}

#[test]
fn a_certificate_taken_from_a_mark_is_not_signed_anew() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    let taken = mark_on(&c, 0, 1, 5).unwrap().1;
    c.chosen.certificate = Some(taken.clone());
    c.requests();
    assert!(c.circuit.stands[0] && c.chosen.certificate == Some(taken));
}

#[test]
fn a_reply_counts_only_for_the_request_that_it_names() {
    let (mut c, mut parties) = world(&[]);
    let requests = c.requests();
    c.take(0, parties[0].answer(&Request::Marks.encode()));
    assert!(c.replies[0].is_none());
    c.take(0, parties[0].answer(&requests[0].1));
    assert!(c.replies[0].is_some());
    for _ in 0..3 * REFUSALS {
        c.take(1, Err(Abort::Order));
    }
    assert!((REFUSALS / 2..=REFUSALS).contains(&c.refusals().len()));
}

#[test]
fn only_a_higher_draw_replaces_a_hello_and_drops_what_rested_on_it() {
    let (mut c, finals) = at_the_end();
    c.keep_all_given(0, &finals[0].1);
    let (old, count) = (c.dealt.hellos[2].clone(), c.ending.given.len());
    let drawn = |draw| Hello::make(2, draw, &[9; 64], &secret(2).1, &c.ids, &c.pi).unwrap();
    let (same, higher) = (drawn(0), drawn(1));
    assert!(!c.take_hello(2, same) && c.dealt.hellos[2] == old && c.ending.given.len() == count);
    assert!(!c.part_due(0, 2) && c.dealt.headers[2].is_some());
    assert!(c.take_hello(2, higher) && c.part_due(0, 2) && c.dealt.headers[2].is_none());
    assert!(c.dealt.items[0][2].is_empty() && c.ending.given.iter().all(|g| g.to != 2));
    assert!(!c.ending.given.is_empty());
}

#[test]
fn a_list_needs_three_parties_with_items_and_new_items_go_out_with_it() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    let held = [c.dealt.items[0][2][0].clone(), c.dealt.items[1][2][0].clone()];
    (c.dealt.items[0][2], c.dealt.items[1][2]) = (Vec::new(), Vec::new());
    assert!(c.pair_list(0, 1).is_some());
    let third = std::mem::take(&mut c.dealt.items[0][3]);
    assert!(c.pair_list(0, 1).is_none());
    c.dealt.items[0][3] = third;
    c.chosen.missing[2] = true;
    assert!(!c.choices(2).contains(&Ask::List(false)));
    c.keep_item(&held[0].0, &held[0].1);
    assert!(c.chosen.missing[2] && c.choices(2).contains(&Ask::List(false)));
    c.keep_item(&held[1].0, &held[1].1);
    assert!(!c.chosen.missing[2]);
}

#[test]
fn accepts_commits_proofs_ends_and_vectors_have_their_signatures_and_lengths() {
    let (mut c, mut parties) = world(&[]);
    let Reply::Accept { sig, points } = until(&mut c, &mut parties, 0, Ask::List(true)) else {
        panic!("accept")
    };
    assert!(!c.take_accept(0, true, vec![0; sig.len()], points.clone()));
    assert!(
        !c.take_accept(0, true, sig.clone(), points[1..].to_vec()) && c.take_accept(0, true, sig, points)
    );
    let Reply::Commit { sig, points } = until(&mut c, &mut parties, 0, Ask::Commit(true)) else {
        panic!("commit")
    };
    assert!(!c.take_commit(0, true, c.chosen.accepts[0].clone(), points.clone()));
    assert!(
        !c.take_commit(0, true, sig.clone(), points[1..].to_vec()) && c.take_commit(0, true, sig, points)
    );
    let Reply::Proof { proof, tags } = until(&mut c, &mut parties, 0, Ask::Prove) else { panic!("proof") };
    let mut short = proof.clone();
    short.rounds.pop();
    assert!(!c.take_proof(0, short, tags) && c.take_proof(0, proof, tags));
    let Reply::Ends { ends, tags } = until(&mut c, &mut parties, 0, Ask::Ends) else { panic!("ends") };
    c.circuit.check.again[0] = [true; 3];
    assert!(!c.take_ends(0, ends[1..].to_vec(), tags) && c.circuit.check.again[0][0] && !c.circuit.trusted);
    assert!(c.take_ends(0, ends, tags) && !c.circuit.check.again[0][0]);
    c.circuit.check.again[0] = [false; 3];
    for (step, ask) in [Ask::Cubes, Ask::Key].into_iter().enumerate() {
        let Reply::Vector { values, tags } = until(&mut c, &mut parties, 0, ask) else { panic!("vector") };
        assert!(c.circuit.trusted);
        assert!(!c.take_vector(0, step, values[1..].to_vec(), tags) && c.take_vector(0, step, values, tags));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_proof_against_a_holder_drops_its_forward_alone() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2))), (0, Lie::FalseForward)]);
    until(&mut c, &mut parties, 0, Ask::Forward(2));
    let Reply::Complaint(x) = until(&mut c, &mut parties, 2, Ask::List(true)) else { panic!("a complaint") };
    let from = |c: &Coordinator| c.chosen.forwards[2].iter().map(|f| f.from).collect::<Vec<_>>();
    assert_eq!(from(&c), vec![0, 3]);
    assert!(c.take_complaint(2, &x) && c.named[0] && from(&c) == vec![3]);
}

#[cfg(feature = "cheat")]
#[test]
fn a_proof_on_a_forward_keeps_a_deal_with_its_item_and_another_forward() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2))), (0, Lie::FalseForward)]);
    until(&mut c, &mut parties, 0, Ask::Forward(2));
    let Reply::Complaint(x) = until(&mut c, &mut parties, 2, Ask::List(true)) else { panic!("a complaint") };
    c.dealt.items[0][2][0].1 = x.item.clone();
    let mut other = c.chosen.forwards[2][0].clone();
    other.item.masked[0] ^= 1;
    c.chosen.forwards[2].push(other.clone());
    assert!(c.take_complaint(2, &x) && c.dealt.items[0][2].len() == 1);
    assert!(c.chosen.forwards[2].len() == 2 && c.chosen.forwards[2][1] == other);
}

#[test]
fn other_squares_void_the_cubes() {
    for other in [0, 1] {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::Prove);
        c.circuit.stands[0] = false;
        c.circuit.points[0][0].as_mut().unwrap()[0][0] ^= other;
        c.open_round(0);
        assert_eq!((c.circuit.stands[1], c.circuit.opened[1].is_empty()), (other == 0, other == 1));
    }
}

#[test]
fn the_squares_open_only_with_a_certificate() {
    // The secret is changed in memory for no call of requests, for one, and for all.
    for faulty in [0, 1, 20] {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::List(true));
        let mut bare = false;
        for round in 0..20 {
            c.secret[0] ^= (round < faulty) as u8;
            let requests = c.requests();
            c.secret[0] ^= (round < faulty) as u8;
            bare |= c.circuit.stands[0] && c.chosen.certificate.is_none();
            for (p, m) in requests {
                let reply = parties[p].answer(&m);
                c.take(p, reply);
            }
        }
        assert_eq!((c.status() == Status::Deliver, bare), (faulty < 20, false), "{faulty}");
    }
}

#[test]
fn the_run_waits_for_no_party_that_fell_behind_or_lacks_bytes() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    assert!(!c.stuck(1, 2, false));
    c.level[2] = ACCEPTED;
    assert!(c.stuck(1, 2, false));
    (c.level[2], c.best[2]) = (NEW, NEW);
    assert!(!c.stuck(1, 2, false));
    c.chosen.missing[2] = true;
    assert!(c.stuck(1, 2, false));
}

#[test]
fn windows_are_cut_without_a_named_prover_for_whose_signature_all_wait() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Ends);
    (c.asked, c.named[3]) = ([None; 4], true);
    for j in 0..3 {
        c.circuit.check.waits[j][3] = true;
    }
    assert!(member(&c.circuit.windows[0], 3));
    assert_eq!(c.requests().len(), 3);
    assert!(!member(&c.circuit.windows[0], 3));
}

/// A run whose last deliveries are due.
fn delivering() -> Coordinator {
    let (mut c, finals) = at_the_end();
    for (j, (sig, given)) in finals.into_iter().enumerate() {
        assert!(c.take_final(j, sig, given, false));
    }
    c.settle(false);
    assert_eq!(c.status(), Status::Deliver);
    c
}

#[test]
fn a_missed_delivery_is_made_again_a_few_times_and_then_left_to_repair() {
    let mut c = delivering();
    for k in 0..DELIVERIES {
        assert!(c.ending.due[0] && c.owes_repair(0), "try {k}");
        deliver(&mut c, 0, Err(Abort::Link));
    }
    deliver(&mut c, 1, Ok(()));
    assert!(!c.ending.due[0] && c.owes_repair(0) && !c.owes_repair(1));
    c.make_due(1);
    assert!(c.owes_repair(1));
}

#[test]
fn only_sets_that_are_lacking_are_asked_of_givers_that_hold_the_present_part() {
    let mut c = delivering();
    c.dealt.unseen[3][0] = true;
    deliver(&mut c, 0, Err(Abort::Tag));
    let hashed = |g: &&Given| g.to == 0 && !g.full && g.from != 3;
    let wanted: Vec<_> = c.ending.given.iter().filter(hashed).map(|g| (g.from, 0, g.about)).collect();
    assert!(!wanted.is_empty() && wanted.iter().all(|w| c.ending.wanted.contains(w)));
    assert_eq!(c.ending.wanted.len(), wanted.len());
    let (g, _, w) = wanted[0];
    (c.asked[g], c.replies[g]) = (Some(Ask::Tags(0, w)), None);
    assert!(!c.repair_due(0)[g]);
    c.after_tags();
    assert!(c.repair_due(0)[g]);
}

#[test]
fn a_repair_counts_its_rounds_anew_and_bounds_its_rounds_of_forwards() {
    let mut c = delivering();
    assert!(!c.repair(3));
    (c.stage, c.rounds) = (Stage::Done, ROUND_CAP);
    assert!(c.repair(3) && !c.requests().is_empty() && c.status() == Status::Going);
    for k in 0..=REPAIR_FORWARDS {
        (c.stage, c.replies[3]) = (Stage::RepairOpen, Some(Reply::Missing(Vec::new())));
        c.after_repair();
        assert_eq!(c.stage, if k < REPAIR_FORWARDS { Stage::RepairForward } else { Stage::Done });
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_repair_goes_on_after_a_complaint_that_holds() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    let reply = until(&mut c, &mut parties, 2, Ask::List(true));
    for (party, goes_on) in [(3, false), (2, true)] {
        (c.stage, c.ending.repairing) = (Stage::RepairOpen, Some(party));
        c.replies[party] = Some(reply.clone());
        c.after_repair();
        assert_eq!((c.stage == Stage::RepairOpen, c.named[1]), (goes_on, goes_on));
    }
}

#[test]
fn a_repaired_party_holds_its_bytes_and_the_parts_that_it_was_handed() {
    for repaired in [false, true] {
        let (mut c, finals) = at_the_end();
        (c.chosen.holders[3], c.dealt.unseen[3][0]) = (false, true);
        assert!(c.take_final(3, finals[3].0.clone(), Vec::new(), repaired));
        assert_eq!((c.chosen.holders[3], c.dealt.unseen[3][0]), (repaired, !repaired));
    }
}

/// The coordinator after a restart from its present disk.
fn restarted(c: &Coordinator) -> Result<Coordinator, Abort> {
    Coordinator::restart(&purpose(), &secret(4).0, &secret(4).1, &[9; 32], &[secret(5).0], &c.disk())
}

/// A coordinator with hellos, items, a certificate, two commits and a forward.
#[cfg(feature = "cheat")]
fn with_forward() -> Coordinator {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    until(&mut c, &mut parties, 0, Ask::Prove);
    c.chosen.commits = [c.chosen.commits[0].clone(), None, None, c.chosen.commits[3].clone()];
    assert!(signers(&c.chosen.commits) == 2 && !c.chosen.forwards[2].is_empty());
    c
}

#[cfg(feature = "cheat")]
#[test]
fn a_restart_keeps_the_list_with_its_certificate_commits_holders_and_items() {
    let mut c = with_forward();
    let back = restarted(&c).unwrap();
    assert!(back.took_over && back.marks_due == [true; 4]);
    assert!(back.lambda == c.lambda && back.chosen.certificate == c.chosen.certificate);
    assert!(back.chosen.commits == c.chosen.commits && back.chosen.shown && !back.chosen.bound);
    assert!(back.dealt.items == c.dealt.items && back.chosen.forwards == c.chosen.forwards);
    let accepts = &c.chosen.certificate.as_ref().unwrap().accepts;
    assert!(accepts.iter().all(|x| back.chosen.holders[x.0]));
    let commits = signed_by_three(&c, &c.chosen.list, b"commit");
    c.chosen.commits = c.shown_signatures(&c.chosen.list, &commits, b"commit");
    (c.chosen.certificate, c.chosen.bound) = (None, true);
    let back = restarted(&c).unwrap();
    assert!(back.lambda == c.lambda && back.chosen.bound && back.chosen.holders == [false, true, true, true]);
    c.chosen.bound = false;
    assert!(restarted(&c).unwrap().chosen.list.is_empty());
}

#[cfg(feature = "cheat")]
#[test]
fn a_restart_refuses_each_stored_value_that_fails_its_test() {
    let changes: [fn(&mut Coordinator); 9] = [
        |c| c.dealt.hellos[0].as_mut().unwrap().sig[9] ^= 1,
        |c| c.dealt.items[0][3][0].0.sig[9] ^= 1,
        |c| c.dealt.items[0][3][0].1.masked[0] ^= 1,
        |c| c.dealt.items[2][3] = c.dealt.items[0][3].clone(),
        |c| c.dealt.items[0][2] = c.dealt.items[0][3].clone(),
        |c| c.chosen.commits[0].as_mut().unwrap()[9] ^= 1,
        |c| c.chosen.certificate.as_mut().unwrap().sig[9] ^= 1,
        |c| (c.chosen.certificate, c.chosen.bound) = (None, true),
        |c| c.chosen.forwards[2][0].sig[9] ^= 1,
    ];
    for (k, change) in changes.iter().enumerate() {
        let mut c = with_forward();
        change(&mut c);
        assert!(restarted(&c).err() == Some(Abort::Key), "change {k}");
    }
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Deal);
    assert!(restarted(&c).is_ok());
    c.dealt.hellos[0].as_mut().unwrap().sig[9] ^= 1;
    assert!(restarted(&c).err() == Some(Abort::Key), "a hello with no item under it");
}

#[test]
fn commits_count_on_a_valid_list_and_marks_of_named_parties_do_not_count() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    let list = list_of(&c, 2, 3);
    let (commits, mut unsigned) = (signed_by_three(&c, &list, b"commit"), list.clone());
    unsigned[0].sig[9] ^= 1;
    assert!(!c.take_marks(1, None, None), "an answer that was not due and moves nothing");
    assert!(!c.take_marks(1, None, Some((unsigned, commits.clone()))) && !c.chosen.bound);
    assert!(c.take_marks(1, None, Some((list, commits))) && c.chosen.bound);
    c.marks = [Some(c.lambda), Some(c.lambda), None, None];
    c.named[1] = true;
    assert_eq!(c.marks_on(&c.lambda), 1);
}

#[cfg(feature = "cheat")]
#[test]
fn a_new_hello_voids_forwards_to_it_and_keeps_the_items_under_its_listed_table() {
    let mut c = with_forward();
    let drawn = |j: usize| {
        Hello::make(j, 1, &[9; 64], &secret(j).1, &purpose().identities, &purpose().digest()).unwrap()
    };
    assert!(c.under_list(&c.dealt.items[0][3][0].0) && !c.under_list(&c.dealt.items[2][3][0].0));
    assert!(c.chosen.forwarded[3][2] && c.take_hello(2, drawn(2)));
    assert!(c.chosen.forwards[2].is_empty() && c.owes_forward(3, 2) && c.dealt.items[2][3].is_empty());
    c.chosen.holders[3] = false;
    assert!(!c.owes_forward(3, 2) && c.owes_forward(0, 2));
    c.named[2] = true;
    assert!(!c.owes_forward(0, 2));
    assert!(c.take_hello(0, drawn(0)) && !c.dealt.items[0][3].is_empty());
}

#[test]
fn calls_for_a_party_that_was_not_asked_or_does_not_exist_change_nothing() {
    let mut c = delivering();
    c.asked = [None; 4];
    c.take(4, Err(Abort::Order));
    c.take(0, Err(Abort::Order));
    deliver(&mut c, 4, Ok(()));
    deliver(&mut c, 0, Ok(()));
    deliver(&mut c, 0, Err(Abort::Link));
    assert!(c.refusals().is_empty() && !c.ending.due[0] && !c.owes_repair(4));
    c.named[1] = true;
    c.make_due(1);
    assert!(!c.ending.due[1] && !c.owes_repair(1) && c.owes_repair(2));
    c.stage = Stage::Done;
    assert!(!c.repair(4) && !c.repair(1) && c.repair(2));
}

#[test]
fn a_delivery_holds_the_key_tags_of_its_party_alone() {
    let mut c = delivering();
    for (j, bytes) in c.deliveries() {
        let given = Delivery::decode(&bytes).unwrap().given;
        assert!(given.len() == 6 && given.iter().all(|g| g.to == j));
    }
}

#[test]
fn a_repair_ends_if_its_party_sends_no_hello() {
    for (sender, goes_on) in [(1, false), (2, true)] {
        let mut c = delivering();
        c.stage = Stage::Done;
        assert!(c.repair(2));
        c.replies[sender] = Some(Reply::Hello(c.dealt.hellos[sender].clone().unwrap()));
        c.after_repair_hello();
        assert_eq!(c.stage, if goes_on { Stage::RepairOpen } else { Stage::Done });
    }
}

#[test]
fn a_vector_off_the_line_of_three_names_its_sender_and_silence_names_nobody() {
    let (mut c, _) = world(&[]);
    let on = |j: u32| Some(vec![5 + 2 * j]);
    assert!(c.name_off_line(&[on(0), on(1), on(2), None]).is_some() && c.named == [false; 4]);
    assert!(c.name_off_line(&[on(0), on(9), on(2), on(3)]).is_some());
    assert_eq!(c.named, [false, true, false, false]);
}

#[test]
fn a_vector_on_the_line_keeps_its_values_and_takes_new_macs() {
    for (step, ask) in [Ask::Key, Ask::Final].into_iter().enumerate() {
        for on in [true, false] {
            let (mut c, mut parties) = world(&[]);
            until(&mut c, &mut parties, 0, ask);
            let kept = |c: &Coordinator| [&c.circuit.cubes, &c.circuit.tees][step][1].clone().unwrap();
            let (values, mut tags) = kept(&c);
            assert!(c.circuit.on_line[step][1]);
            tags[0][0] ^= 1;
            assert!(c.take_vector(1, step, values.clone(), tags) && !c.named[1]);
            assert!(kept(&c) == (values.clone(), tags));
            let mut other = values.clone();
            other[0] ^= 1;
            c.circuit.on_line[step][1] = on;
            assert!(c.take_vector(1, step, other.clone(), tags));
            assert!(c.named[1] == on && kept(&c).0 == if on { values } else { other });
        }
    }
}

#[test]
fn the_first_points_stand_and_a_sum_is_compared_only_with_points_that_were_asked_for() {
    for bare in [false, true] {
        let (mut c, mut parties) = world(&[]);
        let Reply::Proof { proof, tags } = until(&mut c, &mut parties, 0, Ask::Prove) else {
            panic!("proof")
        };
        let first = c.circuit.points[0][0].clone();
        c.keep_points(0, 0, true, Vec::new());
        assert!(c.circuit.points[0][0] == first);
        (c.circuit.points[0][0], c.circuit.bare) = (None, bare);
        assert!(c.take_proof(0, proof, tags));
        assert_eq!(c.named[0], !bare);
    }
}

#[test]
fn a_named_party_holds_no_prover_to_a_signature() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Ends);
    assert!(c.take_complain(0, &[1]) && c.signature_due(1));
    c.named[0] = true;
    assert!(!c.signature_due(1));
}

#[test]
fn marks_pass_in_answer_to_another_request_only_if_they_bring_final_signatures() {
    let (done, finals) = at_the_end();
    let (mut c, _) = world(&[]);
    let list = done.chosen.list.clone();
    let commits = Some((list.clone(), signed_by_three(&c, &list, b"commit")));
    assert!(c.take_marks(1, None, commits.clone()));
    let last = Some((list, done.replies(), vec![(0, finals[0].0.clone()), (1, finals[1].0.clone())]));
    for new in [true, false] {
        c.moved = false;
        let shown = Reply::Marks { mark: None, commits: commits.clone(), last: last.clone() };
        assert_eq!((c.weigh(1, Ask::Cubes, Some(shown)), c.moved), (new, new));
    }
}

#[test]
fn a_party_whose_marks_hello_or_dealing_are_due_enters_no_window() {
    let causes: [fn(&mut Coordinator); 3] =
        [|c| c.marks_due[2] = true, |c| c.dealt.hello_due[2] = true, |c| c.dealt.headers[2] = None];
    for (k, cause) in causes.iter().enumerate() {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::Prove);
        assert!(c.may_enter(2, false) && !c.stuck(1, 2, false));
        cause(&mut c);
        assert!(!c.may_enter(2, false) && c.stuck(1, 2, false), "cause {k}");
    }
}

#[test]
fn marks_are_due_again_every_few_rounds_until_two_final_signatures_hold() {
    for (round, signed, due) in [(MARKS_EVERY, 1, true), (MARKS_EVERY, 2, false), (MARKS_EVERY / 2, 1, false)]
    {
        let (mut c, finals) = at_the_end();
        for j in 0..signed {
            assert!(c.take_final(j, finals[j].0.clone(), Vec::new(), false));
        }
        (c.rounds, c.asked) = (round - 1, [None; 4]);
        c.requests();
        assert_eq!(c.marks_due, [due; 4], "round {round}, {signed} signed");
    }
}

#[test]
fn a_party_that_noted_a_loss_commits_nothing_though_it_holds_a_view() {
    for lost in [false, true] {
        let (mut c, mut parties) = world(&[]);
        until(&mut c, &mut parties, 0, Ask::List(true));
        let (_, request) = c.requests().into_iter().find(|x| x.0 == 0).unwrap();
        assert!(matches!(c.asked[0], Some(Ask::Commit(_))));
        parties[0].disk.lost = lost;
        assert_eq!(parties[0].answer(&request).err(), lost.then_some(Abort::Order));
    }
}

#[test]
fn a_party_does_not_serve_its_own_hello() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::List(true));
    for to in [0, 1] {
        let hello = c.dealt.hellos[to].clone().unwrap();
        let request = Request::Forward { list: c.chosen.list.clone(), hello };
        assert_eq!(parties[0].answer(&request.encode()).is_ok(), to == 1);
    }
    assert!(parties[0].served[0].is_empty());
}

#[test]
fn a_repair_needs_the_opened_key() {
    let (mut c, _) = at_the_end();
    c.stage = Stage::Done;
    let tee = std::mem::take(&mut c.circuit.tee);
    assert!(!c.repair(3));
    c.circuit.tee = tee;
    assert!(c.repair(3));
}

#[cfg(feature = "cheat")]
#[test]
fn a_complaint_counts_for_the_party_that_it_names_alone() {
    let (mut c, mut parties) = world(&[(1, Lie::FalseDeal(Some(2)))]);
    let Reply::Complaint(complaint) = until(&mut c, &mut parties, 2, Ask::List(true)) else {
        panic!("a complaint")
    };
    c.dealt.hellos[3] = c.dealt.hellos[2].clone();
    assert!(!c.take_complaint(3, &complaint) && !c.named[1]);
    assert!(c.take_complaint(2, &complaint) && c.named[1]);
}

#[test]
fn no_step_runs_ahead_of_the_list_the_squares_or_the_windows_of_the_cubes() {
    let (mut c, mut parties) = world(&[]);
    c.chosen.ended = true;
    c.settle(false);
    assert_eq!(c.status(), Status::Going);
    c.chosen.ended = false;
    until(&mut c, &mut parties, 0, Ask::Prove);
    for squares in [false, true] {
        c.circuit.stands = [squares, false];
        c.open_round(1);
        assert_eq!(c.circuit.stands[1], squares);
    }
    c.level[0] = ACCEPTED;
    assert!(matches!(c.next_step(0), Some(Ask::Commit(_))));
    c.circuit.windows[1] = Vec::new();
    assert!(c.next_step(0).is_none());
}

#[test]
fn a_passed_check_is_not_weighed_again() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Cubes);
    // The same change at all parties keeps the ends on a line, on which the first proof fails.
    for (ends, _) in c.circuit.check.ends.iter_mut().flatten() {
        ends[engine::END_VALUES - 1] = mldsa::ring::add(ends[engine::END_VALUES - 1], 1);
    }
    for passed in [true, false] {
        c.circuit.check.passed = passed;
        c.weigh_check();
        assert_eq!(c.named, [!passed, false, false, false]);
    }
}

#[test]
fn a_giver_is_noted_for_repair_if_its_set_cannot_be_asked_for_or_opened() {
    // In calm, party 1 is handed a set in full from its lower giver for each verifier: 0, and 2 for verifier 0.
    let column = |c: &Coordinator| [0, 1, 2, 3].map(|g| c.ending.short[g][1]);
    let mut c = delivering();
    c.ending.short = [[true; 4]; 4];
    deliver(&mut c, 1, Err(Abort::Tag));
    assert_eq!(column(&c), [false; 4], "all can be asked");
    for (from, to, marked) in [(1, 3, 3), (1, 2, 2), (1, 0, 1), (0, 1, 0), (3, 1, 3)] {
        let mut c = delivering();
        c.dealt.unseen[to][from] = true;
        deliver(&mut c, 1, Err(Abort::Tag));
        assert_eq!(column(&c), [0, 1, 2, 3].map(|g| g == marked && g != 1), "a part of {from} for {to}");
        // The last delivery leaves the note, and one that is not the last ends it.
        deliver(&mut c, 1, Ok(()));
        assert_eq!(column(&c), [0, 1, 2, 3].map(|g| g == marked && g != 1));
        c.make_due(1);
        deliver(&mut c, 1, Ok(()));
        assert_eq!(column(&c), [false; 4]);
    }
    let mut c = delivering();
    c.circuit.finals[3] = None;
    deliver(&mut c, 1, Err(Abort::Tag));
    assert_eq!(column(&c), [false, false, false, true], "a giver that has not signed");
}

#[test]
fn tests_over_lists_keep_an_early_verdict() {
    let (mut c, mut parties) = world(&[]);
    until(&mut c, &mut parties, 0, Ask::Ends);
    assert!(!c.take_complain(0, &[0, 1]) && c.take_complain(0, &[1]));
    // A holder that lacks the first of the bytes that it shares forwards nothing.
    let (list, hello) = (c.chosen.list.clone(), c.dealt.hellos[3].clone().unwrap());
    let mut bytes = parties[2].run.as_ref().unwrap().held.bytes.clone();
    let sigma = &parties[2].disk.sigma;
    let made =
        |b: &seeds::Bytes| seeds::make_forward(2, sigma, &secret(2).1, &c.ids, &c.pi, &list, b, &hello);
    assert!(made(&bytes).unwrap().is_some());
    let (i, l) = seeds::shared(&list, 2, 3)[0];
    bytes.held[i][l] = false;
    assert!(made(&bytes).unwrap().is_none());
    // Beside an item under another table, the first item is found and is not taken again.
    let first = c.dealt.items[0][3][0].clone();
    let mut other = first.clone();
    other.0.table[1][0] ^= 1;
    c.dealt.items[0][3].push(other);
    (c.dealt.unseen[3][0], c.ending.repairing, c.circuit.finals[3]) = (false, Some(0), Some(Vec::new()));
    assert!(c.has_item(&first.0, 3) && c.pair_item(3) == Some(0));
    c.keep_item(&first.0, &first.1);
    assert!(!c.dealt.unseen[3][0]);
}

#[test]
fn a_party_is_owed_a_repair_for_its_delivery_its_last_repair_or_its_hello() {
    let changes: [fn(&mut Coordinator); 4] = [
        |_| {},
        |c| c.ending.held[1] = false,
        |c| c.dealt.unseen[1][1] = true,
        |c| c.dealt.hello_due[1] = true,
    ];
    for (k, change) in changes.iter().enumerate() {
        let mut c = delivering();
        deliver(&mut c, 1, Ok(()));
        change(&mut c);
        assert_eq!(c.repair_due(1), [false, k > 0, false, false]);
    }
}
