//! Each check of a session refuses, beside a twin that passes.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::{Abort, Answer, File, Refined, Session, file_named, head, message_named, plays, set_named};

fn lengths_and_names<S>(d: &mut Desk, before: fn(&mut Desk) -> Step<S>, step: Run<S>, number: u8, tail: Why) {
    assert!(on(d, before, step, |r| r.to_vec()).is_ok());
    assert_eq!(on(d, before, step, |r| flipped(r, 1)), Err(REFUSED));
    assert_eq!(on(d, before, step, |r| flipped(r, 64)), Err(REFUSED));
    for byte in [number - 1, number + 1] {
        assert_eq!(on(d, before, step, |r| with(r, 0, &[byte])), Err(REFUSED));
    }
    assert_eq!(on(d, before, step, |r| r[..HEAD - 1].to_vec()), Err(MALFORMED));
    assert_eq!(on(d, before, step, |r| r[..HEAD].to_vec()), Err(MALFORMED));
    // The cue enters the echo alone.
    assert!(on(d, before, step, |r| flipped(r, 65)).is_ok());
    assert_eq!(on(d, before, step, |r| r[..r.len() - 1].to_vec()), Err(tail.clone()));
    assert_eq!(on(d, before, step, |r| [r, &[0]].concat()), Err(tail));
}
fn each_step(at: (u8, u64)) {
    let d = &mut Desk::sized(at, 0, 1, (2, 1, 16));
    lengths_and_names(d, commit, at_open, 2, MALFORMED);
    lengths_and_names(d, open, at_refine, 3, MALFORMED);
    // The tail of Reveal is the message, so a change there meets the approval.
    lengths_and_names(d, refine, at_reveal, 4, REFUSED);
    lengths_and_names(d, reveal, at_sign, 5, MALFORMED);
    lengths_and_names(d, asked, at_respond, 6, MALFORMED);
}
#[test]
fn c0_each_step_tests_its_number_the_name_and_the_length() {
    each_step(ALL[0]);
}
#[test]
fn c0_the_same_on_the_other_rows() {
    ALL[1..ALL.len().min(3)].iter().for_each(|&at| each_step(at));
}

#[test]
fn commit_needs_its_step_a_held_key_and_an_admitted_account() {
    let (d, other) = (&mut Desk::new(ALL[0], 2), Desk::sized(ALL[0], 1, 2, (3, 1, 16)));
    let request = d.c.begin(d.set, &[1; 32]).unwrap().1.remove(0);
    assert!(request.len() == HEAD && request[..65] == [&[1], &d.gid()[..]].concat());
    let p = &mut d.nodes[0].p;
    for bad in [&[][..], &request[..HEAD - 1], &[&request[..], &[0]].concat()] {
        assert_eq!(p.commit(&LEAD, &[1; 48], bad).err(), Some(Abort::Malformed));
    }
    let theirs = other.c.begin(other.set, &[1; 32]).unwrap().1.remove(0);
    for bad in [&with(&request, 0, &[2]), &flipped(&request, 1), &flipped(&request, 64), &theirs] {
        assert_eq!(p.commit(&LEAD, &[1; 48], bad).err(), Some(Abort::Refused));
    }
    assert_eq!(p.commit(&STRANGER, &[1; 48], &request).err(), Some(Abort::Refused));
    assert!(p.commit(&LEAD, &[1; 48], &request).is_ok() && p.commit(&OTHER, &[1; 48], &request).is_ok());
    p.admit(&STRANGER);
    assert_eq!(p.commit(&STRANGER, &[1; 48], &request).unwrap().0.account(), &STRANGER);
}

#[test]
fn c0_values_out_of_range_and_unused_bits_are_refused() {
    for at in ALL {
        let d = &mut Desk::new(at, 3);
        let full = |r: &[u8], from: usize| with(r, from, &[255; 16]);
        // Sixteen bytes of ones hold too large a group in the digits of a sum, and are values in its top bits.
        let (sums, named) = (d.list() + 128 * d.t(), d.named());
        for j in [0, 2] {
            let (mut states, _, r) = commit(d);
            let r = spoiled(d, &r[0], sums, j);
            assert_eq!(at_open(d, states.remove(0), &r), Err(MALFORMED));
        }
        assert!(on(d, commit, at_open, |r| full(r, sums)).is_ok());
        let set = |r: &[u8], at: usize, bit: u8| with(r, at, &[r[at] | bit]);
        assert_eq!(on(d, open, at_refine, |r| set(r, named, 8)), Err(MALFORMED));
        assert_eq!(on(d, refine, at_reveal, |r| set(r, HEAD, 8)), Err(MALFORMED));
        assert_eq!(on(d, refine, at_reveal, |r| full(r, HEAD + 1)), Err(MALFORMED));
    }
}

#[test]
fn c1_the_own_pair_stands_at_the_own_place() {
    for at in ALL {
        let d = &mut Desk::new(at, 4);
        let (list, lied) = (d.list(), Err(Why::Ended(Abort::Coordinator)));
        assert_eq!(on(d, commit, at_open, |r| flipped(r, list)), lied);
        assert_eq!(on(d, commit, at_open, |r| flipped(r, list + 64)), lied);
        let swapped =
            |r: &[u8]| with(&with(r, list, &r[list + 128..list + 256]), list + 128, &r[list..list + 128]);
        assert_eq!(on(d, commit, at_open, swapped), lied);
        // A change in the pair of another party shows only when its seed must open it.
        assert!(on(d, commit, at_open, |r| flipped(r, list + 128)).is_ok());
        // The last signer reads the last place.
        let (mut states, _, r) = commit(d);
        let last = d.t() - 1;
        assert!(open_one(d, last, states.remove(last), &r[last]).is_ok());
        let (mut states, _, r) = commit(d);
        let result = open_one(d, last, states.remove(last), &flipped(&r[last], list + 128 * last));
        assert_eq!(result.map(|x| x.1).map_err(why), lied);
    }
}

#[test]
fn c1_the_set_is_the_approved_one_and_has_t_parties_with_this_one() {
    for at in ALL {
        let d = &mut Desk::new(at, 5);
        let (set, n, own) = (d.set, d.row().parties(), 1u64 << ids(d.set)[0]);
        let last = 1u64 << ids(set)[d.t() - 1];
        let idle = d.row().everyone() & !set;
        let idle = idle & idle.wrapping_neg();
        // One party less, one more, one past N, and a set that lacks this party.
        let mut cases =
            vec![(set, true), (set ^ last, false), (set | 1 << n, false), (set ^ last | 1 << n, false)];
        cases.extend([(set ^ last | 1 << 63, false), (0, false), (set ^ own | 1 << n, false)]);
        if idle != 0 {
            cases.extend([(set | idle, false), (set ^ own | idle, false)]);
        }
        for (named, passes) in cases {
            let (mut states, _, r) = commit(d);
            let r = if d.fixed() { r[0].clone() } else { with(&r[0], HEAD + 64, &named.to_le_bytes()) };
            let x = &mut d.nodes[0];
            let result = states.remove(0).open(&mut x.p, &LEAD, &x.file, named, &r);
            assert_eq!(result.err().map(why), (!passes).then_some(REFUSED));
        }
        // A sound set in the request that is not the approved one, and the other way round.
        if idle != 0 {
            let (sound, list) = (set ^ last | idle, HEAD + 64);
            assert_eq!(on(d, commit, at_open, |r| with(r, list, &sound.to_le_bytes())), Err(REFUSED));
            let (mut states, _, r) = commit(d);
            let x = &mut d.nodes[0];
            let result = states.remove(0).open(&mut x.p, &LEAD, &x.file, sound, &r[0]);
            assert_eq!(result.err().map(why), Some(REFUSED));
        }
        assert!(d.c.begin(set, &[1; 32]).is_ok());
        let one: [u8; 32] = std::array::from_fn(|x| u8::from(x == 31));
        assert!(d.c.begin(set, &[0; 32]).err() == Some(Abort::Refused) && d.c.begin(set, &one).is_ok());
        for bad in [set ^ last, set | 1 << n, set ^ last | 1 << n, 0] {
            assert_eq!(d.c.begin(bad, &[1; 32]).err(), Some(Abort::Refused));
        }
    }
}

#[test]
fn c1_and_c11_the_file_is_the_named_one_under_this_key() {
    let (d, other) = (&mut Desk::new(ALL[0], 6), Desk::sized(ALL[0], 1, 6, (3, 1, 16)));
    assert_eq!(on(d, commit, at_open, |r| flipped(r, HEAD)), Err(REFUSED));
    assert_eq!(on(d, commit, at_open, |r| flipped(r, HEAD + 63)), Err(REFUSED));
    let unit = File::install(d.c.group(), &common::files::unit()).unwrap();
    let theirs = &other.nodes[0].file;
    // The file in hand and the name in the request agree, and the file is of this key or of another.
    for (file, passes) in [(&unit, true), (theirs, false)] {
        let (mut states, _, r) = commit(d);
        let r = with(&r[0], HEAD, file.name());
        let result = states.remove(0).open(&mut d.nodes[0].p, &LEAD, file, d.set, &r);
        assert_eq!(result.err().map(why), (!passes).then_some(REFUSED));
    }
    for file in [&unit, theirs] {
        let (mut states, _, r) = open(d);
        assert_eq!(states[0].file(), d.c.file().name());
        let result = states.remove(0).refine(&d.nodes[0].p, &LEAD, file, &r[0]);
        assert_eq!(result.err().map(why), Some(REFUSED));
    }
    assert!(on(d, open, at_refine, |r| r.to_vec()).is_ok());
}

#[test]
fn c3_and_c7_each_seed_opens_the_digest_of_its_place() {
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 7, (1, 1, 16));
        let swapped = |r: &[u8]| with(&with(r, 121, &r[169..217]), 169, &r[121..169]);
        // The coordinator tests each seed before it relays it, so a signer names no other signer.
        let lied = Err(Why::Ended(Abort::Coordinator));
        for l in [0, 1, d.t() - 1] {
            assert_eq!(on(d, open, at_refine, |r| flipped(r, HEAD + 48 * l)), lied);
            assert_eq!(on(d, reveal, at_sign, |r| flipped(r, HEAD + 48 * l)), lied);
        }
        assert_eq!(on(d, open, at_refine, swapped), lied);
        assert_eq!(on(d, reveal, at_sign, swapped), lied);
    }
}

#[test]
fn a_copied_pair_does_not_open_at_another_place() {
    for at in ALL {
        let d = &mut Desk::new(at, 8);
        let list = d.list();
        for copy in [false, true] {
            let (states, session, requests) = commit(d);
            let mut sent = requests.clone();
            if copy {
                sent[0] = with(&sent[0], list + 128, &requests[0][list..list + 128]);
            }
            let (mut states, replies) = each(d, states, &sent, open_one);
            let r = session.opened(&d.c, &heard(&requests, &replies)).unwrap().1.remove(0);
            let r = if copy { with(&r, 121, &r[73..121]) } else { r };
            let named = Why::Ended(Abort::Coordinator);
            assert_eq!(at_refine(d, states.remove(0), &r).err(), copy.then_some(named));
        }
    }
}

#[test]
fn c4_an_offset_of_high_score_drops_the_attempt() {
    for at in ALL {
        let d = &mut Desk::new(at, 9);
        let (named, mut kept, mut dropped) = (d.named(), 0, 0);
        for _ in 0..3 {
            kept += on(d, open, at_refine, |r| r.to_vec()).unwrap()[ECHO].count_ones();
            let moved = |r: &[u8]| {
                [&r[..named + 1], &r[named + 1..].iter().map(|x| x ^ 1).collect::<Vec<_>>()].concat()
            };
            dropped += on(d, open, at_refine, moved).unwrap()[ECHO].count_ones();
        }
        assert!(kept >= 5 && dropped == 0);
    }
}

#[test]
fn c5_a_live_attempt_was_kept() {
    for at in ALL {
        let d = &mut Desk::new(at, 10);
        let place = d.named();
        for named in [true, false] {
            let (mut states, _, requests) = open_all(d);
            let r = &requests[0];
            let r = if named { r.clone() } else { [&r[..place], &[6], &r[place + 3..]].concat() };
            let (s, reply) = ok(refine_one(d, 0, states.remove(0), &r));
            let len = (reply.len() - ECHO - 1) / reply[ECHO].count_ones() as usize;
            assert_eq!(reply[ECHO] & 1 == 1, named);
            let r = [&[4], &r[1..HEAD], &[1], &reply[ECHO + 1..ECHO + 1 + len], &[0], b"m"].concat();
            assert_eq!(at_reveal(d, s, &r).err(), (!named).then_some(REFUSED));
        }
    }
}

#[test]
fn c6_the_request_holds_the_approved_key_context_and_message() {
    let (d, other) = (&mut Desk::sized(ALL[0], 0, 11, (1, 1, 16)), Desk::sized(ALL[0], 1, 11, (1, 1, 16)));
    assert_eq!(on(d, refine, at_reveal, |r| flipped(r, r.len() - 1)), Err(REFUSED));
    // The same bytes, read as a context with an empty message.
    assert_eq!(on(d, refine, at_reveal, |r| flipped(r, r.len() - 2)), Err(REFUSED));
    // The approved message under another context.
    assert_eq!(on(d, refine, at_reveal, |r| [&r[..r.len() - 2], &[1], b"xm"].concat()), Err(REFUSED));
    // The request ends before the length of the context, or the context passes its end.
    assert_eq!(on(d, refine, at_reveal, |r| r[..r.len() - 2].to_vec()), Err(MALFORMED));
    assert_eq!(on(d, refine, at_reveal, |r| with(r, r.len() - 2, &[2])), Err(MALFORMED));
    assert!(on(d, refine, at_reveal, |r| r.to_vec()).is_ok());
    for (gid, passes) in [(d.gid(), true), (other.gid(), false)] {
        let (mut states, _, r) = refine(d);
        let result = states.remove(0).reveal(&d.nodes[0].p, &LEAD, &gid, b"", b"m", &r[0]);
        assert_eq!(result.err().map(why), (!passes).then_some(REFUSED));
    }
    // A context of 255 bytes passes, and one of 256 meets no request, whose length wraps to 0.
    for len in [255, 256] {
        let (mut states, _, r) = refine(d);
        let (ctx, gid) = (vec![1; len], d.gid());
        let r = [&r[0][..r[0].len() - 2], &[len as u8], &ctx, b"m"].concat();
        let result = states.remove(0).reveal(&d.nodes[0].p, &LEAD, &gid, &ctx, b"m", &r);
        assert_eq!(result.err().map(why), (len > 255).then_some(REFUSED));
    }
    fn approve(d: &mut Desk, s: Refined, r: &[u8]) -> Result<Vec<u8>, Why> {
        s.reveal(&d.nodes[0].p, &LEAD, &d.gid(), b"x", b"m", r).map(|x| x.1).map_err(why)
    }
    for bit in [0, 1, 128] {
        for tail in [[1, b'x' ^ bit, b'm'], [1, b'x', b'm' ^ bit]] {
            let result = on(d, refine, approve, |r| [&r[..r.len() - 2], &tail].concat());
            assert_eq!(result.err(), (bit != 0).then_some(REFUSED));
        }
    }
}

/// A session in which the last signer keeps no attempt but those of the mask.
fn only(d: &mut Desk, mask: u8) -> Step<Refined> {
    loop {
        let (states, session, requests) = open_all(d);
        let (states, mut replies) = each(d, states, &requests, refine_one);
        if replies.iter().all(|r| r[ECHO] == 7) {
            let x = replies.pop().unwrap();
            let len = (x.len() - ECHO - 1) / 3;
            let part = |j: usize| x[ECHO + 1 + len * j..ECHO + 1 + len * (j + 1)].to_vec();
            let parts: Vec<u8> = (0..3).filter(|j| mask >> j & 1 == 1).flat_map(part).collect();
            replies.push([&x[..ECHO], &[mask], &parts].concat());
            let (session, requests) =
                session.refined(&d.c, &replies).unwrap().reveal(&d.c, b"", b"m").unwrap();
            return (states, session, requests);
        }
    }
}
#[test]
fn c8_only_live_attempts_are_flagged_and_only_flagged_ones_answer() {
    for at in ALL {
        let d = &mut Desk::new(at, 12);
        for (list, want) in [(vec![0], Some(REFUSED)), (vec![0, 1], Some(REFUSED)), (vec![1, 2], None)] {
            let s = loop {
                let (states, session, requests) = only(d, 6);
                let (states, replies) = each(d, states, &requests, reveal_one);
                let requests = session.revealed(&d.c, &replies).unwrap().1;
                let (mut states, replies) = each(d, states, &requests, sign_one);
                assert!(replies.iter().all(|r| r[ECHO] & 1 == 0));
                if replies[0][ECHO] == 6 {
                    break states.remove(0);
                }
            };
            let r = ask(&s, &list);
            assert_eq!(at_respond(d, s, &r).err(), want);
        }
    }
}

#[test]
fn c8_a_list_rises_lies_below_k_and_is_not_empty() {
    for at in ALL {
        let d = &mut Desk::new(at, 13);
        let len = if d.fixed() { 608 } else { 640 } * if at.0 % 2 == 1 && at.0 < 205 { 5 } else { 7 };
        for (list, passes) in [
            (vec![2], true),
            (vec![0, 1, 2], true),
            (vec![1, 0], false),
            (vec![1, 1], false),
            (vec![3], false),
            (vec![], false),
            (vec![0, 1, 2, 3], false),
        ] {
            let s = first_flagged(d);
            let r = ask(&s, &list);
            let want = ECHO + usize::from(d.fixed()) + len * list.len();
            assert_eq!(at_respond(d, s, &r).map(|x| x.len()), if passes { Ok(want) } else { Err(MALFORMED) });
        }
    }
}

#[test]
fn c8_an_attempt_answers_once_and_a_state_four_times() {
    let d = &mut Desk::sized(ALL[0], 0, 14, (6, 1, 64));
    for (lists, passes) in [
        (vec![vec![0], vec![0]], false),
        (vec![vec![0], vec![1]], true),
        (vec![vec![0, 1], vec![1, 2]], false),
        (vec![vec![0, 1, 2, 3]], true),
        (vec![vec![0, 1, 2, 3, 4]], false),
        (vec![vec![5], vec![4], vec![3], vec![2]], true),
        (vec![vec![5], vec![4], vec![3], vec![2], vec![1]], false),
        (vec![vec![0, 1, 2], vec![3, 4]], false),
    ] {
        let mut s = first_flagged(d);
        for list in &lists[..lists.len() - 1] {
            let r = ask(&s, list);
            s = ok(respond_one(d, 0, s, &r)).0;
        }
        let (r, before) = (ask(&s, &lists[lists.len() - 1]), d.credit());
        assert_eq!(at_respond(d, s, &r).err(), (!passes).then_some(REFUSED));
        assert!(passes || d.credit() == before);
    }
}

#[test]
fn a_state_needs_the_process_that_made_it() {
    fn moved<S>(d: &mut Desk, before: fn(&mut Desk) -> Step<S>, step: Run<S>) {
        // The same process, another name, another machine, and a process with these names that lacks the account.
        for case in 0..4 {
            let (mut states, _, requests) = before(d);
            let i = ids(d.set)[0];
            let twin = match case {
                0 => None,
                1 => Some(d.process(i, i as u8, 99, DATE)),
                2 => Some(d.process(i, 99, 1, DATE)),
                _ => {
                    let mut p = rime_earned::Process::new(&[i as u8; 32], &[1; 32]);
                    assert!(p.take_up(d.signer(i), DATE));
                    Some(p)
                }
            };
            let own = twin.map(|p| std::mem::replace(&mut d.nodes[0].p, p));
            let result = step(d, states.remove(0), &requests[0]);
            assert!(result.is_ok() == (case == 0) && (case == 0 || d.credit() == 0));
            assert!(matches!(result, Ok(_) | Err(REFUSED) | Err(Why::Wait(_))));
            own.into_iter().for_each(|p| d.nodes[0].p = p);
        }
    }
    let d = &mut Desk::sized(ALL[0], 0, 15, (2, 1, 16));
    moved(d, commit, at_open);
    moved(d, open, at_refine);
    moved(d, refine, at_reveal);
    moved(d, reveal, at_sign);
    moved(d, asked, at_respond);
    // A process that holds another key alone ends the state of this one.
    let other = Desk::sized(ALL[0], 1, 15, (2, 1, 16));
    let (mut states, _, requests) = asked(d);
    let mut p = other.process(0, 0, 1, DATE);
    assert_eq!(states.remove(0).respond(&mut p, &LEAD, &requests[0]).err().map(why), Some(REFUSED));
}

#[test]
fn heads_show_what_a_host_must_read() {
    for at in ALL {
        let d = &mut Desk::new(at, 16);
        let (row, list) = (d.row(), d.list());
        assert_eq!(head(&d.c.begin(d.set, &[1; 32]).unwrap().1[0]), Some((1, d.gid())));
        let (states, session, requests) = commit(d);
        let r = &requests[1];
        assert_eq!(head(r), Some((2, *states[1].handle())));
        assert!(session.handle(1) == Some(*states[1].handle()) && session.handle(d.t()).is_none());
        for step in 0..=255 {
            assert_eq!(head(&with(r, 0, &[step])).is_some(), (1..=6).contains(&step));
        }
        assert!(head(&r[..HEAD]).is_some() && head(&r[..HEAD - 1]).is_none());
        assert_eq!(file_named(&r[..HEAD + 64]), Some(*d.c.file().name()));
        assert!(file_named(&r[..HEAD + 63]).is_none() && file_named(&with(r, 0, &[3])).is_none());
        assert_eq!(set_named(&row, &r[..list]), Some(d.set));
        assert!(set_named(&row, &r[..list - 1]).is_none() && set_named(&row, &with(r, 0, &[3])).is_none());
        let (states, _, requests) = refine(d);
        let r = &requests[0];
        assert_eq!(states[0].signers(), d.set);
        assert_eq!(message_named(&row, r), Some((Vec::new(), b"m".to_vec())));
        let long = [&r[..r.len() - 2], &[2, 7, 8, 9]].concat();
        assert_eq!(message_named(&row, &long), Some((vec![7, 8], vec![9])));
        assert_eq!(message_named(&row, &long[..long.len() - 1]), Some((vec![7, 8], Vec::new())));
        for cut in [long.len() - 2, long.len() - 4, HEAD, 0] {
            assert_eq!(message_named(&row, &long[..cut]), None);
        }
        assert_eq!(message_named(&row, &with(r, 0, &[5])), None);
    }
}

type Change<'a> = &'a dyn Fn(&mut Vec<Vec<u8>>);
/// The coordinator's verdict on replies that are true, empty, cut, swapped, late or false behind a true echo.
fn mixed(
    d: &mut Desk,
    step: fn(&mut Desk) -> (Session, Vec<Vec<u8>>),
    take: fn(&Desk, Session, &[Vec<u8>]) -> Option<Abort>,
) {
    let (old, second) = (step(d).1, Some(Abort::Party(d.party(1))));
    let cases: [(Change, _); 10] = [
        (&|_| (), None),
        (&|r| r[1].clear(), Some(Abort::Nobody)),
        (&|r| r[1].truncate(ECHO - 1), Some(Abort::Stale)),
        (&|r| r[2][ECHO - 1] ^= 1, Some(Abort::Stale)),
        (&|r| r.swap(0, 2), Some(Abort::Stale)),
        (&|r| r[1] = old[1].clone(), Some(Abort::Stale)),
        (&|r| r[1].push(0), second),
        (&|r| r[1..].iter_mut().for_each(|x| x.push(0)), second),
        (&|r| r[1].truncate(ECHO), second),
        (&|r| drop(r.pop()), Some(Abort::Refused)),
    ];
    for (change, want) in cases {
        let (session, mut replies) = step(d);
        change(&mut replies);
        let answers = (0..replies.len()).all(|l| session.answers(l, &replies[l]));
        assert_eq!(answers, !matches!(want, Some(Abort::Stale | Abort::Nobody)));
        assert!(!session.answers(d.t(), &replies[0]));
        assert_eq!(take(d, session, &replies), want);
    }
}
fn replies_name_nobody(at: (u8, u64)) {
    let d = &mut Desk::sized(at, 0, 17, (1, 1, 16));
    let committed = |d: &mut Desk| {
        let (_, session, replies) = commits(d);
        (session, replies)
    };
    mixed(d, committed, |d, s, r| s.committed(&d.c, r).err());
    let opened = |d: &mut Desk| {
        let (states, session, r) = commit(d);
        (session, each(d, states, &r, open_one).1)
    };
    mixed(d, opened, |d, s, r| s.opened(&d.c, r).err());
    let refined = |d: &mut Desk| {
        let (states, session, r) = open(d);
        (session, each(d, states, &r, refine_one).1)
    };
    mixed(d, refined, |d, s, r| s.refined(&d.c, r).err());
    let revealed = |d: &mut Desk| {
        let (states, session, r) = refine(d);
        (session, each(d, states, &r, reveal_one).1)
    };
    mixed(d, revealed, |d, s, r| s.revealed(&d.c, r).err());
    let signed = |d: &mut Desk| {
        let (states, session, r) = reveal(d);
        (session, each(d, states, &r, sign_one).1)
    };
    mixed(d, signed, |d, s, r| s.flagged(&d.c, r).err());
    let responded = |d: &mut Desk| {
        let (states, session, r) = wanted(d);
        (session, each(d, states, &r, respond_one).1)
    };
    mixed(d, responded, |d, s, r| s.responded(&d.c, r).err());
}
#[test]
fn a_reply_to_another_request_names_nobody() {
    replies_name_nobody(ALL[1]);
}
#[test]
fn a_reply_to_another_request_names_nobody_under_masks() {
    MASKED.iter().rev().take(1).for_each(|&at| replies_name_nobody(at));
}

#[test]
fn requests_differ_by_session_place_and_round() {
    let d = &mut Desk::new(ALL[0], 18);
    let (_, _, bodies) = commits(d);
    // Two sessions that take equal values still ask under other cues, so their echoes differ.
    let opens = |seed: u8| {
        let (session, first) = d.c.begin(d.set, &[seed; 32]).unwrap();
        let replies = heard(&first, &bodies);
        [first, session.committed(&d.c, &replies).unwrap().1].concat()
    };
    let (a, b) = (opens(1), opens(2));
    let mut cues: Vec<_> = a.iter().chain(&b).map(|r| r[65..HEAD].to_vec()).collect();
    cues.sort();
    cues.dedup();
    assert!(cues.len() == 12 && a[3][HEAD..] == b[3][HEAD..] && opens(1) == a);
}

#[test]
fn the_coordinator_names_values_that_do_not_decode_and_bits_out_of_play() {
    for at in ALL {
        let d = &mut Desk::new(at, 19);
        let second = Some(Abort::Party(d.party(1)));
        let (_, session, mut replies) = commits(d);
        replies[1] = spoiled(d, &replies[1], ECHO + 128, 2);
        assert_eq!(session.committed(&d.c, &replies).err(), second);
        // A seed that does not open its digest.
        let (states, session, r) = commit(d);
        let mut replies = each(d, states, &r, open_one).1;
        replies[1][ECHO] ^= 1;
        assert_eq!(session.opened(&d.c, &replies).err(), second);
        let (states, session, r) = refine(d);
        let mut replies = each(d, states, &r, reveal_one).1;
        replies[1][ECHO] ^= 1;
        assert_eq!(session.revealed(&d.c, &replies).err(), second);
        // Refinements out of range, an unused keep bit, and a flag on an attempt that is not live.
        for case in 0..3 {
            let (states, session, r) = open_all(d);
            let mut replies = each(d, states, &r, refine_one).1;
            match case {
                0 => (),
                1 => replies[1] = with(&replies[1], ECHO + 1, &[255; 16]),
                _ => replies[1][ECHO] |= 8,
            }
            assert_eq!(session.refined(&d.c, &replies).err(), if case == 0 { None } else { second });
        }
        for bit in [2, 1, 8] {
            let (states, session, r) = only(d, 6);
            let replies = each(d, states, &r, reveal_one).1;
            let (session, r) = session.revealed(&d.c, &replies).unwrap();
            let mut flags = echoed(&r, &[0]);
            flags[1][ECHO] = bit;
            assert_eq!(session.flagged(&d.c, &flags).err(), if bit == 2 { None } else { second });
        }
    }
}

#[test]
fn the_coordinator_names_a_keep_bit_on_an_attempt_with_no_offset() {
    let d = &mut Desk::sized(ALL[0], 0, 20, (8, 1, 16));
    let named = d.named();
    let (states, session, r) = loop {
        let step = open(d);
        if step.2[0][named] != 255 {
            break step;
        }
    };
    let bit = !r[0][named] & (!r[0][named]).wrapping_neg();
    let mut replies = each(d, states, &r, refine_one).1;
    let (len, x) = ((replies[1].len() - ECHO - 1) / replies[1][ECHO].count_ones() as usize, &replies[1]);
    replies[1] = [&x[..ECHO], &[x[ECHO] | bit], &x[ECHO + 1..ECHO + 1 + len], &x[ECHO + 1..]].concat();
    assert_eq!(session.refined(&d.c, &replies).err(), Some(Abort::Party(2)));
}

#[test]
fn the_coordinator_takes_its_calls_in_turn_under_its_own_key() {
    let (d, other) = (&mut Desk::new(ALL[0], 21), Desk::sized(ALL[0], 1, 21, (3, 1, 16)));
    let commits = commits(d).2;
    let (c, seed, refused) = (&d.c, d.seeds.get("session", 0, d.sessions), Some(Abort::Refused));
    let begun = || c.begin(d.set, &seed).unwrap().0;
    assert!(begun().handle(0).is_none() && begun().signers() == [1, 2, 3]);
    assert_eq!(begun().committed(c, &[&commits[..], &commits[..1]].concat()).err(), refused);
    assert_eq!(begun().committed(&other.c, &commits).err(), refused);
    assert_eq!(begun().opened(c, &commits).err(), refused);
    let session = || begun().committed(c, &commits).unwrap().0;
    assert_eq!(session().committed(c, &commits).err(), refused);
    assert_eq!(session().refined(c, &vec![vec![0]; 3]).err(), refused);
    assert_eq!(session().reveal(c, b"", b"m").err(), refused);
    assert_eq!(session().revealed(c, &vec![vec![0; 48]; 3]).err(), refused);
    assert_eq!(session().flagged(c, &vec![vec![0]; 3]).err(), refused);
    assert_eq!(session().responded(c, &[]).err(), refused);
    assert_eq!(session().again(c).err(), refused);
    // It asks only after the flags, not while it waits for responses, and again only after a wait.
    assert!(reveal(d).1.ask(&d.c).is_none());
    assert!(wanted(d).1.ask(&d.c).is_none());
    assert_eq!(wanted(d).1.again(&d.c).err(), refused);
    assert_eq!(flagged(d).1.responded(&d.c, &[]).err(), refused);
    let (states, session, r) = wanted(d);
    let replies = each(d, states, &r, respond_one).1;
    assert_eq!(session.responded(&other.c, &replies).err(), refused);
    for len in [255, 256] {
        let (_, session, requests) = open(d);
        let session = session.refined(&d.c, &echoed(&requests, &[0])).unwrap();
        assert_eq!(session.reveal(&d.c, &vec![0; len], b"m").err(), if len > 255 { refused } else { None });
    }
    let file = File::install(other.c.group(), &common::files::stored()).unwrap();
    assert_eq!(rime_earned::Coordinator::new(d.keys.group(), file).err(), refused);
}

#[test]
fn the_coordinator_asks_for_each_attempt_once_and_four_times_in_all() {
    let d = &mut Desk::sized(ALL[0], 0, 22, (6, 1, 64));
    let (mut states, mut session, _) = flagged(d);
    let (mut asked, mut first) = (Vec::new(), Vec::new());
    while let Some((asking, r)) = session.ask(&d.c) {
        asked.push(r[0][HEAD]);
        let replies;
        (states, replies) = each(d, states, &r, respond_one);
        // A stored response to an earlier request is not taken for this one.
        assert!(first.is_empty() || !asking.answers(0, &first));
        first = replies[0].clone();
        let unfit: Vec<_> = replies.iter().map(|x| [&x[..ECHO], &[0]].concat()).collect();
        let answer;
        (session, answer) = asking.responded(&d.c, &unfit).unwrap();
        assert_eq!(answer, Answer::Failed);
    }
    assert!(asked.len() == 4 && asked.windows(2).all(|x| x[0] < x[1]));
}

#[test]
fn a_response_in_the_clear_has_one_form_and_lies_near_its_point() {
    for at in [ALL[0], ALL[1]] {
        let d = &mut Desk::sized(at, 0, 23, (1, 1, 16));
        for (byte, whole, named) in [
            (1, true, false),
            (0, false, false),
            (0, true, true),
            (3, true, true),
            (1, false, true),
            (2, false, true),
        ] {
            let (states, session, r) = wanted(d);
            let mut replies = each(d, states, &r, respond_one).1;
            replies[1][ECHO] = byte;
            replies[1].truncate(if whole { usize::MAX } else { ECHO + 1 });
            assert_eq!(session.responded(&d.c, &replies).err(), named.then_some(Abort::Party(2)));
        }
        for places in [&[0][..], &[2], &[1, 2]] {
            let (states, session, r) = wanted(d);
            let mut replies = each(d, states, &r, respond_one).1;
            let last = replies[0].len() - 3;
            places.iter().for_each(|&l| replies[l][last - 19 * l] ^= 1);
            assert_eq!(session.responded(&d.c, &replies).err(), Some(Abort::Party(places[0] as u16 + 1)));
        }
        // The response is the nonce plus the shifted key part, and the echo reads the pick.
        let s = first_flagged(d);
        let (r, z, x) = (ask(&s, &[0]), plays::unmasked(&s, 0), plays::picked(&s, &[0]));
        let reply = at_respond(d, s, &r).unwrap();
        assert_eq!(reply[..ECHO], h("echo", &[&r, &x])[..ECHO]);
        let sent = (0..z.len() / 256).flat_map(|l| mldsa::encode::unpack(&reply, ECHO + 1 + 608 * l, 19));
        assert!(sent.zip(z).all(|(a, b)| i64::from(a) - (1 << 18) == b));
    }
}

#[test]
fn a_pair_of_another_key_does_not_open() {
    let size = (1, 1, 16);
    let (d, other) = (&mut Desk::sized(ALL[0], 0, 24, size), &mut Desk::sized(ALL[0], 1, 24, size));
    let (list, second) = (d.list(), Why::Ended(Abort::Coordinator));
    for (theirs, half) in [(false, 0), (true, 0), (true, 1)] {
        // The second party replays a digest with its seed, from a session of this key or of another.
        let from = if theirs { &mut *other } else { &mut *d };
        let (states, session, old) = commit(from);
        let (states, replies) = each(from, states, &old, open_one);
        let (session, r) = session.opened(&from.c, &replies).unwrap();
        let (states, kept) = each(from, states, &r, refine_one);
        let r = session.refined(&from.c, &kept).unwrap().reveal(&from.c, b"", b"m").unwrap().1;
        let seeds = [replies[1][ECHO..].to_vec(), each(from, states, &r, reveal_one).1[1][ECHO..].to_vec()];
        let (states, session, requests) = commit(d);
        let (mut sent, at) = (requests.clone(), list + 128 + 64 * half);
        sent[0] = with(&sent[0], at, &old[0][at..at + 64]);
        let (mut states, replies) = each(d, states, &sent, open_one);
        let (session, r) = session.opened(&d.c, &heard(&requests, &replies)).unwrap();
        if half == 0 {
            let result = at_refine(d, states.remove(0), &with(&r[0], HEAD + 48, &seeds[0]));
            assert_eq!(result.err(), theirs.then(|| second.clone()));
            continue;
        }
        let (states, _) = each(d, states, &r, refine_one);
        let (session, r) = session.refined(&d.c, &echoed(&r, &[0])).unwrap().reveal(&d.c, b"", b"m").unwrap();
        let (mut states, replies) = each(d, states, &r, reveal_one);
        let r = session.revealed(&d.c, &replies).unwrap().1;
        assert_eq!(at_sign(d, states.remove(0), &with(&r[0], HEAD + 48, &seeds[1])), Err(second.clone()));
    }
}

/// The flags of the first signer in some sessions of eight attempts.
fn flags(d: &mut Desk, sessions: usize) -> Vec<u8> {
    let one = |_| {
        let (states, session, r) = open(d);
        let (states, replies) = each(d, states, &r, refine_one);
        let (session, r) = session.refined(&d.c, &replies).unwrap().reveal(&d.c, b"", b"m").unwrap();
        let (mut states, replies) = each(d, states, &r, reveal_one);
        let r = session.revealed(&d.c, &replies).unwrap().1;
        at_sign(d, states.remove(0), &r[0]).unwrap()[ECHO]
    };
    (0..sessions).map(one).collect()
}
#[test]
fn a_flag_needs_admission_and_a_coin_of_its_own() {
    for at in [ALL[0], ALL[3]] {
        let d = &mut Desk::sized(at, 0, 25, (8, 1, 16));
        let ones = |x: &[u8]| x.iter().map(|b| b.count_ones()).sum::<u32>();
        assert!(ones(&flags(d, 2)) >= 10);
        d.change_first(plays::admit_none);
        assert_eq!(ones(&flags(d, 2)), 0);
        d.change_first(|g| plays::set_lm(g, 60 << 16));
        assert_eq!(ones(&flags(d, 2)), 0);
        // At M = 2 about half of the attempts pass, each on its own coin.
        d.change_first(|g| plays::set_lm(g, 45_426));
        let half = flags(d, 8);
        assert!(
            (18..=40).contains(&ones(&half))
                && half.iter().filter(|x| (2..6).contains(&x.count_ones())).count() >= 5
        );
    }
}

#[test]
fn the_coordinator_asks_for_admitted_attempts_and_names_offsets_that_centre() {
    let d = &mut Desk::new(ALL[0], 26);
    let changed = |d: &Desk, strict: bool, file: &[u8]| {
        let mut g = d.keys.group();
        plays::resize(&mut g, 3, 1, 16);
        if strict {
            plays::admit_none(&mut g);
        }
        let file = File::install(&g, file).unwrap();
        Box::new(rime_earned::Coordinator::new(g, file).unwrap())
    };
    for strict in [false, true] {
        let session = flagged(d).1;
        assert_eq!(session.ask(&changed(d, strict, &common::files::stored())).is_none(), strict);
    }
    // Under a file that centres nothing an honest coordinator names no offset.
    assert!(open(d).1.in_play() > 0);
    let unit = common::files::unit();
    d.c = changed(d, false, &unit);
    (0..3).for_each(|l| d.nodes[l].file = File::install(d.c.group(), &unit).unwrap());
    assert_eq!((0..3).map(|_| open(d).1.in_play()).sum::<usize>(), 0);
}

#[test]
fn a_failed_refinement_drops_the_attempt() {
    let d = &mut Desk::new(ALL[0], 27);
    assert!(on(d, open_all, at_refine, |r| r.to_vec()).unwrap()[ECHO] > 0);
    d.change_first(plays::fail_fine);
    assert_eq!(on(d, open_all, at_refine, |r| r.to_vec()).unwrap()[ECHO..], [0]);
}

#[test]
fn a_state_needs_its_party_and_date_at_equal_names() {
    fn moved<S>(d: &mut Desk, before: fn(&mut Desk) -> Step<S>, step: Run<S>) {
        let (i, next) = (ids(d.set)[0], ids(d.set)[1]);
        for (party, date) in [(i, DATE), (next, DATE), (i, DATE + 1), (i, DATE + (1 << 56))] {
            let (mut states, _, r) = before(d);
            let twin = d.process(party, i as u8, 1, date);
            let own = std::mem::replace(&mut d.nodes[0].p, twin);
            let result = step(d, states.remove(0), &r[0]);
            assert_eq!(result.err(), (party != i || date != DATE).then_some(REFUSED));
            d.nodes[0].p = own;
        }
    }
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 28, (1, 0, 16));
        moved(d, commit, at_open);
        moved(d, reveal, at_sign);
        moved(d, wanted, at_respond);
    }
}
