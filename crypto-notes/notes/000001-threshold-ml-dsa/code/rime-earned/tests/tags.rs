//! Tags, masks and rests, for keys that any set may use.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::{Abort, Answer, File, Kind, Opened, Parties, Stop, plays};

const PRIME: i64 = (1 << 20) - 3;

/// What the first signer alone is told otherwise.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Split {
    Nothing,
    File,
    Sums,
    Pair,
    Named,
    Index,
    Live,
    Refined,
    Message,
}
/// A session in which the first signer gets one other value. It gives the verdicts of the first two signers at Sign.
fn split(d: &mut Desk, what: Split) -> [Option<Why>; 2] {
    let (list, named, stored) = (d.list(), d.named(), common::files::stored());
    let (states, session, requests) = commit(d);
    let (mut sent, mut seeds) = (requests.clone(), None);
    match what {
        // A file that differs in one bit of its table Y, which moves nearly every offset.
        Split::File => {
            d.nodes[0].file = File::install(d.c.group(), &flipped(&stored, 300_000)).unwrap();
            sent[0] = with(&sent[0], HEAD, d.nodes[0].file.name());
        }
        Split::Sums => sent[0] = flipped(&sent[0], list + 128 * d.t()),
        // The last signer cheats with a second commitment, which it opens toward the first alone.
        Split::Pair => {
            let (mut twin, session, replies) = commits(d);
            let (last, r) = (d.t() - 1, session.committed(&d.c, &replies).unwrap());
            sent[0] = with(&sent[0], list + 128 * last, &replies[last][ECHO..ECHO + 128]);
            let (s, low) = ok(open_one(d, last, twin.remove(last), &r.1[last]));
            let others = each(d, twin, &r.1, open_one).1;
            let (session, r) = r.0.opened(&d.c, &[others, vec![low.clone()]].concat()).unwrap();
            let s = ok(refine_one(d, last, s, &r[last])).0;
            let r = session.refined(&d.c, &echoed(&r, &[0])).unwrap().reveal(&d.c, b"", b"m").unwrap().1;
            let high = ok(reveal_one(d, last, s, &r[last])).1;
            seeds = Some((HEAD + 48 * last, low[ECHO..].to_vec(), high[ECHO..ECHO + 48].to_vec()));
        }
        _ => (),
    }
    let (states, replies) = each(d, states, &sent, open_one);
    let (session, requests) = session.opened(&d.c, &heard(&requests, &replies)).unwrap();
    if session.in_play() == 0 {
        d.nodes[0].file = File::install(d.c.group(), &stored).unwrap();
        return split(d, what);
    }
    let mut sent = requests.clone();
    match (what, &seeds) {
        (Split::Named, _) => sent[0] = [&sent[0][..named], &[0]].concat(),
        (Split::Index, _) => sent[0] = flipped(&sent[0], named + 1),
        (_, Some(x)) => sent[0] = with(&sent[0], x.0, &x.1),
        _ => (),
    }
    let (states, mut replies) = each(d, states, &sent, refine_one);
    // No attempt is live unless all values so far agree, so that (C5) passes.
    if !matches!(what, Split::Nothing | Split::Live | Split::Refined | Split::Message) {
        replies[0] = [&replies[0][..ECHO], &[0]].concat();
    }
    let session = session.refined(&d.c, &heard(&requests, &replies)).unwrap();
    if session.in_play() == 0 && matches!(what, Split::Live | Split::Refined) {
        return split(d, what);
    }
    let (session, requests) = session.reveal(&d.c, b"", b"m").unwrap();
    let (mut sent, mut message) = (requests.clone(), b"m");
    match what {
        Split::Live => sent[0] = [&sent[0][..HEAD], &[0, 0], b"m"].concat(),
        Split::Refined => sent[0] = with(&sent[0], HEAD + 1, &[0; 16]),
        Split::Message => {
            message = b"n";
            sent[0] = with(&sent[0], sent[0].len() - 1, message);
        }
        _ => (),
    }
    let mut states = states.into_iter();
    let (s, gid) = (states.next().unwrap(), d.gid());
    let mut done = vec![ok(s.reveal(&d.nodes[0].p, &LEAD, &gid, b"", message, &sent[0]))];
    done.extend(states.enumerate().map(|(l, s)| ok(reveal_one(d, l + 1, s, &sent[l + 1]))));
    let (mut states, replies): (Vec<_>, Vec<_>) = done.into_iter().unzip();
    let mut sent = session.revealed(&d.c, &heard(&requests, &replies)).unwrap().1;
    if let Some(x) = &seeds {
        sent[0] = with(&sent[0], x.0, &x.2);
    }
    d.nodes[0].file = File::install(d.c.group(), &stored).unwrap();
    let second = sign_one(d, 1, states.remove(1), &sent[1]).err().map(why);
    [sign_one(d, 0, states.remove(0), &sent[0]).err().map(why), second]
}
#[test]
fn c9_signers_with_other_views_set_no_flag() {
    use Split::*;
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 1, (1, 1, 16));
        for what in [Nothing, File, Sums, Pair, Named, Index, Live, Refined, Message] {
            let want = (what != Nothing).then_some(NOBODY);
            assert_eq!(split(d, what), [want.clone(), want], "{what:?}");
        }
    }
}

#[test]
fn c9_a_tag_names_sender_receiver_and_session() {
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 2, (1, 1, 16));
        let (tags, last) = (d.named(), d.named() + 32 * (d.t() - 2));
        assert!(on(d, reveal, at_sign, |r| r.to_vec()).is_ok());
        for place in [tags, tags + 31, last, last + 31] {
            assert_eq!(on(d, reveal, at_sign, |r| flipped(r, place)), Err(NOBODY));
        }
        let swapped = |r: &[u8]| with(&with(r, tags, &r[last..last + 32]), last, &r[tags..tags + 32]);
        assert_eq!(on(d, reveal, at_sign, swapped), Err(NOBODY));
        let old = reveal(d).2.remove(0);
        assert_eq!(on(d, reveal, at_sign, |r| with(r, tags, &old[tags..])), Err(NOBODY));
        // The own tag to the second signer comes back as the tag from it.
        let (mut states, _, r) = reveal(d);
        let mirrored = with(&r[0], tags, &r[1][tags..tags + 32]);
        assert_eq!(at_sign(d, states.remove(0), &mirrored), Err(NOBODY));
    }
}

/// The values of response number a in a reply.
fn values(reply: &[u8], a: usize, count: usize) -> Vec<i64> {
    let poly = |l: usize| mldsa::encode::unpack(reply, ECHO + 640 * (count / 256 * a + l), 20);
    (0..count / 256).flat_map(poly).map(i64::from).collect()
}
#[test]
fn masks_hide_each_response_differ_by_attempt_and_session_and_cancel_in_the_sum() {
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 3, (2, 1, 16));
        let modulus = if d.row().kind() == Kind::Groups { PRIME } else { 1 << 20 };
        let mut masks = Vec::new();
        for _ in 0..2 {
            let (states, _, r) = asked(d);
            let clear: Vec<_> =
                states.iter().map(|s| [plays::unmasked(s, 0), plays::unmasked(s, 1)]).collect();
            let echoes: Vec<_> = states.iter().map(|s| plays::picked(s, &[0, 1])).collect();
            let replies = each(d, states, &r, respond_one).1;
            for a in 0..2 {
                let count = clear[0][a].len();
                let mask = |l: usize| -> Vec<i64> {
                    let sent = values(&replies[l], a, count);
                    assert!(sent.iter().all(|&x| x < modulus));
                    sent.iter().zip(&clear[l][a]).map(|(x, y)| (x - y).rem_euclid(modulus)).collect()
                };
                let all: Vec<_> = (0..d.t()).map(mask).collect();
                assert!((0..count).all(|p| all.iter().map(|m| m[p]).sum::<i64>() % modulus == 0));
                masks.extend(all);
            }
            (0..d.t()).for_each(|l| assert_eq!(replies[l][..ECHO], h("echo", &[&r[l], &echoes[l]])[..ECHO]));
        }
        // Each mask is wide on each polynomial, and so is each difference of two.
        let wide = |m: &[i64]| m.chunks(256).all(|p| p.iter().filter(|&&x| x > 1 << 19).count() > 80);
        assert!(masks.iter().all(|m| wide(m)));
        for (a, x) in masks.iter().enumerate() {
            let apart =
                |y: &Vec<i64>| x.iter().zip(y).map(|(x, y)| (x - y).rem_euclid(modulus)).collect::<Vec<_>>();
            assert!(masks[..a].iter().all(|y| wide(&apart(y))));
        }
    }
}

#[test]
fn a_false_masked_response_names_nobody_and_one_out_of_range_names_its_sender() {
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 4, (1, 1, 16));
        let (groups, mut signed) = (d.row().kind() == Kind::Groups, 0);
        // The values p' - 1, p' and 2^20 - 1 at the last place, and a true response.
        for top in [Some(0xffffc_u32), Some(0xffffd), Some(0xfffff), None, None, None] {
            let (states, session, r) = wanted(d);
            let mut replies = each(d, states, &r, respond_one).1;
            let len = replies[1].len();
            if let Some(x) = top {
                let low = replies[1][len - 3] & 15 | (x << 4) as u8;
                replies[1] = with(&replies[1], len - 3, &[low, (x >> 4) as u8, (x >> 12) as u8]);
            }
            match session.responded(&d.c, &replies).map(|x| x.1) {
                Ok(Answer::Signed(sig)) => {
                    harness::stock::assert_verifies(d.c.group().public_key(), b"", b"m", &sig);
                    assert!(top.is_none());
                    signed += 1;
                }
                Ok(_) => assert!(!groups || top.is_none_or(|x| x < 0xffffd)),
                Err(e) => assert!(groups && top >= Some(0xffffd) && e == Abort::Party(d.party(1))),
            }
        }
        assert!(signed > 0);
        for longer in [true, false] {
            let (states, session, r) = wanted(d);
            let mut replies = each(d, states, &r, respond_one).1;
            let len = replies[1].len();
            replies[1].resize(if longer { len + 1 } else { len - 1 }, 0);
            assert_eq!(session.responded(&d.c, &replies).err(), Some(Abort::Party(d.party(1))));
        }
    }
}

#[test]
fn a_short_mask_sends_nothing_and_takes_nothing_off() {
    for at in MASKED.into_iter().filter(|at| at.0 >= 205) {
        for cut in [false, true] {
            let d = &mut Desk::sized(at, 0, 5, (2, 1, 16));
            if cut {
                d.change_first(plays::cut_masks);
            }
            let (mut states, _, r) = asked(d);
            let before = d.credit();
            assert_eq!(at_respond(d, states.remove(0), &r[0]).err(), cut.then_some(NOBODY));
            assert_eq!(d.credit(), if cut { before } else { before - 2 });
        }
        // One short mask among the six of each of two responses.
        for n in [0, 3, 5, 6, 11, 12] {
            let d = &mut Desk::sized(at, 0, 5, (2, 1, 16));
            let (mut states, _, r) = asked(d);
            rime_earned::hooks::fail_draw(n);
            assert_eq!(at_respond(d, states.remove(0), &r[0]).err(), (n < 12).then_some(NOBODY), "{n}");
            rime_earned::hooks::fail_draw(u64::MAX);
        }
    }
}

/// Commit and Open of the first signer alone, on a set that holds it, with a list and sums that are made up.
fn alone(d: &mut Desk, set: Parties) -> Result<Opened, Why> {
    let r = d.c.begin(d.set, &[1; 32]).unwrap().1.remove(0);
    let (place, t) = (ids(set).iter().position(|&i| i == ids(d.set)[0]).unwrap(), d.t());
    let x = &mut d.nodes[0];
    let (s, reply) = x.p.commit(&LEAD, &[1; 48], &r).unwrap();
    let list = with(&vec![0; 128 * t], 128 * place, &reply[ECHO..ECHO + 128]);
    let r = [&[2], &s.handle()[..], &[0; 8], x.file.name(), &set.to_le_bytes(), &list, &reply[ECHO + 128..]]
        .concat();
    s.open(&mut x.p, &LEAD, &x.file, set, &r).map(|x| x.0).map_err(why)
}
#[test]
fn a_rest_is_kept_under_its_set() {
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 6, (1, 1, 16));
        let (t, own) = (d.t() as u32, ids(d.set)[0]);
        let sets: Vec<Parties> =
            (0..=d.row().everyone()).filter(|s| s.count_ones() == t && s >> own & 1 == 1).collect();
        // At 7 of 10 there are more sets than a process keeps.
        let rests: Vec<_> = sets.iter().map(|&s| plays::rest(&alone(d, s).unwrap())).collect();
        for a in (0..sets.len()).rev().step_by(7).chain(0..sets.len()) {
            assert_eq!(plays::rest(&alone(d, sets[a]).unwrap()), rests[a]);
        }
        let mut sorted = rests.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), sets.len());
        d.restart(0);
        for a in [sets.len() - 1, 0] {
            assert_eq!(plays::rest(&alone(d, sets[a]).unwrap()), rests[a]);
        }
    }
}

#[test]
fn sign_and_respond_read_the_set_that_open_kept() {
    for at in MASKED {
        let d = &mut Desk::sized(at, 0, 7, (2, 1, 16));
        let idle = d.row().everyone() & !d.set;
        let other = d.set ^ 1 << ids(d.set)[1] | idle & idle.wrapping_neg();
        let mut signed = 0;
        while signed < 2 {
            let (states, session, r) = reveal(d);
            // A later session names another set before this one goes on.
            alone(d, other).unwrap();
            let (states, replies) = each(d, states, &r, sign_one);
            alone(d, other).unwrap();
            let Some((session, r)) = session.flagged(&d.c, &replies).unwrap().ask(&d.c) else { continue };
            let step = |(l, s)| match respond_one(d, l, s, &r[l]) {
                Err(Stop::Wait(..)) => panic!("the credit is full"),
                done => ok(done).1,
            };
            let replies: Vec<_> = states.into_iter().enumerate().map(step).collect();
            signed += usize::from(matches!(session.responded(&d.c, &replies).unwrap().1, Answer::Signed(_)));
        }
    }
}

#[test]
fn e2_a_rest_out_of_range_ends_open_before_the_rise() {
    for at in [MASKED[1], MASKED[2]] {
        for part in [None, Some(0), Some(1)] {
            let d = &mut Desk::new(at, 8);
            d.change_first(|g| part.into_iter().for_each(|x| plays::narrow(g, x)));
            // A refused rest is not kept, so the second try fails too.
            for count in 1..3 {
                assert_eq!(
                    on(d, commit, at_open, |r| r.to_vec()).err(),
                    part.map(|_| Why::Ended(Abort::Fault))
                );
                assert_eq!(d.credit(), if part.is_some() { 0 } else { 3 * count });
            }
        }
    }
}
