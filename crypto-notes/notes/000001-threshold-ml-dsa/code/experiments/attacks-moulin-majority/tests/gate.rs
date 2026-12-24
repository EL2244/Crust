//! The gate of a resharing (specification, section 11, Admit and steps 3 and 4). All three new parties are cheaters.
//! The holders that approve the move and the corrupt holders number fewer than T, but in the lines on an agreed move.
//! The coordinator has no key of an honest holder that did not approve, so it fills this place with copies of another
//! dealer's messages. It reads the terms of round 4, and takes off the masks and each pad whose key a cheater holds.
//! variants/gate-*.toml drop the test of the echo dealt, the pad, both, or the least number of dealers.
use attacks_moulin_majority::algebra::{plus, values};
use attacks_moulin_majority::desk::{Session, keyed, open, wrap};
use attacks_moulin_majority::play;
use attacks_moulin_majority::world::{World, life};
use moulin_core::field::Fp;
use moulin_core::fips::LEN_L;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{KEY, SHARE};
use moulin_majority::coordinator::{Keying, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::group::{position, span};
use moulin_majority::reshare::Reshare;
use moulin_majority::suite::{RESHARE_D, RESHARE_DQ, VIEW_STREAM};
use moulin_majority::wire::{Reply, TAG};

const MASKS: Deal = Deal { kept: true, counts: [SHARE + RESHARE_D, LEN_L + RESHARE_DQ] };

/// A move at t of n from this set. The listed indices are corrupt, and the holder at index absent takes no part.
fn moved([t, n]: [usize; 2], set: &[u8], corrupt: &[u8], absent: Option<u8>, sealed: bool) -> String {
    let w = World::new("gate", n + 3, sealed);
    let ((on, _), to) = (keyed(&w, t, n, 0), w.committee(3, n..n + 3));
    let cheats = Vec::from_iter(corrupt.iter().map(|&i| i as usize - 1));
    cheats.iter().copied().chain(n..n + 3).for_each(|machine| w.corrupt(machine));
    // The task on all holders, cut to the set.
    let mut session = Session::reshare(&w, &on, 0, &Vec::from_iter(1..=n as u8), &to, n);
    let kept = |place: &usize| *place >= n || set.contains(&(*place as u8 + 1));
    session.jobs = (0..n + 3).filter(kept).map(|place| session.jobs[place].clone()).collect();
    session.machines.retain(kept);
    (session.task.group.old, session.task.group.holders) = (set.to_vec(), span(0, set.len()));
    session.task.parts[4] = [set.len() as u8].into_iter().chain(set.iter().flat_map(|&i| [i, 0])).collect();
    let (task, group, all) = (&session.task, &session.task.group, span(0, set.len() + 3));
    let gap = absent.map(|i| set.iter().position(|&j| j == i).unwrap());
    let honest = |place: usize| w.fallen(session.machines[place]..session.machines[place] + 1) == 0;
    let (mut processes, mut wire) = (Vec::new(), vec![Vec::new(); all.len()]);
    for &place in all.iter().filter(|&&place| Some(place) != gap) {
        w.approve_run(session.machines[place]);
        match session.start(&w, place, life(0)) {
            Ok((process, message)) => (processes.push((place, process)), wire[place] = message),
            Err(abort) => return format!("place {place} stops at reply 0 ({abort:?})"),
        };
    }
    let mut desk = Keying::Reshare(Box::new(Reshare::follow(task, &on, &to)));
    let (mut view, mut first) = ([0; 64], Reply::default());
    let read = |wire: &[Vec<u8>], view: &[u8; 64], r: usize, i: usize| match sealed && r >= 3 {
        true => open(VIEW_STREAM, view, group, &all, wire, i, false),
        false => Some(wire[i].clone()),
    };
    for r in 1..4 {
        if let Some(gap) = gap {
            wire[gap] = wire[0].clone();
            wire[gap][0] ^= 1;
        }
        // In place of an echo that stays sealed the coordinator hands on tags of zeros.
        let sent = all.iter().map(|&i| read(&wire, &view, r, i).or(Some(vec![0; TAG * (all.len() - 1)])));
        let Ok(Turn::Reply(reply)) = desk.round(&Vec::from_iter(sent)) else { panic!("a reply") };
        if r == 1 {
            first = reply.clone();
        }
        let outer = wrap(task, group, r, reply, &wire, &mut view);
        for (place, process) in &mut processes {
            wire[*place] = match process.round(&outer.to(*place)) {
                Err(abort) if honest(*place) => {
                    return format!("place {place} stops at reply {r} ({abort:?})");
                }
                step => step.unwrap_or_default(),
            };
        }
    }
    let inside =
        |p: usize| w.channel_inside(session.machines[p], &session.jobs[p], task, life(0), &first.to(p));
    let (news, olds) = (Vec::from_iter(group.news().into_iter().map(inside)), group.olds());
    let old_cheats = Vec::from_iter(olds.iter().copied().filter(|&p| !honest(p)).map(inside));
    // A dealer's masks follow from its run keys with the new parties.
    let unmasked = |i: usize| {
        let key = |j: usize| match news.iter().find(|ch| ch.me == j) {
            Some(ch) => ch.session_keys()[KEY * position(&group.partners(j), i)..][..KEY].to_vec(),
            None => vec![0; KEY],
        };
        let keys = Vec::from_iter(group.partners(i).into_iter().flat_map(key));
        let dealer = Channel::replay(group.clone(), i, &keys);
        let term = values::<Fp>(&read(&wire, &view, 4, i)?, 0, MASKS.counts[0]);
        Some(plus(&term, &MASKS.part(&dealer, &MASKS.send(&dealer).0.0)))
    };
    let givers = Vec::from_iter(olds.iter().copied().filter(|&p| honest(p) && Some(p) != gap));
    let Some(terms) = givers.iter().map(|&i| unmasked(i)).collect::<Option<Vec<_>>>() else {
        return "the terms stay sealed".into();
    };
    // The adversary reads the terms as they are and less the pads that it knows. The points through all dealers give
    // the sum of their terms, in which the pads among honest dealers cancel.
    let shares = |padded: bool| {
        let share = |(&i, term): (&usize, &Vec<Fp>)| {
            let (mut term, over) = (term.clone(), group.weight::<Fp>(&olds, i).inv());
            old_cheats.iter().filter(|_| padded).for_each(|ch| ch.pad("", 0, &[i, ch.me], &mut term));
            (group.point(i), Vec::from_iter(term.iter().map(|&x| x * over)))
        };
        Vec::from_iter(givers.iter().zip(&terms).map(share))
    };
    let right = |(i, x): &&(u8, Vec<Fp>)| w.right_mod_p(*i as usize - 1, &x[..SHARE]) == SHARE;
    let read = [false, true].map(shares);
    let shown = read.iter().map(|shares| shares.iter().filter(right).count()).max().unwrap();
    let forged = read.iter().any(|shares| w.forges_from(&on, shares, &cheats));
    format!("{shown} of {} shares show, {}", givers.len(), if forged { "a forgery" } else { "no forgery" })
}

const FORMS: [(bool, &str); 2] = [(false, "no layer"), (true, "sealed")];

#[test]
fn a_dealer_is_absent() {
    for (sealed, form) in FORMS {
        for (name, shape, set, corrupt) in [
            ("3 of 4, holders 1 and 2 approve", [3, 4], &[1, 2, 3][..], &[][..]),
            ("3 of 4, holder 1 approves and 4 is corrupt", [3, 4], &[1, 3, 4], &[4]),
            ("5 of 6, holders 1 and 2 approve, 5 and 6 are corrupt", [5, 6], &[1, 2, 3, 5, 6], &[5, 6]),
        ] {
            let outcome = moved(shape, set, corrupt, Some(3), sealed);
            play(&format!("{name}, 3 is absent, {form}"), outcome, "place 0 stops at reply 3 (FalseTag)");
        }
        let due = "0 of 3 shares show, a forgery";
        play(&format!("an agreed move, 3 of 4, {form}"), moved([3, 4], &[1, 2, 3], &[], None, sealed), due);
    }
}

#[test]
fn fewer_dealers_than_t() {
    for (sealed, form) in FORMS {
        for (name, shape, set, corrupt) in [
            ("5 of 6, four holders approve and deal", [5, 6], &[1, 2, 3, 4][..], &[][..]),
            ("5 of 6, holders 1 and 2 deal beside two cheaters", [5, 6], &[1, 2, 5, 6], &[5, 6]),
        ] {
            let outcome = moved(shape, set, corrupt, None, sealed);
            play(&format!("{name}, {form}"), outcome, "place 0 stops at reply 0 (Task)");
        }
        let due = "0 of 3 shares show, a forgery";
        let outcome = moved([5, 6], &[1, 2, 3, 5, 6], &[5, 6], None, sealed);
        play(&format!("an agreed move, 5 of 6, three holders beside two cheaters, {form}"), outcome, due);
    }
}
