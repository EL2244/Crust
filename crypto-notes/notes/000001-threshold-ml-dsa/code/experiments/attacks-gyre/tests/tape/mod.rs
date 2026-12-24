//! Steps that several plays on the tape take. The file that takes this module names the copy of the crate as gyre.
use crate::gyre::check::{CHECK_VALUES, END_VALUES};
use crate::gyre::circuit::{Ready, SLOTS};
use crate::gyre::deal::extract;
use crate::gyre::desk::{Shown, Side, ask, at, in_clear};
use crate::gyre::field::{Shares, is_non_residue, pow, roots};
use crate::gyre::finish::{Key, RESPONSE_VALUES, challenge, digits};
use crate::gyre::hash::{self, Seed, digest};
use crate::gyre::links::Topic;
use crate::gyre::message::*;
use crate::gyre::wire::{numbers, packed, put_parties};
use crate::gyre::world::{Process, Record, World};
use crate::gyre::{Kind, Sharing, Task};
use attacks_gyre::algebra::{express, key_by_test, key_from_nonce};
use mldsa::Q;
use mldsa::ring::{add, mul, sub};

/// The values for the bits of all slots.
pub const BITS: usize = 23 * SLOTS;

/// A key, a task to sign with one attempt, and a process of each party.
pub fn begin(t: usize, n: usize, f: usize, corrupt: &[u32], label: &'static str) -> Start {
    let (mut world, mut record, mut sharing) = World::keyed(t, n, f, corrupt, label);
    if n > t + f {
        // A key generation lists T + f parties, and a resharing brings the key to all.
        let next = world.next_record(&(0..n).collect::<Vec<_>>(), t, f, &record, &sharing);
        (sharing, record) = (world.reshare(&record, &sharing, &next).unwrap().0, next);
    }
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let processes = world.join_all(&record, &task);
    (world, record, sharing, task, processes)
}
pub type Start = (World, Record, Sharing, Task, Vec<Process>);

/// The roots of the opened squares. None is zero on these seeds, so value i gives bit i.
pub fn slot_roots(squares: &[u32]) -> Vec<u32> {
    let found = roots(squares, BITS);
    assert!((0..BITS).all(|i| found[i] != 0 && mul(found[i], found[i]) == squares[i]));
    found
}

/// Tests each value of xi that the response leaves. The test reads the slot and the value.
pub fn guess(
    world: &World,
    key: &Key,
    side: &Side,
    shown: &Shown,
    fits: impl Fn(usize, u32) -> bool,
) -> String {
    let kept: Vec<_> = (0..SLOTS).filter(|&s| is_non_residue(side.sums[2][s])).collect();
    match key_by_test(&shown.responses, &shown.challenges[0].c, |j, xi| fits(kept[j], xi)) {
        Some(s1) => world.judge(key, &s1),
        None => world.outcome("no guess of the nonce gives a short key"),
    }
}

/// The tape at a point, as far as the dealers with these seeds make it.
pub fn tape(side: &Side, seeds: &[(u32, Seed)], point: u32) -> Vec<u32> {
    let (batch, len) = (&side.batch, side.batch.shape.len);
    let dealt = |&dealer: &u32| match seeds.iter().find(|seed| seed.0 == dealer) {
        Some(seed) => Shares(batch.dealt(dealer, &seed.1, point)),
        None => Shares::zeros(len),
    };
    extract(&side.members, &side.members.iter().map(dealt).collect::<Vec<_>>(), batch.shape.f, len).0.clone()
}

/// The key from the seeds of some dealers. A row of the tape has more values than it has hidden dealers, so signs
/// for the first roots fix the other values, whose squares are open.
pub fn from_seeds(world: &World, key: &Key, side: &Side, shown: &Shown, seeds: &[(u32, Seed)]) -> String {
    let hidden: Vec<_> = side.members.iter().filter(|&&i| seeds.iter().all(|seed| seed.0 != i)).collect();
    let (h, width) = (hidden.len(), side.members.len() - side.batch.shape.f);
    let powers = |g: usize| hidden.iter().map(|&&i| pow(i, g as u32)).collect::<Vec<_>>();
    let (known, root) = (tape(side, seeds, 0), slot_roots(&side.sums[0]));
    let (mut bits, mut rest) = (vec![None; BITS], Vec::new());
    for row in CHECK_VALUES / width..(CHECK_VALUES + BITS) / width {
        // The first row begins with values of the check, whose squares do not open.
        let skip = CHECK_VALUES.saturating_sub(row * width);
        let (from, place) = (row * width + skip, row * width + skip - CHECK_VALUES);
        if rest.len() != (width - skip).saturating_sub(h) {
            let first: Vec<_> = (skip..skip + h).map(powers).collect();
            rest = (skip + h..width).map(|g| express(&first, &powers(g)).unwrap()).collect();
        }
        let values = |signs: u32| {
            let signed = |g: usize| if signs >> g & 1 == 1 { root[place + g] } else { Q - root[place + g] };
            let mut out: Vec<_> = (0..h).map(signed).collect();
            for (g, w) in (h..).zip(&rest) {
                out.push(
                    (0..h).fold(known[from + g], |sum, k| add(sum, mul(w[k], sub(out[k], known[from + k])))),
                );
                (mul(out[g], out[g]) == side.sums[0][place + g]).then_some(())?;
            }
            Some(out)
        };
        if let [one] = &(0..1 << h).filter_map(values).collect::<Vec<_>>()[..] {
            (0..one.len()).for_each(|g| bits[place + g] = Some(one[g] == root[place + g]));
        }
    }
    let fits =
        |slot: usize, xi: u32| (0..23).all(|i| bits[23 * slot + i].is_none_or(|b| b == (xi >> i & 1 == 1)));
    guess(world, key, side, shown, fits)
}

/// The seeds of the dealings of these corrupt parties.
pub fn own_seeds(world: &World, side: &mut Side, corrupt: &[u32]) -> Vec<(u32, Seed)> {
    corrupt.iter().map(|&party| (party, *world.inside(side.process(party)).seed)).collect()
}

/// Parties 1 to c are corrupt, and the next is the victim. All disclose once the shares of the ends have left. Then
/// the victim starts again, and its source gives the same bytes. The recorded messages take the new process up to the
/// lock, and the coordinator makes each further tag of an honest party from the seed that was shown.
pub fn second_start(t: usize, n: usize, f: usize, c: usize, repeats: bool) -> String {
    let (all, victim) = (numbers(n), c as u32 + 1);
    let others: Vec<_> = all.iter().copied().filter(|&party| party != victim).collect();
    let (mut world, record, sharing, task, processes) = begin(t, n, f, &all[..c], "second start");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.multiply(&mut world, |_, _| {});
    let echoes = side.replies_of(TAGS);
    side.echo(&mut world);
    let own: Vec<_> = all[..c].iter().map(|&j| world.inside(side.process(j)).links.sending[c]).collect();
    let (ends, votes) = (side.replies.clone(), side.vote(&mut world));
    let seeds = side.disclose(&mut world, &votes);
    let new =
        if repeats { world.repeat(side.process(victim), &task) } else { world.join(&record, &task, victim) };
    (side.processes, side.replies) = (vec![new.unwrap()], ends);
    let request = ask(&side.group, n);
    let mut past = vec![(START, side.batch.start.clone())];
    past.push((TEST, [side.batch.test(&all, victim), request.clone()].concat()));
    past.extend(side.sums.iter().map(|sums| (SUMS, [packed(sums), request.clone()].concat())));
    past.push((ECHOED, side.tags(&echoes, victim)));
    let taken = past
        .iter()
        .take_while(|(kind, body)| world.send(side.process(victim), *kind, body).is_some())
        .count();
    if taken == 0 {
        return world.outcome("the new process refuses the recorded list");
    }
    side.relay(&mut world, END_VALUES);
    assert_eq!(side.ask_to_sign(&mut world, b"", b"approved"), 1);
    let session = side.batch.shape.session;
    let tags = |kind, view, body: &dyn Fn(usize) -> [u8; 64]| {
        let mut out = Vec::new();
        put_parties(&mut out, &others);
        for (k, &j) in others.iter().enumerate() {
            let shown =
                hash::tag_key(&hash::dealt_key(&seeds[c].1, &session, victim, j), &session, victim, j);
            let key = if k < c { own[k] } else { shown };
            out.extend(hash::tag(&key, &session, j, victim, &Topic { kind, session, view }.on(&body(k))));
        }
        out
    };
    let echo = tags(ON_USE, side.view, &|_| [0; 64]);
    if side.send(&mut world, ECHOED, |_, _| echo.clone()) == 0 {
        return world.outcome("the new process refuses the tags that were made for it");
    }
    let ready = |point| -> Ready { in_clear(&task, &tape(&side, &seeds, point)[CHECK_VALUES..], &side.sums) };
    let vectors: Vec<_> = others.iter().map(|&j| (j, digits(&ready(j)).0.clone())).collect();
    let view = hash::view(&side.view, ECHOED, &[]);
    let mut opening = side.opening(&vectors[..f], &Vec::new(), victim);
    opening.splice(opening.len() - 1.., tags(ON_FIRST, view, &|k| digest(OF_BODY, &packed(&vectors[k].1))));
    let (xi, opened) = (ready(victim).xi, at(0, &vectors[..f + 1]));
    assert_eq!(side.send(&mut world, OPENED, |_, _| opening.clone()), 1);
    let psi = &side.shares(SHARES, RESPONSE_VALUES)[0].1;
    let share = key_from_nonce(psi, &xi.0, &challenge(&side.mu, &side.d[0], &opened).c);
    if c < f {
        return world.outcome(if world.is_share(&record, victim, &share) { "share" } else { "no share" });
    }
    let held = |&j: &u32| (j, world.own(&record, j).0.share.as_ref().unwrap().s1.0.clone());
    let shares: Vec<_> = all[..c].iter().map(held).chain([(victim, share)]).collect();
    world.judge(&sharing.key, &at(0, &shares))
}
