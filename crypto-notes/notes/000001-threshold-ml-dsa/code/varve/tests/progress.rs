//! Progress on a timely log. Steady members read the same posts, and the other parties post what they like. Each
//! premise on the log has a control in which the session stops.
mod common;
use common::*;
use varve::count::{COMPLAINT, GOOD, NOTHING};
use varve::ext::{CAPSULE, VERIFYING};
use varve::hash::{DIGEST, Digest};
use varve::lab::joins;
use varve::{Done, Member, Step, log};

type Posts = Vec<(u16, Vec<u8>)>;

/// What the log hands to one reader.
fn delivery(posts: &Posts, reader: u16) -> Vec<u8> {
    let mut out = Vec::new();
    for (sender, reply) in posts {
        let (signed, part) = log::cut(reply, reader).unwrap();
        log::entry(*sender, &reply[signed.from..signed.to], &reply[part.from..part.to], &mut out);
    }
    out
}

/// One attempt. admit turns the replies of a round into the posts of the log, and show may change them for a reader.
fn attempt(
    world: &World,
    mut admit: impl FnMut(Vec<(u16, Digest, Vec<u8>)>) -> Posts,
    mut show: impl FnMut(u16, &Posts) -> Vec<u8>,
) -> Vec<Option<Done>> {
    let (setup, n) = (&world.setup, world.setup.n);
    let new = |j: u16| Member::at(setup, world.of(j), j, &world.fresh[j as usize - 1]);
    let (mut members, mut posts): (Vec<_>, Posts) =
        (all_but(n, &[]).into_iter().map(new).collect(), Vec::new());
    for round in 0..10 {
        let mut replies = Vec::new();
        for j in all_but(n, &[]) {
            let slot = &mut members[j as usize - 1];
            let Some(m) = slot.as_mut().filter(|m| m.posted().0 != Some(Step::Show)) else { continue };
            let incoming = show(j, &posts);
            if round == 1 {
                world.lists.lock().unwrap().extend(joins(setup, j, &incoming));
            }
            match m.round(setup, world.of(j), &incoming) {
                Ok(reply) => replies.push((j, m.posted().1, reply)),
                Err(_) => *slot = None,
            }
        }
        if !replies.is_empty() {
            posts = admit(replies).into_iter().filter(|post| log::whole(&post.1)).collect();
        }
    }
    let end = |(j, m): (u16, Option<Member>)| m?.finish(setup, &show(j, &posts)).ok();
    (1..).zip(members).map(end).collect()
}

fn mutate(rng: &mut Rng, bytes: &mut Vec<u8>) {
    let at = rng.below(bytes.len() + 1);
    match rng.below(4) {
        0 => bytes.truncate(at),
        1 => bytes.insert(at, rng.next() as u8),
        _ if at < bytes.len() => bytes[at] ^= 1 << rng.below(8),
        _ => (),
    }
}

/// A false post of party j in the place of a true one, its own or that of another party.
fn forged(world: &World, rng: &mut Rng, members: &[u16], j: u16, mut d: Draft) -> Vec<u8> {
    let (own, n) = (d.sender == j, world.setup.n);
    d.sender = j;
    match rng.below(4) {
        0 if d.step == Step::State as u8 => {
            for at in 0..members.len() {
                d.body[(1 + DIGEST) * at] = [NOTHING, GOOD, COMPLAINT][rng.below(3)];
            }
        }
        0 | 1 if own && d.step == Step::Deal as u8 => {
            let (victim, empty) = (members[rng.below(members.len())] as usize - 1, rng.below(2) == 0);
            let long = d.parts[victim].len() > CAPSULE;
            redeal(world, members, &mut d, |p| match (long, empty) {
                (true, false) => bump(&mut p[victim][CAPSULE..], 0),
                _ => p[victim].clear(),
            });
        }
        1 if d.body.len() >= 3 => bump(&mut d.body, 0),
        2 if d.parts.len() == n => d.parts.iter_mut().for_each(|part| mutate(rng, part)),
        2 => d.parts = vec![vec![1; 9]; rng.below(n + 2)],
        _ => mutate(rng, &mut d.body),
    }
    d.seal(world)
}

#[test]
fn steady_members_end_whatever_the_others_post() {
    let (mut rng, mut rounds) = (Rng(5), std::collections::BTreeSet::new());
    for turn in 0..160 {
        let world = small([4, 5, 6, 7][turn % 4]);
        let n = world.setup.n;
        let sets = subsets(n, world.setup.f);
        let others = sets[rng.below(sets.len())].clone();
        let (mut members, mut old, mut count) = (all_but(n, &others), Posts::new(), 0);
        let admit = |replies: Vec<(u16, Digest, Vec<u8>)>| {
            let mut posts: Posts =
                replies.iter().filter(|r| !others.contains(&r.0)).map(|r| (r.0, r.2.clone())).collect();
            for &j in &others {
                let own = replies.iter().find(|r| r.0 == j);
                let calm = count == 0 && rng.below(4) > 0;
                for _ in 0..if calm { 1 } else { rng.below(3) } {
                    let from = own
                        .filter(|_| calm || rng.below(4) > 0)
                        .unwrap_or(&replies[rng.below(replies.len())]);
                    let post = match from.0 == j && (calm || rng.below(3) == 0) {
                        true => from.2.clone(),
                        false => forged(&world, &mut rng, &members, j, Draft::of(from.0, from.1, &from.2)),
                    };
                    posts.insert(rng.below(posts.len() + 1), (j, post));
                }
            }
            // Earlier posts come again, under their own sender or another.
            for _ in 0..rng.below(3).min(old.len()) {
                let (sender, post) = old[rng.below(old.len())].clone();
                let sender = if rng.below(2) == 0 { sender } else { 1 + rng.below(n) as u16 };
                posts.insert(rng.below(posts.len() + 1), (sender, post));
            }
            posts.retain(|post| log::whole(&post.1));
            if count == 0 {
                let list = joins(&world.setup, 1, &delivery(&posts, 1)).unwrap();
                members = list.chunks(1 + CAPSULE + 2 * VERIFYING).map(|join| join[0] as u16).collect();
            }
            count += 1;
            old.extend(posts.clone());
            posts
        };
        let done = attempt(&world, admit, |reader, posts| delivery(posts, reader));
        rounds.insert(count);
        let steady = all_but(n, &others);
        one_table(&world, done, &steady, &steady);
    }
    assert_eq!(rounds.into_iter().collect::<Vec<_>>(), [8, 9, 10]);
}

fn plain(replies: Vec<(u16, Digest, Vec<u8>)>) -> Posts {
    replies.into_iter().map(|r| (r.0, r.2)).collect()
}

fn step(post: &(u16, Vec<u8>)) -> u8 {
    post.1[4]
}

#[test]
fn a_dealing_must_come_with_its_part() {
    // Parties 1 and 2 are corrupt and fall silent after the statements. The parts of dealer 1 for 6 and 7 are lost.
    for lost in [false, true] {
        let world = small(7);
        let admit = |replies| {
            let mut posts = plain(replies);
            posts.retain(|post| post.0 > 2 || step(post) <= Step::State as u8);
            posts
        };
        let show = |reader: u16, posts: &Posts| {
            let mut posts = posts.clone();
            if lost && reader > 5 && posts.first().is_some_and(|post| step(post) == Step::Deal as u8) {
                let (_, part) = log::cut(&posts[0].1, reader).unwrap();
                posts[0].1[part.from] ^= 1;
            }
            delivery(&posts, reader)
        };
        let done = attempt(&world, admit, show);
        assert_eq!(done.iter().flatten().count(), if lost { 0 } else { 7 });
    }
}

#[test]
fn a_slice_between_steady_members_must_come() {
    // Party 1 is silent, and the slice from party 2 to party 4 is lost.
    for lost in [false, true] {
        let world = small(4);
        let admit = |replies| plain(replies).into_iter().filter(|post| post.0 > 1).collect();
        let show = |reader: u16, posts: &Posts| {
            let mut posts = posts.clone();
            if lost && reader == 4 && posts.first().is_some_and(|post| step(post) == Step::Spread as u8) {
                let (_, part) = log::cut(&posts[0].1, reader).unwrap();
                posts[0].1[part.from] ^= 1;
            }
            delivery(&posts, reader)
        };
        assert_eq!(attempt(&world, admit, show).iter().flatten().count(), if lost { 0 } else { 3 });
    }
}

#[test]
fn all_must_read_the_same_posts() {
    // Party 1 is corrupt and falls silent after the statements. One of its posts reaches none, three or all four.
    for at in [Step::Join, Step::Deal, Step::State] {
        for split in [0, 3, 4] {
            let world = small(4);
            let admit = |replies: Vec<(u16, Digest, Vec<u8>)>| {
                let complain = |(j, context, reply): (u16, Digest, Vec<u8>)| {
                    let mut d = Draft::of(j, context, &reply);
                    if j == 1 && at == Step::State && d.step == at as u8 {
                        d.body[(1 + DIGEST) * 3] = COMPLAINT;
                    }
                    (j, d.seal(&world))
                };
                replies.into_iter().map(complain).filter(|post| post.0 > 1 || step(post) <= 3).collect()
            };
            let show = |reader: u16, posts: &Posts| {
                let mut posts = posts.clone();
                posts.retain(|post| post.0 != 1 || step(post) != at as u8 || reader <= split);
                delivery(&posts, reader)
            };
            let done = attempt(&world, admit, show);
            assert_eq!(done[1..].iter().all(Option::is_some), split != 3, "{at:?} {split}");
            assert_eq!(done.iter().all(Option::is_none), split == 3, "{at:?} {split}");
        }
    }
}

#[test]
fn a_delivery_must_be_framed() {
    // All posts are whole, and a stray byte follows them.
    for stray in [0, 1] {
        let world = small(4);
        let show = |reader: u16, posts: &Posts| [delivery(posts, reader), vec![1; stray]].concat();
        assert_eq!(attempt(&world, plain, show).iter().flatten().count(), if stray == 0 { 4 } else { 0 });
    }
    let world = small(4);
    let mut member = varve::Member::at(&world.setup, world.of(1), 1, &[1; 32]).unwrap();
    member.round(&world.setup, world.of(1), &[]).unwrap();
    assert_eq!(member.round(&world.setup, world.of(1), &[1]).err(), Some(varve::Abort::Malformed));
}
