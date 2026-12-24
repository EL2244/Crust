//! Sessions under a coordinator that shows different posts to different members, with corrupt parties that
//! sign whatever helps it.
mod common;
use common::*;
use std::collections::HashMap;
use varve::count::{COMPLAINT, GOOD};
use varve::deal::{Frame, ROWS, Sharing, coins};
use varve::ext::{self, CAPSULE};
use varve::field::{add_assign, combine, first, hankel, sub_assign, weights};
use varve::hash::{self, DIGEST, Digest};
use varve::open::packed;
use varve::setup::COIN;
use varve::source::Source;
use varve::{Done, Setup, Step, certified, log};
use zeroize::Zeroizing;

/// The last post of each party as it made it, and all posts by step.
#[derive(Default)]
struct Seen {
    last: HashMap<u16, (u8, Digest)>,
    posts: Vec<(u16, u8, Digest, Vec<u8>)>,
}

impl Seen {
    /// The contexts under which honest parties showed a point of a coin.
    fn coins(&self, corrupt: &[u16]) -> Vec<(u16, Digest)> {
        let shown = |p: &&(u16, u8, Digest, Vec<u8>)| p.1 == Step::Coin as u8 && !corrupt.contains(&p.0);
        self.posts.iter().filter(shown).map(|p| (p.0, p.2)).collect()
    }

    fn of(&self, step: Step) -> impl Iterator<Item = &(u16, u8, Digest, Vec<u8>)> {
        self.posts.iter().filter(move |p| p.1 == step as u8)
    }
}

type Script<'a> = &'a mut dyn FnMut(&World, &Seen, u16, u8, &mut Vec<Vec<u8>>);

/// The script edits what one reader gets, and the corrupt parties echo whatever the reader echoes.
struct Split<'a> {
    corrupt: &'a [u16],
    seen: Seen,
    script: Script<'a>,
}

impl Faults for Split<'_> {
    fn change(&mut self, d: &mut Draft) -> bool {
        self.seen.last.insert(d.sender, (d.step, d.context));
        self.seen.posts.push((d.sender, d.step, d.context, d.body.clone()));
        false
    }

    fn show(&mut self, world: &World, reader: u16, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let ((step, context), mut replies) = (self.seen.last[&reader], replies.to_vec());
        for &sender in self.corrupt.iter().filter(|_| step == Step::Echo as u8) {
            let echo = Draft { sender, step, context, body: Vec::new(), parts: Vec::new() };
            replies[sender as usize - 1] = echo.seal(world);
        }
        (self.script)(world, &self.seen, reader, step, &mut replies);
        Some(replies)
    }
}

fn play(world: &World, late: &[u16], corrupt: &[u16], script: Script) -> (Vec<Option<Done>>, Seen) {
    let mut split = Split { corrupt, seen: Seen::default(), script };
    (run(world, late, &mut split), split.seen)
}

/// Signs a party's reply again after an edit.
fn redo(world: &World, seen: &Seen, sender: u16, replies: &mut [Vec<u8>], edit: impl FnOnce(&mut Draft)) {
    let reply = &mut replies[sender as usize - 1];
    let mut draft = Draft::of(sender, seen.last[&sender].1, reply);
    edit(&mut draft);
    *reply = draft.seal(world);
}

fn frame(world: &World, seen: &Seen, run: Digest) -> Frame {
    let (members, keys) = seen.of(Step::Join).map(|p| (p.0, p.3[..CAPSULE].to_vec())).unzip();
    let len = world.setup.plan.pairs_len() + COIN;
    let sharings = vec![Sharing { degree: 1, len, zero: false }];
    Frame { run, n: 4, members, keys, sharings }
}

/// A dealing of party 4 among four, written out from the specification. The point of party 3 is moved by
/// shift in one value. It gives the parts, the sums that parties 1 and 2 accept, and those that 1 and 3 accept.
fn dealing(frame: &Frame, values: &[u16], seed: &Source, shift: u16) -> (Vec<Vec<u8>>, Vec<u8>, Vec<u8>) {
    let len = values.len();
    let pairs: Vec<_> =
        (1..=3).map(|j| ext::encapsulate(&frame.keys[j - 1], &coins(seed, j as u16)).unwrap()).collect();
    let stream = |j: u8| {
        let h = hash::start(b"varve-seed/stream", &frame.run).with(&[0, 4, j]);
        hash::values(h.with(&pairs[j as usize - 1].1[..]), len + ROWS)
    };
    let rows = [[values, &seed.values(2, 0, ROWS)[..]].concat(), stream(1)];
    let at = |x: u16| combine(&weights(&[0, 1], x), &rows, &first(2), 0, len + ROWS);
    let (mut parts, mut moved) = (vec![pairs[0].0.clone()], at(3));
    add_assign(&mut moved[len - 1..len], &[shift]);
    for (j, mut point) in [(2, at(2)), (3, moved.clone())] {
        sub_assign(&mut point, &stream(j));
        parts.push([pairs[j as usize - 1].0.clone(), packed(&point)].concat());
    }
    parts.push(Vec::new());
    let digests: Vec<u8> = parts.iter().flat_map(|part| log::part_digest(part)).collect();
    let h = hash::start(b"varve-seed/weigh", &frame.run).with(&[0, 4]).with(&digests);
    let g = hash::values(h, len + ROWS - 1);
    let sum = |point: &[u16]| {
        let mut out = hankel::<ROWS>(&g, &point[..len]).to_vec();
        add_assign(&mut out, &point[len..]);
        out
    };
    let through = [sum(&rows[1]), sum(&moved)];
    let other = combine(&weights(&[1, 3], 0), &through, &first(2), 0, ROWS);
    (parts, packed(&[sum(&rows[0]), sum(&rows[1])].concat()), packed(&[other, sum(&rows[1])].concat()))
}

#[test]
fn two_sums_under_one_set_of_parts_give_one_coin() {
    for shift in [0, 1] {
        let world = small(4);
        let values = Rng(1).values(world.setup.plan.pairs_len() + COIN);
        let mut ids = HashMap::new();
        let (done, seen) = play(&world, &[], &[4], &mut |world, seen, reader, step, replies| {
            if step == Step::Deal as u8 {
                let frame = frame(world, seen, seen.last[&4].1);
                let coins_of_4 = Source::new(&[7; 32], 4, &frame.run);
                let (parts, sums, other) = dealing(&frame, &values, &coins_of_4, shift);
                if shift == 0 {
                    let dealt = frame.deal(4, &[Zeroizing::new(values.clone())], &coins_of_4).unwrap();
                    assert!(dealt.parts == parts && dealt.body == sums && sums == other);
                }
                let body = if reader == 3 { other } else { sums };
                ids.insert(reader, log::id_of(&frame.run, 4, step, &body, &parts));
                redo(world, seen, 4, replies, |d| (d.body, d.parts) = (body, parts));
            }
            if step == Step::State as u8 {
                redo(world, seen, 4, replies, |d| {
                    d.body[3 * (1 + DIGEST) + 1..].copy_from_slice(&ids[&reader])
                });
            }
        });
        assert!(seen.of(Step::State).all(|p| p.3[3 * (1 + DIGEST)] == GOOD), "each member accepts its sums");
        let coins = seen.coins(&[4]);
        assert_eq!(coins.len(), if shift == 0 { 3 } else { 2 });
        assert!(coins.iter().all(|c| c.1 == coins[0].1));
        assert_eq!(done.iter().any(Option::is_some), shift == 0);
    }
}

#[test]
fn hidden_joins_draw_no_complaint_and_no_answer() {
    let world = small(7);
    let (done, seen) = play(&world, &[], &[1, 5], &mut |_, _, reader, step, replies| {
        let hidden: &[usize] = match reader {
            6 => &[4, 5],
            7 => &[5, 6],
            _ => &[],
        };
        hidden.iter().filter(|_| step == Step::Join as u8).for_each(|&j| replies[j - 1].clear());
    });
    let complains = |body: &[u8]| body.chunks(1 + DIGEST).any(|said| said[0] == COMPLAINT);
    assert!(seen.of(Step::State).all(|p| !complains(&p.3)));
    assert_eq!(seen.of(Step::Answer).count(), 0);
    let table = one_table(&world, done, &[1, 2, 3, 4, 5], &all_but(7, &[]));
    assert_eq!(table.head.missing, [6, 7]);
}

#[test]
fn posts_of_another_session_or_step_count_nowhere() {
    // The other session differs in its name alone.
    let (world, mut other) = (small(4), small(4));
    other.setup = Setup::new(&[9; 32], SMALL, &other.listings).unwrap();
    let mut old = HashMap::new();
    let (done, _) =
        play(&other, &[], &[], &mut |_, _, _, step, replies| drop(old.insert(step, replies[0].clone())));
    assert_eq!(old.len(), 8);
    // The lasting keys sign joins and roots in both sessions, so only the name keeps these posts out.
    let Done { table, proof, .. } = done.into_iter().flatten().next().unwrap();
    for (setup, own) in [(&other.setup, true), (&world.setup, false)] {
        for step in [Step::Join as u8, Step::Show as u8] {
            let shown = log::deliver(&[old[&step].clone()], 2);
            assert_eq!(log::read(4, &setup.keys, &setup.sid, step, 2, &shown).unwrap().len(), own as usize);
        }
        assert_eq!(certified(setup, &table.root(), &proof), own);
    }
    for ((&at, post), replayed) in old.iter().flat_map(|entry| [(entry, false), (entry, true)]) {
        let (done, seen) = play(&world, &[], &[], &mut |_, _, _, step, replies| {
            if step == at {
                replies[0] = if replayed { post.clone() } else { replies[0].clone() };
                replies[1].clear();
            }
        });
        assert_eq!(done.iter().any(Option::is_some), !replayed, "three posts do, and two are too few");
        assert_eq!(seen.of(Step::Deal).count() == 0, replayed && at == Step::Join as u8);
    }
    // An echo and an empty answer differ in the step alone.
    for (said, counts) in [(Step::Echo, true), (Step::Answer, false)] {
        let (done, _) = play(&world, &[], &[], &mut |world, seen, _, step, replies| {
            if step == Step::Echo as u8 {
                redo(world, seen, 1, replies, |d| d.step = said as u8);
                replies[1].clear();
            }
        });
        assert_eq!(done[0].is_some(), counts);
    }
}

#[test]
fn a_file_from_another_view_of_the_dealers_is_not_listed() {
    let world = small(7);
    let (done, seen) = play(&world, &[6], &[1, 2], &mut |world, seen, reader, step, replies| {
        // Member 3 is shown a complaint on dealer 1, the others one on dealer 2, and nobody an answer.
        let (by, on) = if reader == 3 { (2, 0) } else { (1, 1) };
        if step == Step::State as u8 {
            redo(world, seen, by, replies, |d| d.body[(1 + DIGEST) * on] = COMPLAINT);
        }
        if step == Step::Answer as u8 {
            redo(world, seen, 2, replies, |d| d.body.clear());
        }
        for liar in [1, 2].into_iter().filter(|_| step == Step::File as u8) {
            let second = seen.of(Step::File).next().unwrap().3.len() / 2;
            redo(world, seen, liar, replies, |d| d.body[second] ^= 1);
        }
    });
    let files: Vec<_> = seen.of(Step::File).map(|p| p.3.len()).collect();
    assert!(files.len() == 6 && files.iter().all(|&len| len == files[0] && len > 0));
    let table = one_table(&world, done, &[4, 5, 7], &[1, 3, 4, 5, 6, 7]);
    assert_eq!((table.head.missing, table.head.helpers), (vec![2, 6], vec![1, 2, 4, 5, 7]));
}

#[test]
fn two_lists_of_files_give_one_coin_at_most() {
    for (misled, coins) in [(vec![], 4), (vec![6], 3), (vec![5, 6], 0)] {
        let world = small(7);
        let (done, seen) = play(&world, &[7], &[1, 2], &mut |_, _, reader, step, replies| {
            if step == Step::File as u8 && misled.contains(&reader) {
                replies[0].clear();
            }
        });
        let shown = seen.coins(&[1, 2]);
        assert_eq!(shown.len(), coins);
        assert!(shown.iter().all(|c| c.1 == shown[0].1));
        if coins > 0 {
            one_table(&world, done, &[3, 4, 5], &all_but(7, &[]));
        }
    }
}

#[test]
fn two_files_of_one_helper_give_one_coin_at_most() {
    for (misled, coins) in [(vec![6], 3), (vec![5, 6], 0)] {
        let world = small(7);
        let (_, seen) = play(&world, &[7], &[1, 2], &mut |world, seen, reader, step, replies| {
            if step == Step::File as u8 && misled.contains(&reader) {
                redo(world, seen, 1, replies, |d| bump(&mut d.body[CAPSULE..], 0));
            }
        });
        assert_eq!(seen.coins(&[1, 2]).len(), coins);
    }
}

#[test]
fn two_sets_of_dealers_give_one_coin_at_most() {
    // A complaint on dealer 1 is answered to some members alone. The others then help it as a missing party.
    for misled in [vec![3], vec![3, 4], vec![3, 4, 5]] {
        let world = small(7);
        let (done, seen) = play(&world, &[7], &[1, 2], &mut |world, seen, reader, step, replies| {
            if step == Step::State as u8 {
                redo(world, seen, 2, replies, |d| d.body[0] = COMPLAINT);
            }
            if step == Step::Answer as u8 && misled.contains(&reader) {
                replies[0].clear();
            }
        });
        let shown = seen.coins(&[1, 2]);
        assert_eq!(shown.len(), if misled.len() == 1 { 3 } else { 0 });
        assert!(shown.iter().all(|c| c.1 == shown[0].1));
        assert_eq!(done.iter().any(Option::is_some), misled.len() == 1);
    }
}

#[test]
fn a_restart_meets_no_earlier_pad() {
    let (world, mut again) = (small(4), small(4));
    again.fresh[0][0] ^= 1;
    let table = |w: &World| one_table(w, run(w, &[], &mut Calm), &[1, 2, 3, 4], &[1, 2, 3, 4]);
    let (one, two) = (table(&world), table(&again));
    assert!(world.setup.sid == again.setup.sid && one.head.run != two.head.run);
    again.lists.lock().unwrap().extend(world.lists.lock().unwrap().clone());
    for j in 1..=4 {
        assert_ne!(field_of(&world, &one, j, 1), field_of(&again, &two, j, 1));
        assert_eq!(field_of(&world, &one, j, 1), field_of(&again, &one, j, 1));
    }
}
