//! Sessions on an honest log, beside late, silent and cheating parties.
mod common;
use common::*;
use harness::{Meter, Phase};
use std::cell::RefCell;
use varve::count::{COMPLAINT, GOOD, NOTHING};
use varve::ext::CAPSULE;
use varve::hash::DIGEST;
use varve::{Step, Table, log};

const STEPS: [Step; 10] = [
    Step::Join,
    Step::Deal,
    Step::State,
    Step::Answer,
    Step::File,
    Step::Echo,
    Step::Coin,
    Step::Spread,
    Step::Gather,
    Step::Show,
];

fn first(f: usize) -> Vec<u16> {
    (1..=f as u16).collect()
}

fn has_tails(done: &varve::Done) -> bool {
    !done.carry.as_ref().unwrap().tails().is_empty()
}

/// Sets a member's statement on the member at this place, from 0.
fn say(draft: &mut Draft, at: usize, verdict: u8) {
    draft.body[(1 + DIGEST) * at] = verdict;
}

#[test]
fn calm_sessions_take_eight_rounds_and_late_parties_one_more() {
    for n in [4, 5, 7, 10] {
        let world = small(n);
        for count in 0..=world.setup.f {
            let (late, mut meter) = (first(count), Meter::new(n));
            let done = session(&mut meter, &world, &late, &mut Calm);
            assert_eq!(meter.of(Phase::Offline).rounds, if count == 0 { 8 } else { 9 });
            assert!(done.iter().flatten().all(has_tails));
            let table = one_table(&world, done, &all_but(n, &late), &all_but(n, &[]));
            assert_eq!(table.head.missing, late);
        }
        let late = first(world.setup.f + 1);
        assert!(run(&world, &late, &mut Calm).iter().all(Option::is_none));
    }
}

#[test]
fn tails_are_points_of_the_opened_value() {
    use varve::field::{combine, first, weights};
    use varve::setup::{TAIL, WIDTH};
    let world = small(7);
    let mut done = run(&world, &[7], &mut Calm);
    assert_eq!(*done[0].as_ref().unwrap().carry.as_ref().unwrap().sid(), world.setup.sid);
    let take = |j: usize, done: &mut Vec<Option<varve::Done>>| {
        done[j - 1].as_mut().unwrap().carry.take().unwrap().tails().to_vec()
    };
    let rows: Vec<_> = [2, 4, 5].map(|j| take(j, &mut done)).to_vec();
    let table = &done[0].as_ref().unwrap().table;
    let fields: Vec<_> = (3..=7).map(|j| field_of(&world, table, j, 2).unwrap()).collect();
    let value = table.rows[1].open(&world.setup, &table.head, 2, &[3, 4, 5, 6, 7], &fields).unwrap();
    assert_eq!(combine(&weights(&[2, 4, 5], 0), &rows, &first(3), 0, TAIL), value[WIDTH..]);
    assert_ne!(combine(&weights(&[2, 4], 0), &rows, &first(2), 0, TAIL), value[WIDTH..]);
}

/// The dealers that count when dealer 1 edits its dealing, and the number of complaints. All parties can vote.
fn counted(n: usize, mut edit: impl FnMut(&World, &mut Draft)) -> (Vec<u16>, usize) {
    let (world, mut complaints) = (small(n), 0);
    let mut faults = With::change(|d| {
        complaints += (d.step == Step::State as u8 && d.body[0] == COMPLAINT) as usize;
        let hit = d.step == Step::Deal as u8 && d.sender == 1;
        if hit {
            edit(&world, d);
        }
        hit
    });
    let done = run(&world, &[], &mut faults);
    drop(faults);
    (one_table(&world, done, &all_but(n, &[1]), &all_but(n, &[])).head.dealers, complaints)
}

#[test]
fn a_false_dealing_does_not_count() {
    for n in [4, 7, 10] {
        let (all, without) = (all_but(n, &[]), all_but(n, &[1]));
        let parts = |edit: &dyn Fn(&mut Vec<Vec<u8>>)| counted(n, |w, d| redeal(w, &all, d, edit));
        assert_eq!(parts(&|_| ()), (all.clone(), 0));
        let (last, one) = (small(n).setup.plan.pairs_len() + 246, (without.clone(), 1));
        for value in [0, last - 2, last + varve::deal::ROWS - 2] {
            assert_eq!(parts(&|p| bump(&mut p[n - 1][CAPSULE..], value)), one);
        }
        assert_eq!(parts(&|p| p[1][7] ^= 1), one, "the capsule of a streamed party");
        assert_eq!(parts(&|p| p[1].push(0)), one, "a longer part");
        assert_eq!(parts(&|p| p[n - 1].push(0)), one);
        assert_eq!(parts(&|p| p[n - 1].truncate(CAPSULE)), one, "a shorter part");
        assert_eq!(parts(&|p| p[n - 1].clear()), one, "an empty part");
        assert_eq!(parts(&|p| p.swap(n - 2, n - 1)), (without.clone(), 2));
        assert_eq!(parts(&|p| p[0].push(0)), (all.clone(), 0), "nobody reads the dealer's own part");
        assert_eq!(parts(&|p| p.push(Vec::new())), (without.clone(), 0), "one part too many");
        // The weights follow from all parts, so sums made for other parts fail at all members.
        assert_eq!(counted(n, |_, d| d.parts[0].push(0)), (without.clone(), n - 1));
        for value in [0, 30, 32, 62] {
            assert_eq!(counted(n, |_, d| bump(&mut d.body, value)).0, without, "a false sum");
        }
        assert_eq!(counted(n, |_, d| d.body.push(0)), (without.clone(), 0));
        assert_eq!(counted(n, |_, d| d.parts.clear()), (without, 0));
    }
}

#[test]
fn a_complaint_on_a_dealing_with_no_parts_asks_for_no_answer() {
    let rounds = |verdict| {
        let (world, mut id, mut meter) = (small(7), [0; DIGEST], Meter::new(7));
        let mut faults = With::change(|d| {
            let (deal, state) = (d.step == Step::Deal as u8, d.step == Step::State as u8);
            if deal && d.sender == 1 {
                d.parts.clear();
                id = log::id_of(&d.context, 1, d.step, &d.body, &d.parts);
            } else if state && d.sender == 2 {
                say(d, 0, verdict);
                d.body[1..1 + DIGEST].copy_from_slice(&id);
            }
            deal && d.sender == 1 || state && d.sender == 2
        });
        let done = session(&mut meter, &world, &[], &mut faults);
        let without = all_but(7, &[1]);
        assert_eq!(one_table(&world, done, &without, &all_but(7, &[])).head.dealers, without);
        meter.of(Phase::Offline).rounds
    };
    assert_eq!(rounds(COMPLAINT), rounds(NOTHING));
}

#[test]
fn f_false_dealers_cannot_knock_out_honest_members() {
    for n in [7, 10] {
        let (world, liars) = (small(n), first((n - 1) / 3));
        let mut faults = With::edit(&liars, Step::Deal, |d| {
            let victim = n - d.sender as usize;
            redeal(&world, &all_but(n, &[]), d, |p| bump(&mut p[victim][CAPSULE..], 0));
        });
        let done = run(&world, &[], &mut faults);
        let honest = all_but(n, &liars);
        assert!(honest.iter().all(|&j| has_tails(done[j as usize - 1].as_ref().unwrap())));
        assert_eq!(one_table(&world, done, &honest, &all_but(n, &[])).head.dealers, honest);
    }
}

#[test]
fn the_first_post_of_a_sender_counts_and_a_second_is_marked() {
    let world = small(4);
    let entry = |&(sender, body): &(u16, u8)| {
        let mut replies = vec![Vec::new(); 4];
        let post = Draft { sender, step: 1, context: [0; DIGEST], body: vec![body], parts: Vec::new() };
        replies[sender as usize - 1] = post.seal(&world);
        log::deliver(&replies, 1)
    };
    let read = |order: &[(u16, u8)]| {
        let incoming: Vec<u8> = order.iter().flat_map(entry).collect();
        let posts = log::read(4, &world.setup.keys, &[0; DIGEST], 1, 1, &incoming).unwrap();
        posts.iter().map(|p| (p.sender, incoming[p.body.from], p.twice)).collect::<Vec<_>>()
    };
    assert_eq!(read(&[(4, 1), (2, 1), (2, 1)]), [(2, 1, false), (4, 1, false)]);
    assert_eq!(read(&[(2, 1), (4, 1), (2, 2)]), [(2, 1, true), (4, 1, false)]);
}

#[test]
fn a_post_binds_its_sender_and_has_a_part_for_each_party_or_none() {
    let mut world = small(4);
    let post = |world: &World, parts: usize| {
        Draft { sender: 1, step: 1, context: [0; DIGEST], body: vec![5], parts: vec![vec![1]; parts] }
            .seal(world)
    };
    let read = |world: &World, replies: &[Vec<u8>], reader: u16| {
        let incoming = log::deliver(replies, 1);
        log::read(4, &world.setup.keys, &[0; DIGEST], 1, reader, &incoming).unwrap()
    };
    for parts in 0..6 {
        let posts = read(&world, &[post(&world, parts)], 4);
        assert_eq!(posts[0].body.to - posts[0].body.from, (parts % 4 == 0) as usize);
    }
    // Party 2 lists the key of party 1, and still cannot pass its post off as its own.
    world.listings[1] = world.listings[0].clone();
    world.setup = varve::Setup::new(&[0; 32], SMALL, &world.listings).unwrap();
    assert_eq!(read(&world, &[post(&world, 0), post(&world, 0)], 1).len(), 1);
}

#[test]
fn nobody_deals_among_fewer_than_t_members() {
    for (late, deals) in [(first(2), 5), (first(3), 0)] {
        let mut count = 0;
        run(&small(7), &late, &mut With::edit(&all_but(7, &[]), Step::Deal, |_| count += 1));
        assert_eq!(count, deals);
    }
}

#[test]
fn the_echo_follows_each_counted_post() {
    let world = small(4);
    let echo = |extra: usize| {
        let mut context = [0; DIGEST];
        let mut faults = With::change(|d| {
            if d.step == Step::Echo as u8 {
                context = d.context;
            }
            let hit = d.step == Step::Deal as u8 && d.sender == 1;
            if hit {
                redeal(&world, &[1, 2, 3, 4], d, |parts| parts[0] = vec![0; extra]);
            }
            hit
        });
        run(&world, &[], &mut faults);
        drop(faults);
        context
    };
    assert!(echo(0) == echo(0) && echo(0) != echo(1) && echo(1) != [0; DIGEST]);
}

/// The listed parties complain on dealer n. It gives the table and the byte length of the dealer's answer.
fn complain(n: usize, liars: &[u16], spoil: impl Fn(&mut Draft)) -> (Table, usize) {
    let (world, answered) = (small(n), RefCell::new(0));
    let mut faults = With::change(|d| {
        if d.step == Step::Answer as u8 && d.sender == n as u16 {
            *answered.borrow_mut() = d.body.len();
        }
        let hit = d.step == Step::State as u8 && liars.contains(&d.sender);
        if hit {
            say(d, n - 1, COMPLAINT);
            spoil(d);
        }
        hit
    });
    let done = run(&world, &[], &mut faults);
    drop(faults);
    (one_table(&world, done, &all_but(n, &[]), &all_but(n, &[])), answered.into_inner())
}

#[test]
fn false_complaints_are_answered_up_to_f() {
    for n in [4, 7, 10] {
        let f = (n - 1) / 3;
        // Parties 1 to f are streamed by dealer n, and party f + 1 is not.
        for liars in [first(f), vec![f as u16 + 1]] {
            let (table, answered) = complain(n, &liars, |_| ());
            assert_eq!(table.head.dealers, all_but(n, &[]));
            assert!(answered >= 37 * liars.len());
        }
        let (table, answered) = complain(n, &first(f + 1), |_| ());
        assert_eq!((table.head.dealers, answered), (all_but(n, &[n as u16]), 0));
        let (table, answered) = complain(n, &[1], |d| *d.body.last_mut().unwrap() ^= 1);
        assert_eq!((table.head.dealers, answered), (all_but(n, &[]), 0), "a complaint on another post");
    }
}

#[test]
fn a_false_answer_leaves_the_complaint_standing() {
    let spoils: [fn(&mut Vec<u8>); 6] =
        [|_| (), |b| b[0] = 3, |b| b[1] ^= 1, |b| bump(&mut b[37..], 0), |b| b.truncate(36), |b| b[33] ^= 1];
    for (k, spoil) in spoils.into_iter().enumerate() {
        let world = small(7);
        let mut faults = With::change(|d| {
            let complains = d.step == Step::State as u8 && d.sender == 4;
            let answers = d.step == Step::Answer as u8 && d.sender == 1;
            if complains {
                say(d, 0, COMPLAINT);
            }
            if answers {
                spoil(&mut d.body);
            }
            complains || answers
        });
        let done = run(&world, &[], &mut faults);
        let table = one_table(&world, done, &all_but(7, &[]), &all_but(7, &[]));
        assert_eq!(table.head.dealers, all_but(7, if k == 0 { &[] } else { &[1] }));
    }
}

#[test]
fn a_part_that_did_not_come_draws_no_complaint() {
    let world = small(7);
    let (mut verdict, mut answer) = (None, 0);
    let mut faults = With::change(|d| {
        if d.step == Step::State as u8 && d.sender == 6 {
            verdict = Some(d.body[0]);
        }
        if d.step == Step::Answer as u8 && d.sender == 1 {
            answer = d.body.len();
        }
        false
    });
    // Only party 6 gets a part that fails its signed digest, so it says nothing, and nothing is opened.
    faults.show = Box::new(|_, reader, replies| {
        let mut replies = replies.to_vec();
        let deal = reader == 6 && replies[0][4] == Step::Deal as u8;
        deal.then(|| {
            let end = replies[0].len() - Draft::of(1, [0; DIGEST], &replies[0]).parts[6].len() - 9;
            replies[0][end] ^= 1;
            replies
        })
    });
    let done = run(&world, &[], &mut faults);
    drop(faults);
    assert_eq!((verdict, answer), (Some(NOTHING), 0));
    assert!(!has_tails(done[5].as_ref().unwrap()), "it lacks a point, and abstains");
    one_table(&world, done, &all_but(7, &[]), &all_but(7, &[]));
}

#[test]
fn a_dealer_needs_t_goods() {
    for (mute, counts) in [(first(2), true), (first(3), false)] {
        let world = small(7);
        let done = run(&world, &[], &mut With::edit(&mute, Step::State, |d| say(d, 6, NOTHING)));
        let table = one_table(&world, done, &all_but(7, &[]), &all_but(7, &[]));
        assert_eq!(table.head.dealers.contains(&7), counts);
    }
    // The goods of parties that did not join do not count.
    for (member, counts) in [(true, true), (false, false)] {
        let world = small(7);
        let good = RefCell::new(None);
        let mut faults = With::change(|d| {
            let hit = d.step == Step::State as u8 && d.sender <= 2;
            if hit {
                *good.borrow_mut() = Some((d.context, d.body.clone()));
                say(d, 5, NOTHING);
            }
            hit
        });
        faults.show = Box::new(|world, _, replies| {
            let (context, body) = good.borrow().clone().filter(|_| replies[2][4] == Step::State as u8)?;
            assert_eq!(body[(1 + DIGEST) * 5], GOOD);
            let sender = if member { 1 } else { 7 };
            let mut replies = replies.to_vec();
            let draft = Draft { sender, step: Step::State as u8, context, body, parts: Vec::new() };
            replies[sender as usize - 1] = draft.seal(world);
            Some(replies)
        });
        let done = run(&world, &[7], &mut faults);
        let table = one_table(&world, done, &all_but(7, &[7]), &all_but(7, &[]));
        assert_eq!(table.head.dealers.contains(&6), counts);
    }
}

#[test]
fn an_answered_complaint_is_no_good() {
    for (mute, counts) in [(0, true), (3, false)] {
        let world = small(7);
        let mut faults = With::edit(&[1, 2, 3], Step::State, |d| {
            say(
                d,
                6,
                if d.sender == mute {
                    NOTHING
                } else if d.sender < 3 {
                    COMPLAINT
                } else {
                    GOOD
                },
            )
        });
        let done = run(&world, &[], &mut faults);
        let table = one_table(&world, done, &all_but(7, &[]), &all_but(7, &[]));
        assert_eq!(table.head.dealers.contains(&7), counts);
    }
}

#[test]
fn a_lasting_key_signs_no_post_inside_the_session() {
    for lasting in [false, true] {
        let (world, echo) = (small(4), RefCell::new([0; DIGEST]));
        let mut faults = With::change(|d| {
            *echo.borrow_mut() = d.context;
            false
        });
        faults.show = Box::new(|world, _, replies| {
            let (step, mut replies) = (Step::Echo as u8, replies.to_vec());
            (replies[0][4] == step).then(|| {
                let key = world.of(1).signing_key();
                if lasting {
                    replies[0] = log::seal(key, 1, &echo.borrow(), step, &[], &[], &[0; 32]).unwrap();
                }
                replies[1].clear();
                replies
            })
        });
        assert_eq!(run(&world, &[], &mut faults)[2].is_some(), !lasting);
    }
}

#[test]
fn a_post_that_withholds_a_part_is_not_admitted() {
    for spoil in [false, true] {
        let (world, mut meter) = (small(7), Meter::new(7));
        meter.tamper(move |hop, mut message| {
            if spoil && hop.from_party && hop.party == 0 && message[4] == Step::Deal as u8 {
                *message.last_mut().unwrap() ^= 1;
            }
            Some(message)
        });
        let done = session(&mut meter, &world, &[], &mut Calm);
        assert_eq!(meter.of(Phase::Offline).rounds, if spoil { 9 } else { 8 }, "no round of answers");
        let table = one_table(&world, done, &all_but(7, &[]), &all_but(7, &[]));
        assert_eq!(table.head.dealers.contains(&1), !spoil);
    }
}

#[test]
fn a_missing_party_votes_beside_false_files() {
    let (world, n) = (small(10), 10);
    let mask = world.setup.plan.mask_at(1);
    type Spoil<'a> = &'a dyn Fn(&mut Vec<u8>);
    let spoils: [(Spoil, bool); 6] = [
        (&|b| b[5] ^= 1, true),
        (&|b| bump(&mut b[CAPSULE..], 0), true),
        (&|b| bump(&mut b[CAPSULE..], mask + mask % 2), true),
        (&|b| b.push(0), false),
        (&|b| b.clear(), false),
        (&|b| b[CAPSULE + 1] |= 15, false),
    ];
    for (spoil, listed) in spoils {
        let done = run(&world, &[10], &mut With::edit(&[1, 2], Step::File, |d| spoil(&mut d.body)));
        let table = one_table(&world, done, &all_but(n, &[10]), &all_but(n, &[]));
        assert_eq!(table.head.helpers, if listed { first(7) } else { (3..=9).collect() });
        let named = field_of(&world, &table, 10, 1).unwrap()[0];
        assert_eq!(named, 0b0011_1100, "helpers 3 to 6");
    }
    let done = run(&world, &[10], &mut Calm);
    let table = one_table(&world, done, &all_but(n, &[10]), &all_but(n, &[]));
    assert_eq!(field_of(&world, &table, 10, 1).unwrap()[0], 0b1111);
    let done = run(&world, &[10], &mut With::edit(&[1, 2, 3], Step::File, |d| d.body.clear()));
    assert!(done.iter().all(Option::is_none), "fewer than 2f + 1 files");
}

/// The root when the listed parties add 1 to a value of their body and parts at one step.
fn with_false_points(world: &World, late: &[u16], liars: &[u16], step: Step, body: bool) -> Option<Vec<u8>> {
    let mut faults = With::edit(liars, step, |d| {
        let value = 2 * d.sender as usize;
        if body {
            bump(&mut d.body, value);
        } else {
            d.parts.iter_mut().filter(|part| !part.is_empty()).for_each(|part| bump(part, value));
        }
    });
    let (done, n) = (run(world, late, &mut faults), world.setup.n);
    done.iter()
        .any(Option::is_some)
        .then(|| one_table(world, done, &all_but(n, late), &all_but(n, &[])).root().to_vec())
}

#[test]
fn false_points_are_corrected_or_stop_the_session() {
    let places = [(Step::Coin, true), (Step::Spread, true), (Step::Spread, false), (Step::Gather, true)];
    for (n, late) in [(4, vec![]), (7, vec![]), (7, vec![7]), (10, vec![9])] {
        let world = small(n);
        let borne = world.setup.f - late.len();
        let root = with_false_points(&world, &late, &[], Step::Coin, true);
        assert!(root.is_some());
        for (step, body) in places {
            if late.is_empty() && (step, body) == (Step::Spread, true) {
                continue;
            }
            assert_eq!(with_false_points(&world, &late, &first(borne), step, body), root);
            assert_eq!(with_false_points(&world, &late, &first(borne + 1), step, body), None);
        }
    }
}

#[test]
fn f_parties_may_fall_silent_at_any_step() {
    for n in [4, 7] {
        let (world, f) = (small(n), (n - 1) / 3);
        for step in STEPS {
            for (count, lives) in [(f, true), (f + 1, false)] {
                let mut faults = With::nothing();
                faults.silent = Box::new(|sender, at| sender as usize <= count && at >= step as u8);
                let done = run(&world, &[], &mut faults);
                if lives {
                    one_table(&world, done, &all_but(n, &first(f)), &all_but(n, &[]));
                } else {
                    assert!(done.iter().all(Option::is_none));
                }
            }
        }
    }
}

#[test]
fn a_join_needs_a_valid_key() {
    let world = small(4);
    for (spoil, member) in [(0u8, true), (0xff, false)] {
        let mut faults = With::edit(&[1], Step::Join, |d| d.body[..3].iter_mut().for_each(|b| *b |= spoil));
        let done = run(&world, &[], &mut faults);
        let table = one_table(&world, done, &[2, 3, 4], &all_but(4, &[]));
        assert_eq!(table.head.dealers.contains(&1), member);
    }
}

fn mutate(rng: &mut Rng, bytes: &mut Vec<u8>) {
    let at = rng.below(bytes.len() + 1);
    match rng.below(5) {
        0 => bytes.truncate(at),
        1 => bytes.insert(at, rng.next() as u8),
        2 if at < bytes.len() => bytes[at] = rng.next() as u8,
        3 if bytes.len() > 8 => bytes[rng.below(8)] ^= 1 << rng.below(8),
        _ if at < bytes.len() => bytes[at] ^= 1 << rng.below(8),
        _ => (),
    }
}

#[test]
fn a_corrupt_party_may_sign_any_bytes() {
    let (world, mut rng) = (small(7), Rng(11));
    for turn in 0..120 {
        let step = STEPS[turn % 10];
        let mut faults = With::change(|d| {
            let complains = d.step == Step::State as u8 && d.sender == 1 && step == Step::Answer;
            if complains {
                say(d, 1, COMPLAINT);
            }
            let hit = d.step == step as u8 && d.sender == 2;
            if hit {
                match (d.parts.len(), rng.below(4)) {
                    (0, 0) => d.parts = vec![vec![1; 9]; 1 + rng.below(8)],
                    (7, 0) => d.parts.truncate(rng.below(7)),
                    (7, 1 | 2) => mutate(&mut rng.clone(), &mut d.parts[rng.below(7)]),
                    _ => mutate(&mut rng, &mut d.body),
                }
            }
            hit || complains
        });
        let late: &[u16] = if step == Step::Answer { &[] } else { &[7] };
        let done = run(&world, late, &mut faults);
        one_table(&world, done, &[3, 4, 5, 6], &all_but(7, &[2]));
    }
}

#[test]
fn a_coordinator_may_deliver_any_bytes() {
    let world = small(4);
    let root = run(&world, &[], &mut Calm)[0].as_ref().unwrap().table.root();
    let mut stopped = 0;
    for turn in 0..200u64 {
        let (mut meter, mut rng) = (Meter::new(4), Rng(turn + 1));
        meter.tamper(move |hop, mut message| {
            if !hop.from_party && hop.party == 0 && hop.step == 1 + turn as usize % 8 {
                mutate(&mut rng, &mut message);
            }
            Some(message)
        });
        let done = session(&mut meter, &world, &[], &mut Calm);
        stopped += done[0].is_none() as usize;
        let ended: Vec<_> = done.iter().flatten().map(|d| d.table.root()).collect();
        assert!(ended.iter().all(|r| *r == ended[0]));
        assert!(done[0].is_none() || ended[0] == root);
    }
    assert!(stopped > 0 && stopped < 200);
}

#[test]
fn a_member_holds_no_secret_of_the_session_after_its_last_opening() {
    let world = small(4);
    let new = |j: u16| varve::Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut members: Vec<_> = (1..=3).map(new).collect();
    let mut replies = vec![Vec::new(); 4];
    while members[0].posted().0 != Some(Step::Show) {
        let read = |j: u16| varve::log::deliver(&replies, j);
        let next = |(j, m): (u16, &mut varve::Member)| m.round(&world.setup, world.of(j), &read(j)).unwrap();
        replies = (1..).zip(&mut members).map(next).chain([Vec::new()]).collect();
        assert_eq!(members[0].erased(), matches!(members[0].posted().0, Some(Step::Gather | Step::Show)));
    }
}

#[test]
fn a_new_process_does_not_act_under_the_join_of_an_earlier_one() {
    let world = small(4);
    let new = |j: u16, fresh: &[u8; 32]| varve::Member::at(&world.setup, world.of(j), j, fresh).unwrap();
    let join = |j: u16| new(j, &world.fresh[j as usize - 1]).round(&world.setup, world.of(j), &[]).unwrap();
    let joins = varve::log::deliver(&(1..=4).map(join).collect::<Vec<_>>(), 1);
    for (fresh, acts) in [(world.fresh[0], true), ([9; 32], false)] {
        let mut member = new(1, &fresh);
        member.round(&world.setup, world.of(1), &[]).unwrap();
        assert_eq!(member.round(&world.setup, world.of(1), &joins).is_ok(), acts);
    }
}

#[test]
fn a_reader_outside_the_committee_is_refused() {
    let world = small(4);
    let read = |reader| log::read(4, &world.setup.keys, &[0; DIGEST], 1, reader, &[]).is_ok();
    assert!(read(1) && read(4) && !read(0) && !read(5));
}

#[test]
fn a_file_with_parts_is_not_listed() {
    for (parts, helpers) in [(0, [1, 2, 3, 4, 5]), (7, [2, 3, 4, 5, 6])] {
        let mut faults = With::edit(&[1], Step::File, |d| d.parts = vec![Vec::new(); parts]);
        let table = run(&small(7), &[7], &mut faults).swap_remove(1).unwrap().table;
        assert_eq!(table.head.helpers, helpers);
    }
}

#[test]
fn a_statement_of_nothing_holds_no_digest() {
    let mut said = Vec::new();
    let mut faults = With::change(|d| {
        said.extend(
            (d.sender == 4 && d.step == Step::State as u8).then(|| d.body[..2 * (1 + DIGEST)].to_vec()),
        );
        false
    });
    faults.show = Box::new(|_, reader, replies| {
        let mut other = replies.to_vec();
        if reader == 4 && replies[0][4] == Step::Deal as u8 {
            *other[0].last_mut().unwrap() ^= 1;
        }
        Some(other)
    });
    run(&small(4), &[], &mut faults);
    drop(faults);
    assert!(said[0][..1 + DIGEST] == [0; 1 + DIGEST] && said[0][2 + DIGEST..] != [0; DIGEST]);
}

#[test]
fn a_byte_after_a_reply_or_a_statement_is_refused() {
    let world = small(4);
    let reply = Draft { sender: 1, step: 1, context: [0; DIGEST], body: vec![5], parts: vec![vec![1]; 4] }
        .seal(&world);
    assert!(log::whole(&reply) && !log::whole(&[&reply[..], &[0]].concat()));
    for (more, ends) in [(0, true), (1, false)] {
        let mut faults = With::edit(&[1], Step::State, |d| d.body.extend(vec![0; more]));
        assert_eq!(run(&world, &[4], &mut faults)[1].is_some(), ends);
    }
}
