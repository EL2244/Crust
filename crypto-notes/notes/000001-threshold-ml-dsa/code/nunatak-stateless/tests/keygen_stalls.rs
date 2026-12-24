//! Plays in which a coordinator could wait for ever: a member of the windows that is held at its hello, final states
//! that the coordinator has not seen, a mark in a repair, a late hello, and a certificate of a coordinator that was
//! named later. Each runs beside a twin without the move; tests/drive says when a play ends well.
mod common;
mod drive;

use common::taking_over;
use drive::*;
use nunatak_stateless::Abort;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::wire::{Reply, Request};

fn is_list(r: &Request) -> bool {
    matches!(r, Request::List { .. })
}

fn is_final(r: &Request) -> bool {
    matches!(r, Request::Final { .. })
}

/// The play ends well, within a few rounds.
fn ends(d: &mut Drive, corrupt: usize, hook: Hook, play: &str) {
    d.most_lists = 3;
    let outcome = d.settle(corrupt, hook);
    assert!(outcome.is_ok() && d.rounds <= 60, "{play}: {outcome:?}, {}", d.summary());
}

/// A reply of party c, with no item for one party if it is a dealing.
fn without_item(c: usize, to: usize, reply: Reply) -> Result<Reply, Abort> {
    match reply {
        Reply::Deal(mut d) => {
            d.items.retain(|i| i.to != to);
            d.resign(&secret(c), &ids(), &pi())?;
            Ok(Reply::Deal(d))
        }
        other => Ok(other),
    }
}

/// Parties 1 and 2 hold their final states.
fn both_signed(parties: &[Party]) -> bool {
    (1..3).all(|i| parties[i].disk().last.is_some())
}

/// Party c answers its first list with a want of bytes if missing holds, and is silent from then on. It deals no
/// item to no_item, and the first list to late is lost.
fn sulking(
    c: usize,
    missing: bool,
    no_item: Option<usize>,
    late: Option<usize>,
) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let (mut quit, mut lost) = (false, false);
    move |p, m, parties| {
        let q = bare(m)?;
        if p == c && (quit || is_list(&q)) {
            let first = !quit;
            quit = true;
            return if first && missing {
                named(p, m, Reply::Missing(vec![(0, 1)]))
            } else {
                Err(Abort::Link)
            };
        }
        if p == c {
            return match Reply::decode_named(&parties[p].answer(m)?)?.1 {
                Reply::Marks { .. } => named(p, m, Reply::Marks { mark: None, commits: None, last: None }),
                r => named(p, m, without_item(c, no_item.unwrap_or(c), r)?),
            };
        }
        if Some(p) == late && is_list(&q) && !lost {
            lost = true;
            return Err(Abort::Link);
        }
        parties[p].answer(m)
    }
}

#[test]
fn a_member_of_the_windows_that_is_silent_at_its_hello_is_left_out() {
    for missing in [true, false] {
        ends(&mut Drive::new(&[]), 0, &mut sulking(0, missing, Some(3), None), "a listed dealer");
        ends(&mut Drive::new(&[]), 3, &mut sulking(3, missing, None, Some(1)), "beside a late list");
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|p, r| (p == 3 && *r != Request::Start) || is_final(r)), is_final);
        assert!((1..3).all(|i| d.parties[i].disk().committed.is_some()) && !both_signed(&d.parties));
        d.take_over();
        ends(&mut d, 0, &mut sulking(0, missing, Some(3), None), "after the key was opened");
    }
}

#[test]
fn a_member_of_the_windows_that_draws_anew_and_deals_nothing_is_left_out() {
    for newer in [true, false] {
        let mut d = Drive::new(&[]);
        let purpose = d.purpose.clone();
        let (mut state, mut lost) = (0, false);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let q = bare(m)?;
            if p == 3 && state == 0 && is_list(&q) {
                state = 1;
                return named(p, m, Reply::Missing(vec![(0, 1)]));
            }
            if p == 3 && state == 1 && q == Request::Start {
                state = 2;
                if newer {
                    redraw(&purpose, 3, 1, 9, parties);
                }
                return parties[3].answer(m);
            }
            if (p == 3 && state > 0) || (p == 1 && is_list(&q) && !std::mem::replace(&mut lost, true)) {
                return Err(Abort::Link);
            }
            parties[p].answer(m)
        };
        ends(&mut d, 3, &mut hook, "a new draw");
    }
}

/// The replaced coordinator ends parties 1 and 2 after they showed their marks to the new one. Party 3 then loses
/// its writes, and party 0 is silent, so part B cannot run again.
#[test]
fn final_states_written_behind_a_new_coordinator_are_found() {
    for lost in [true, false] {
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|_, r| is_final(r)), is_final);
        let mut other = taking_over(&d.purpose, 1);
        std::mem::swap(&mut d.c, &mut other);
        d.step(&mut ask);
        std::mem::swap(&mut d.c, &mut other);
        d.step(&mut dropping(|p, _| p == 0 || p == 3));
        assert!(both_signed(&d.parties));
        std::mem::swap(&mut d.c, &mut other);
        if lost {
            lose(&d.purpose, 3, &mut d.parties);
        }
        ends(&mut d, 0, &mut dropping(|p, _| p == 0), "behind a new coordinator");
    }
}

/// How party 0 cheats while final states go unseen.
#[derive(Clone, Copy, PartialEq)]
enum Cheat {
    /// It is silent from the start.
    Silent,
    /// It complains of party 3's MAC in a whole Final request, if one comes.
    Complains,
    /// Its MACs on ends for party 1 are false, so that party 1 needs those of party 3.
    FalseEnds,
}

/// Parties 1 and 2 write their final states, some replies of party 1 are lost, and party 3 loses its writes or
/// draws anew as it is asked to sign. Party 0 takes no Final step, and is silent once it has complained.
fn unseen(cheat: Cheat, draws: bool, late: usize) {
    let mut d = Drive::new(&[]);
    let purpose = d.purpose.clone();
    let (mut once, mut lost, mut quit) = (true, 0, cheat == Cheat::Silent);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        let q = bare(m)?;
        if p == 0 && (quit || is_final(&q)) {
            if common::kind(m) == 16 && cheat == Cheat::Complains && !std::mem::replace(&mut quit, true) {
                return named(p, m, Reply::Complain(vec![3]));
            }
            return Err(Abort::Link);
        }
        if p == 3 && is_final(&q) && std::mem::replace(&mut once, false) {
            assert!(both_signed(parties));
            if draws { redraw(&purpose, 3, 1, 5, parties) } else { lose(&purpose, 3, parties) }
        }
        let out = parties[p].answer(m)?;
        if p == 1 && is_final(&q) && lost < late {
            lost += 1;
            return Err(Abort::Link);
        }
        match Reply::decode_named(&out)?.1 {
            Reply::Ends { ends, mut tags } if p == 0 && cheat == Cheat::FalseEnds => {
                tags[1] = [0; 32];
                named(p, m, Reply::Ends { ends, tags })
            }
            _ => Ok(out),
        }
    };
    ends(&mut d, 0, &mut hook, &format!("draws {draws}, {late} replies lost"));
}

#[test]
fn final_states_whose_replies_were_lost_are_found() {
    for late in [0, 2, 4] {
        unseen(Cheat::Silent, true, late);
        unseen(Cheat::Complains, false, late);
        unseen(Cheat::FalseEnds, true, late);
    }
}

/// The first certificate reaches party 0 alone. The next coordinator finishes another list with the others, and in
/// a repair party 3 shows party 0's old mark as its own.
#[test]
fn a_mark_in_a_repair_does_not_move_a_list_with_its_commits() {
    for shows in [true, false] {
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|p, r| p != 0 && is_commit(r)), is_commit);
        let shown = d.parties[0].answer(&Request::Marks.encode()).unwrap();
        let Reply::Marks { mark, .. } = Reply::decode_named(&shown).unwrap().1 else { panic!("marks") };
        assert!(mark.is_some());
        d.take_over();
        d.until(&mut dropping(|p, _| p == 0), is_commit);
        d.run(&mut dropping(|p, r| p == 0 && *r != Request::Marks));
        assert!((1..4).all(|i| d.parties[i].stored().is_some()));
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match p {
            3 if shows => named(p, m, Reply::Marks { mark: mark.clone(), commits: None, last: None }),
            3 => Err(Abort::Link),
            _ => parties[p].answer(m),
        };
        d.rounds = 0;
        ends(&mut d, 3, &mut hook, "a mark in a repair");
        assert!(d.c.published().is_some());
    }
}

/// Party 0 deals no item to party 3, so all forwards to it are given. After party 3 drew anew, its first hello comes
/// under the name of the present request, as if it had answered just before the draw.
#[test]
fn a_late_hello_does_not_hide_a_new_draw() {
    for stale in [true, false] {
        let mut d = Drive::new(&[]);
        let purpose = d.purpose.clone();
        let (mut once, mut held, mut starts) = (true, None, 0);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            let q = bare(m)?;
            if p == 0 {
                if !once || !matches!(q, Request::Start | Request::Hellos(_)) {
                    return Err(Abort::Link);
                }
                return named(p, m, without_item(0, 3, Reply::decode_named(&parties[p].answer(m)?)?.1)?);
            }
            if p == 3 && q == Request::Start {
                starts += 1;
                if starts == 1 {
                    held = parties[3].answer(m).ok();
                    return Err(Abort::Link);
                }
                if !once && let Some(old) = held.take() {
                    return if stale { renamed(p, m, &old) } else { Err(Abort::Link) };
                }
            }
            if p == 3 && is_final(&q) && std::mem::replace(&mut once, false) {
                assert!(both_signed(parties));
                redraw(&purpose, 3, 1, 5, parties);
            }
            parties[p].answer(m)
        };
        ends(&mut d, 0, &mut hook, "a late hello");
    }
}

/// The first coordinator lists and is slow. A second one opens the cubes on another list and stops. The first goes
/// on as it is, or restarts with all names.
#[test]
fn commits_count_beside_a_mark_of_a_coordinator_that_was_named_later() {
    for knows in [false, true] {
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|_, r| is_list(r)), is_list);
        let disk = d.disk.clone();
        let mut other = taking_over(&d.purpose, 1);
        std::mem::swap(&mut d.c, &mut other);
        d.log.clear();
        d.until(&mut dropping(|p, _| p == 0), is_key);
        std::mem::swap(&mut d.c, &mut other);
        if knows {
            d.disk = disk;
            d.restart_coordinator();
        }
        ends(&mut d, 3, &mut dropping(|p, _| p == 3), "a later name");
    }
}

/// Party 3 is silent. Parties 0 and 2 sign, listed dealer 1 draws anew, and some replies of party 0 are lost, so
/// that its last forward and party 1's want of bytes can fall in one round.
#[test]
fn a_forward_and_a_want_of_bytes_in_one_round_lead_to_a_repair() {
    for late in [0, 4, 6] {
        let mut d = Drive::new(&[]);
        let purpose = d.purpose.clone();
        let (mut state, mut seen) = (0, 0);
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
            if p == 3 || (p == 1 && state == 0 && is_final(&bare(m)?)) {
                state += (p == 1) as usize;
                return Err(Abort::Link);
            }
            if p == 1 && state == 1 {
                state = 2;
                redraw(&purpose, 1, 1, 5, parties);
            }
            let out = parties[p].answer(m);
            seen += (p == 0 && state == 2) as usize;
            if p == 0 && seen > 2 && seen <= 2 + late { Err(Abort::Link) } else { out }
        };
        ends(&mut d, 3, &mut hook, &format!("{late} replies lost"));
    }
}

/// Party 3 runs the opening of t ahead of the coordinator, so that party 0 signs with it, and gives the marks that
/// show both signatures.
fn ahead(key: &[(usize, Request, Option<Reply>)], parties: &mut [Party]) -> Reply {
    let mut say =
        |p: usize, r: &Request| Reply::decode_named(&parties[p].answer(&r.encode()).unwrap()).unwrap().1;
    let (mut values, mut tags) = (Vec::new(), [[[0u8; 32]; 4]; 4]);
    let cubes = |i: usize| match key.iter().rfind(|x| x.0 == i && is_cubes(&x.1)) {
        Some((_, _, Some(Reply::Vector { values, tags }))) => (values.clone(), *tags),
        _ => panic!("a vector of the cubes"),
    };
    for p in [0, 1, 3] {
        let request = Request::Key { vector: (2, cubes(2).0), tags: [0, 1, 2, 3].map(|i| cubes(i).1[p]) };
        let Reply::Vector { values: t, tags: made } = say(p, &request) else { panic!("a vector of t") };
        (values, tags[p]) = (if p == 1 { t } else { values }, made);
    }
    let mut finals = Vec::new();
    for p in [0, 3] {
        let request = Request::Final { vector: (1, values.clone()), tags: tags.map(|made| made[p]) };
        let Reply::Final { sig, .. } = say(p, &request) else { panic!("a final signature") };
        finals.push((p, sig));
    }
    let Reply::Marks { commits, last: Some((list, replies, _)), .. } = say(3, &Request::Marks) else {
        panic!("a final state")
    };
    Reply::Marks { mark: None, commits, last: Some((list, replies, finals)) }
}

/// Party 3 shows two final signatures in the round of the opening of t, and drops party 0's view, so that two
/// vectors of t come and fit no line.
#[test]
fn final_signatures_shown_before_t_is_fitted_lead_to_a_repair() {
    for drops in [true, false] {
        let mut d = Drive::new(&[]);
        d.until(&mut ask, is_cubes);
        let mut shown = Some(ahead(&d.log, &mut d.parties));
        if drops {
            restart(&d.purpose, 0, &mut d.parties);
        }
        let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match p {
            3 => named(p, m, shown.take().ok_or(Abort::Link)?),
            _ => parties[p].answer(m),
        };
        ends(&mut d, 3, &mut hook, "signatures ahead");
    }
}

/// Party c is silent from its proof on. Another named coordinator ends two honest parties, and party l then loses
/// its writes, so the first coordinator's windows swing between c and l.
#[test]
fn final_states_are_found_while_windows_swing() {
    let is_prove = |r: &Request| matches!(r, Request::Prove { .. });
    for (c, l, lost) in [(0, 3, true), (3, 1, true), (0, 3, false)] {
        let mut d = Drive::new(&[]);
        d.until(&mut dropping(|p, r| p == c && is_prove(r)), is_prove);
        let first = std::mem::replace(&mut d.c, taking_over(&d.purpose, 2));
        d.log.clear();
        d.until(&mut dropping(|p, r| p == c || (p == l && is_final(r))), is_final);
        d.c = first;
        if lost {
            lose(&d.purpose, l, &mut d.parties);
        }
        ends(&mut d, c, &mut dropping(|p, _| p == c), "windows swing");
    }
}
