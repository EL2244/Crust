//! What late binding adds. Each play fails under it, and passes in the bound form without it.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
use common::Source;
use common::bound::{Run, Signer, Step, bind_as, pool, ready_as};
use common::rig::small;
use glaze::draw::Draw;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use pingo::Abort::{Malformed, Refused, Test};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::lab::{Cheat, Lie};
use pingo::names::{self, CELLS, HASH, SD};
use pingo::params::{CELL, K, Q, ROWS, derive};
use pingo::relation::late::{LEAF, RADII, SIZES};
use pingo::wire::{self, Reader};
use pingo::{hash, nonce, seeds, stream};

fn passing(form: Form) -> Run {
    ready_as(form, 2, 2, Source::Middle(0))
}

fn xor(parts: &[&[u8]]) -> Vec<u8> {
    (0..32).map(|i| parts.iter().fold(0, |x, p| x ^ p[i])).collect()
}

/// The request and the reply of a step in a signer's log.
fn logged(s: &Signer, at: usize) -> (Vec<u8>, Vec<u8>) {
    let log = s.log.as_ref().unwrap();
    (log[at].1.clone(), log[at].2.clone())
}

/// The tag that a place sent toward another.
fn tag(run: &mut Run, from: usize, to: usize) -> Vec<u8> {
    let at = 32 * (to - usize::from(to > from));
    logged(run.at(from), 3).1[at..at + 32].to_vec()
}

/// A4. The echo needs the tag of each other signer, toward this one.
#[test]
fn the_echo_needs_each_tag() {
    let mut run = passing(Form::Late);
    let good = logged(run.at(1), 4).0;
    let toward: Vec<_> = [0, 2, 3, 4].map(|p| tag(&mut run, p, 1)).to_vec();
    let from: Vec<_> = [0, 2, 3, 4].map(|p| tag(&mut run, 1, p)).to_vec();
    assert_eq!(good, xor(&toward.iter().map(|t| &t[..]).collect::<Vec<_>>()));
    let tr = *run.coordinator.names()[2];
    let (key, mut want) = (&small()[0], vec![0; 32]);
    let input = names::input(&tr, &[key.set()[0], key.set()[1]]);
    stream::one("pingo/echo", &key.pairs[1], key.pair(1), &input).squeeze(&mut want);
    assert_eq!(toward[0], want);
    let mut with = |m: &[u8]| {
        let mut copy = run.at(1).copy_before(1);
        let out = copy.step(&Step::Echo, m).err();
        // A failed echo ends the pool.
        assert_eq!(copy.step(&Step::Commit, &[0, 0]).is_ok(), out.is_none());
        assert_eq!(copy.step(&Step::Echo, &good).err(), Some(Refused));
        out
    };
    assert_eq!(with(&good), None);
    for a in 0..4 {
        assert_eq!(with(&xor(&[&good, &toward[a]])), Some(Test));
        assert_eq!(with(&xor(&[&good, &toward[a], &from[a]])), Some(Test));
    }
    for at in [0, 17, 31] {
        let mut other = good.clone();
        other[at] ^= 0x80;
        assert_eq!(with(&other), Some(Test));
    }
    assert_eq!(with(&[0; 32]), Some(Test));
    assert_eq!(with(&good[..31]), Some(Malformed));
    assert_eq!(with(&[&good[..], &[0]].concat()), Some(Malformed));
}

/// A pool that waits for its echo takes no step of a block, and another step of the pool ends it.
#[test]
fn a_pool_waits_for_its_echo() {
    let mut run = passing(Form::Late);
    let (toss, echo) = (logged(run.at(1), 3).0, logged(run.at(1), 4).0);
    let mut waiting = run.at(1).copy_before(1);
    for step in [Step::Commit, common::bound::reveal(), Step::Score, Step::Prove, Step::Answer] {
        assert_eq!(waiting.step(&step, &[0, 0]).err(), Some(Refused));
    }
    assert!(waiting.pool.ahead(0).is_err() && waiting.pool.stored() == 0 && !waiting.pool.roots_due());
    assert!(waiting.step(&Step::Echo, &echo).is_ok() && waiting.step(&Step::Commit, &[0, 0]).is_ok());
    let steps = [
        Step::Start,
        Step::Coins,
        Step::Roots,
        Step::Listed,
        Step::Dealt(vec![0; 4]),
        Step::Toss,
        Step::Ready,
    ];
    for step in steps {
        let mut waiting = run.at(1).copy_before(1);
        assert_eq!(waiting.step(&step, &toss).err(), Some(Refused));
        assert_eq!(waiting.step(&Step::Echo, &echo).err(), Some(Refused));
    }
    let mut early = run.at(1).copy_before(2);
    assert_eq!(early.step(&Step::Echo, &echo).err(), Some(Refused));
    assert_eq!(early.step(&Step::Ready, &toss).err(), Some(Refused));
    let tags: Vec<_> = (0..5).map(|p| logged(run.at(p), 3).1).collect();
    assert!(run.coordinator.echoed(&tags).is_ok());
    assert_eq!(run.coordinator.echoed(&tags[1..]).err(), Some(Malformed));
    let mut bound = passing(Form::Bound);
    assert_eq!(bound.coordinator.echoed(&tags).err(), Some(Refused));
    assert!(logged(bound.at(1), 3).1.is_empty());
}

/// A drop at a pool that waits changes nothing, and after the echo it uses the block up.
#[test]
fn a_drop_reaches_a_ready_pool_alone() {
    let mut run = passing(Form::Late);
    let (echo, mut waiting) = (logged(run.at(1), 4).0, run.at(1).copy_before(1));
    waiting.pool.close(0);
    assert!(waiting.step(&Step::Echo, &echo).is_ok() && waiting.step(&Step::Commit, &[0, 0]).is_ok());
    waiting.pool.close(1);
    assert_eq!(waiting.step(&Step::Commit, &[1, 0]).err(), Some(Refused));
    assert!(run.at(1).step(&Step::Commit, &[1, 0]).is_ok());
}

/// A4. The coordinator shows the places 0 and 1 a false polynomial through both their points. The place 3 is corrupt.
/// They never become ready, while in the bound form they commit on the false toss.
#[test]
fn a_false_toss_makes_nobody_ready() {
    for form in [Form::Bound, Form::Late] {
        let mut run = passing(form);
        let mut toss = logged(run.at(0), 3).0;
        let read = |c: usize| Reader::new(&toss[32 * c..]).field().unwrap();
        // Add (x - 1)(x - 2).
        let moved = [read(0) + Fe::small(2), read(1) - Fe::small(3), read(2) + Fe::ONE];
        toss = moved.map(|c| c.encode()).concat();
        let back = if form == Form::Late { 2 } else { 1 };
        let mut led: Vec<_> = (0..5).map(|p| run.at(p).copy_before(back)).collect();
        let tags: Vec<_> = (0..5).map(|p| led[p].step(&Step::Ready, &toss)).collect();
        assert!(tags[0].is_ok() && tags[1].is_ok() && tags[2..].iter().all(|t| *t == Err(Test)));
        if form == Form::Late {
            let (Step::Dealt(masked), lst) =
                (led[0].log.clone().unwrap()[1].0.clone(), run.coordinator.names()[1])
            else {
                panic!("the steps")
            };
            let tr = names::turn(lst, &pingo::engine::Coins { masked, digest: [0; 64] }, &toss);
            let forged = |from: usize| {
                let (key, mut out) = (&small()[from], vec![0; 32]);
                let input = names::input(&tr, &[key.set()[from], key.set()[0]]);
                stream::one("pingo/echo", &key.pairs[0], key.pair(0), &input).squeeze(&mut out);
                out
            };
            let one = tags[1].clone().unwrap();
            let (old, true_echo) = ([tag(&mut run, 2, 0), tag(&mut run, 4, 0)], logged(run.at(0), 4).0);
            assert_eq!(one[..32], forged(1));
            let known = xor(&[&one, &forged(3)]);
            for sum in [known.clone(), xor(&[&known, &old[0], &old[1]]), true_echo] {
                assert_eq!(led[0].copy().step(&Step::Echo, &sum).err(), Some(Test));
            }
            // With the keys of all other signers, the echo passes.
            assert!(led[0].copy().step(&Step::Echo, &xor(&[&known, &forged(2), &forged(4)])).is_ok());
        }
        assert_eq!(led[0].step(&Step::Commit, &[0, 0]).is_ok(), form == Form::Bound);
    }
}

/// A3. A signer picks a smaller radius once it knows the challenge. This moves its score, and opens all locks in the
/// bound form. Under late binding it opens none. With the new radius in its list of radii it misses its leaf, and it
/// passes again only if nobody tests paths.
#[test]
fn a_late_radius_opens_no_lock() {
    let lie = Lie::Radius(3);
    let numbered = |form, number| {
        let (keys, layout) = (bind_as(small(), form), Layout { blocks: 1, attempts: 1 });
        pool(&mut Meter::new(7), &keys, layout, Source::Middle(0), Seeds::Fixed("rig"), number, true).unwrap()
    };
    // The score at a place, if the attempt passes.
    let score = |form, (number, place): (u64, usize), lie| {
        let mut run = numbered(form, number);
        run.at(place).pool.cheat(Cheat { lie, ..Cheat::default() });
        let (mut s, sent) = run.scored(0);
        let called = run.coordinator.scored_from(&mut s, &sent, 0).unwrap();
        called.map(|_| u16::from_le_bytes([sent[place][0], sent[place][1]]))
    };
    let play = |form, relist, no_paths| {
        let moves = |&at: &_| match (score(form, at, lie), score(form, at, Lie::None)) {
            (Some(x), Some(y)) => x.wrapping_sub(y).wrapping_add(8) & 8191 > 16,
            _ => false,
        };
        let (number, odd) =
            (0..32).map(|x| (x / 2, 1 + x as usize % 2)).find(moves).expect("a move of over 8 steps");
        let mut run = numbered(form, number);
        (0..5).for_each(|p| run.at(p).pool.cheat(Cheat { no_paths, ..Cheat::default() }));
        run.at(odd).pool.cheat(Cheat { lie, relist, no_paths, ..Cheat::default() });
        let (s, each) = run.before_answer(0);
        run.all(&Step::Answer, &each).map(|r| run.end(0, s, &r))
    };
    assert!(play(Form::Bound, false, false).unwrap().all());
    assert!(play(Form::Late, false, false).unwrap().none());
    assert_eq!(play(Form::Late, true, false).err(), Some(Test));
    assert!(play(Form::Late, true, true).unwrap().all());
}

/// A1. After a release the active signer at place 2 falls. Its store, the replies and t give the image of
/// the summed nonces of the other two, to within a short vector. The test sums them with their keys. Their
/// cells lie near this image in the bound form, and under late binding once the veils of place 2 are off.
#[test]
fn cells_show_no_image_before_a_fall() {
    for form in [Form::Bound, Form::Late] {
        let mut run = passing(form);
        let (s, each) = run.before_answer(0);
        let replies = run.all(&Step::Answer, &each).unwrap();
        let (vw, at) = (*s.view(), if form == Form::Late { 5 } else { 4 });
        assert!(run.end(0, s, &replies).signature.is_some());
        let (score, [pid, _, tr]) = (logged(run.at(0), at + 2).0, run.coordinator.names().map(|x| *x));
        let (c, mut cells, mut y) =
            (names::challenge(&each[0][4..4 + HASH]).0, vec![0; CELLS], [[0i64; 256]; 11]);
        for p in 0..2 {
            let (key, sent) = (&small()[p], logged(run.at(p), at).1);
            let sd = score[2 + SD * p..2 + SD * (p + 1)].try_into().unwrap();
            let pad = names::bound::commit(&pid, &tr, 0, key.set()[p], &sd, 2).1;
            let padded = wire::unpack(&sent[64..], 10, 2 * CELLS).unwrap();
            (0..CELLS).for_each(|x| cells[x] += (padded[x].wrapping_sub(pad[x]) & 1023) as i64);
            let values = wire::unpack(&replies[p][96..], 23, 1280).unwrap();
            let mut z: Vec<[u32; 256]> = values.chunks(256).map(|v| v.try_into().unwrap()).collect();
            let mut mask = stream::one("pingo/mask", &key.pairs[2], key.pair(2), &vw);
            names::shift(&mut mask, false, &mut z);
            let lock = key.seeds.locks(&vw, &[0, 1, 2]).own.unwrap();
            names::shift(&mut names::lock(&vw, key.set()[p], &lock), false, &mut z);
            for l in 0..5 {
                ring::sub_assign(&mut z[l], &ring::multiply(&c, &key.turns[0].as_ref().unwrap().share[l]));
                (0..256).for_each(|i| y[l][i] += z[l][i] as i64);
            }
        }
        let image = small()[0].group().public.image(&y);
        let near = |veil: &[[u32; 256]]| {
            let gap =
                |x: usize| image[x / 256][x % 256] as i64 - veil[x / 256][x % 256] as i64 - CELL * cells[x];
            (0..CELLS).filter(|&x| (gap(x) + (1 << 17)).rem_euclid(Q) < 1 << 18).count()
        };
        let veil =
            nonce::late::veil(&small()[2], &nonce::late::label(), &[0, 1, 2], &names::input(&pid, &[0, 0]));
        if form == Form::Late {
            assert!(near(&[[0; 256]; K]) < CELLS / 10 && near(&veil) == CELLS);
        } else {
            assert_eq!(near(&[[0; 256]; K]), CELLS);
        }
    }
}

/// The cells of each active signer lie near the image of its nonce under the veil of this block and attempt alone.
#[test]
fn a_veil_serves_one_attempt_of_one_block() {
    let mut run = passing(Form::Late);
    let (mut s, scores) = run.scored(1);
    let each = run.coordinator.scored_from(&mut s, &scores, 1).unwrap().unwrap().1;
    let sent = run.all(&Step::Prove, &each).unwrap();
    let each = run.coordinator.proved(&mut s, &sent).unwrap().unwrap();
    let replies = run.all(&Step::Answer, &each).unwrap();
    let (vw, actives, [pid, _, tr]) =
        (*s.view(), run.coordinator.actives(1), run.coordinator.names().map(|x| *x));
    let c = names::challenge(&each[0][4..4 + HASH]).0;
    for (slot, &p) in actives.iter().enumerate() {
        let (key, sent, score) = (&small()[p], logged(run.at(p), 5).1, logged(run.at(p), 7).0);
        let sd = score[2 + SD * slot..2 + SD * (slot + 1)].try_into().unwrap();
        let pad = names::bound::commit(&pid, &tr, 1, key.set()[p], &sd, 2).1;
        let padded = wire::unpack(&sent[64..], 10, 2 * CELLS).unwrap();
        let values = wire::unpack(&replies[p][96..], 23, 1280).unwrap();
        let mut z: Vec<[u32; 256]> = values.chunks(256).map(|v| v.try_into().unwrap()).collect();
        for &other in actives.iter().filter(|&&other| other != p) {
            let mut mask = stream::one("pingo/mask", &key.pairs[other], key.pair(other), &vw);
            names::shift(&mut mask, other < p, &mut z);
        }
        let lock = key.seeds.locks(&vw, &actives).own.unwrap();
        names::shift(&mut names::lock(&vw, key.set()[p], &lock), false, &mut z);
        let mut y = [[0i64; 256]; 11];
        for l in 0..5 {
            ring::sub_assign(&mut z[l], &ring::multiply(&c, &key.turns[1].as_ref().unwrap().share[l]));
            y[l] = z[l].map(i64::from);
        }
        let image = key.group().public.image(&y);
        let near = |b, k| {
            let veil = nonce::late::veil(key, &nonce::late::label(), &actives, &names::input(&pid, &[b, k]));
            let cell = |x: usize| (padded[CELLS + x].wrapping_sub(pad[CELLS + x]) & 1023) as i64;
            let gap =
                |x: usize| image[x / 256][x % 256] as i64 + veil[x / 256][x % 256] as i64 - CELL * cell(x);
            (0..CELLS).filter(|&x| (gap(x) + (1 << 17)).rem_euclid(Q) < 1 << 18).count()
        };
        assert!(near(1, 1) == CELLS && [near(0, 1), near(1, 0), near(0, 0)].iter().all(|&x| x < CELLS / 10));
    }
}

/// Each radius of a leaf has a mask of its own, so no difference of two radii shows.
#[test]
fn masked_radii_lie_far_apart() {
    let mut run = passing(Form::Late);
    let (s, each) = run.before_prove(0);
    let sent = run.all(&Step::Prove, &each).unwrap();
    let extra = small()[0].group().d.extra;
    for proof in run.coordinator.unsealed(&s, &sent).unwrap() {
        let v = wire::unpack_masked(&proof[96..96 + wire::masked_len(&SIZES, extra)], &SIZES, extra).unwrap();
        assert!((RADII..LEAF).all(|i| (RADII..i).all(|j| (v[i] - v[j]).abs() > 1 << 20)));
    }
}

/// The rank of a matrix.
fn rank(mut m: Vec<Vec<Fe>>) -> usize {
    let mut done = 0;
    for c in 0..m[0].len() {
        let Some(p) = (done..m.len()).find(|&i| m[i][c] != Fe::ZERO) else { continue };
        m.swap(done, p);
        let (pivot, by) = (m[done].clone(), m[done][c].inverse());
        for row in &mut m[done + 1..] {
            let times = row[c] * by;
            row.iter_mut().zip(&pivot).for_each(|(x, &y)| *x = *x - times * y);
        }
        done += 1;
    }
    done
}

/// An idle signer answers eight views, in which each of three proofs is true or changed. Its points of the check value
/// are sums of six unknowns under the weights of each view, and under no equal weights.
#[test]
fn each_proof_has_its_weight() {
    let mut run = passing(Form::Late);
    let (s, each) = run.before_answer(0);
    let (head, key) = (4 + HASH + 6, &small()[4]);
    let len = (each[4].len() - head) / 3;
    let view = |changed: usize| {
        let mut request = each[4].clone();
        (0..3).for_each(|a| request[head + (a + 1) * len - 64] ^= (changed >> a & 1) as u8);
        let proofs: Vec<_> = request[head..].chunks(len).map(<[u8]>::to_vec).collect();
        let (vw, weights) = names::view(s.content(), &request[2..head], &proofs);
        let reply = run.at(4).copy().step(&Step::Answer, &request).unwrap();
        let pad = |l: usize| hash::field(&mut stream::one("pingo/pad", &key.pairs[l], key.pair(l), &vw));
        let part = (0..4).fold(Reader::new(&reply).field().unwrap(), |x, l| x + pad(l));
        let locks = key.seeds.locks(&vw, &[0, 1, 2]);
        (weights, (part * seeds::lagrange(5)[4].inverse() - locks.keys[0]) * locks.blinds[0].inverse())
    };
    let views: Vec<_> = (0..8).map(view).collect();
    let system = |weight: &dyn Fn(usize, usize) -> Fe, right: bool| {
        let at = |v: usize, c: usize| if v >> (c / 2) & 1 == c % 2 { weight(v, c / 2) } else { Fe::ZERO };
        rank((0..8).map(|v| (0..6).map(|c| at(v, c)).chain(right.then_some(views[v].1)).collect()).collect())
    };
    let solvable = |weight: &dyn Fn(usize, usize) -> Fe| system(weight, true) == system(weight, false);
    assert!(solvable(&|v, a| views[v].0[a]) && !solvable(&|v, _| views[v].0[0]));
}

/// The tests of Answer on the proofs of others stay: their rotations, the window and the lengths.
#[test]
fn answer_tests_rotations_window_and_lengths() {
    let mut run = passing(Form::Late);
    let each = run.before_answer(0).1;
    let party = small()[1].set()[1];
    for place in [0, 4] {
        for (void, end) in [((0, 0, party), Some(Test)), ((0, 1, party), None), ((1, 0, party), None)] {
            let mut copy = run.at(place).copy();
            copy.pool.cheat(Cheat { void: Some(void), ..Cheat::default() });
            assert_eq!(copy.step(&Step::Answer, &each[place]).err(), end);
        }
        let mut with = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut request = each[place].clone();
            change(&mut request);
            run.at(place).copy().step(&Step::Answer, &request).err()
        };
        assert_eq!(with(&|m| m[4 + HASH + 3] ^= 0x10), Some(Refused));
        assert_eq!(with(&|m| m.insert(m.len() - 32, 0)), Some(Malformed));
        assert_eq!(with(&|m| _ = m.remove(m.len() - 33)), Some(Malformed));
    }
}

/// Work ahead runs once on a block in use, and changes no byte.
#[test]
fn work_ahead_runs_once_and_changes_no_byte() {
    let mut run = passing(Form::Late);
    let each = run.before_answer(0).1;
    for place in [1, 3] {
        let mut early = run.at(place).copy();
        assert!(early.pool.ahead(0).is_ok());
        assert!(early.pool.ahead(0).is_err() && early.pool.ahead(2).is_err());
        let reply = early.step(&Step::Answer, &each[place]);
        assert!(reply.is_ok() && reply == run.at(place).step(&Step::Answer, &each[place]));
        assert!(early.pool.ahead(0).is_err() && early.pool.ahead(1).is_ok());
    }
}

/// The test for q - 1 reads the veiled image, and a nonce that fails it is drawn again.
#[test]
fn a_veiled_image_at_the_last_value_is_drawn_again() {
    let (key, g0) = (&small()[0], [1i128 << 78; 256]);
    let build = |veil: &[[u32; 256]]| {
        let mut r = Draw::new("pingo/test", &[b"top"]);
        nonce::late::build(&mut r, key.group(), key.turns[0].as_ref().unwrap(), &g0, veil)
    };
    let mut veil = [[0; 256]; K];
    let first = build(&veil);
    let image = key.group().public.image(&first.y);
    for (gap, again) in [(1, true), (2, false)] {
        veil[3][100] = ring::sub(ring::Q - gap, image[3][100]);
        let got = build(&veil);
        assert!((got.y != first.y) == again && (again || got.cells[3][100] == 1023));
    }
}

/// A proof has the printed length on each row.
#[test]
fn proofs_have_their_lengths() {
    let layout = Layout { blocks: 1, attempts: 5 };
    let more = ROWS.map(|row| {
        let d = derive(&row);
        let len = names::bound::proof_len(&d, layout, true);
        assert_eq!(len, 32 + 64 * 3 + (3010 + 327 * d.extra as usize).div_ceil(8) + 608);
        assert_eq!(names::bound::proof_len(&d, layout, false), names::proof_len(&d, layout));
        len - names::proof_len(&d, layout)
    });
    assert_eq!(more, [120, 120, 120, 120, 123, 123, 125, 125, 129, 133]);
}

/// Veils cancel in the sum over the active signers, and differ by pool, block and attempt.
#[test]
fn veils_cancel_and_name_their_attempt() {
    let (label, actives) = (nonce::late::label(), [3, 4, 0]);
    let veil = |p: usize, pid, b, k| {
        nonce::late::veil(&small()[p], &label, &actives, &names::input(&[pid; 64], &[b, k]))
    };
    let mut sum = vec![[0; 256]; K];
    for p in actives {
        (0..K).for_each(|j| ring::add_assign(&mut sum[j], &veil(p, 0, 3, 1)[j]));
    }
    assert_eq!(sum, vec![[0; 256]; K]);
    assert!([veil(3, 1, 3, 1), veil(3, 0, 8, 1), veil(3, 0, 3, 0)].iter().all(|v| *v != veil(3, 0, 3, 1)));
}
