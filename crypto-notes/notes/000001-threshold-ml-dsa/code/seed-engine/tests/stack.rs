//! What the steps leave on the stack, and what keys leave of it. After each step the test reads the stack of its own
//! thread through /proc/self/mem.
#![cfg(target_os = "linux")]
mod common;

use common::covered::{Parted, folded as on_slots, kems, pairs};
use common::dots::{Dots, SHAPES};
use common::large::Large;
use common::programs::{Adder, Exact, Spread, spare};
use common::rings::{Primes, Rings, flat};
use common::short::Short;
use common::signer::{Attempt, SETTINGS, Script, names};
use common::ties::Ties;
use common::{Play, ask, dealt, generated, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::draw::outside;
use seed_engine::family::Family as Sets;
use seed_engine::hash;
use seed_engine::keys::{Keys, Long, Origin, Report, Terms};
use seed_engine::pieces::Pieces;
use seed_engine::program::{Family, Program, Ring, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that the test reads, more than any step uses.
const DEPTH: usize = 1 << 20;
const SEEDS: Seeds = Seeds::Fixed("stack");

#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 2048];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// The bytes that f wrote and left other than zero, below this many bytes of first frames.
#[inline(never)]
fn below(first: usize, f: &mut dyn FnMut()) -> usize {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    fill();
    call(f);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    stack[..DEPTH - first].iter().filter(|&&b| b != 0 && b != 0xa5).count()
}

fn left(f: &mut dyn FnMut()) -> usize {
    below(4096, f)
}

/// The same for a call with small frames, below the room and three copies of its result, which moves leave.
fn past<T>(f: &mut dyn FnMut()) -> usize {
    below(2304 + 3 * size_of::<T>(), f)
}

/// The same below five copies, for a call whose result moves more often.
fn far_past<T>(f: &mut dyn FnMut()) -> usize {
    below(2304 + 5 * size_of::<T>(), f)
}

/// The most that a step of party 0 leaves in an honest batch.
fn batch(t: &Terms, play: &dyn Play) -> usize {
    batch_on(&dealt(t, SEEDS), play)
}

/// The same on these keys.
fn batch_on(keys: &[Keys], play: &dyn Play) -> usize {
    let (plan, mut most) = (play.plan(), 0);
    let (salts, request) = ask(&mut Meter::new(keys.len()), keys, plan, SEEDS, 0).unwrap();
    let ids = plan.targets();
    let (mut runs, mut sent) = (Vec::with_capacity(ids.len()), Vec::with_capacity(ids.len()));
    for (salt, &j) in salts.into_iter().zip(&ids) {
        let mut own = Some((salt, plan.clone()));
        let mut start = || {
            let (salt, plan) = own.take().unwrap();
            let (run, message) = Run::start(&keys[j], salt, &request, b"", plan).unwrap();
            runs.push(run);
            sent.push(message);
        };
        if j == 0 {
            most = far_past::<Run>(&mut start);
        } else {
            start();
        }
    }
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    for _ in 0..=plan.rounds() {
        let replies = relay.round(&sent).unwrap();
        for (rank, &j) in ids.iter().enumerate() {
            let mut watch = |f: &mut dyn FnMut()| if j == 0 { most = most.max(left(f)) } else { f() };
            watch(&mut || runs[rank].take(&keys[j], &replies[rank]).unwrap());
            play.before(j, &mut runs[rank]).unwrap();
            watch(&mut || sent[rank] = runs[rank].send(&keys[j]).unwrap());
        }
    }
    let replies = relay.round(&sent).unwrap();
    most.max(left(&mut || _ = runs[0].finish(&replies[0]).unwrap()))
}

/// The most that a call of any party leaves in an honest run after the message. All guard it if the keys are sealed.
fn after(keys: &[Keys], a: &Attempt, online: u32, flat: bool) -> usize {
    let (mut script, ids, (g, item)) = (Script::new(a, online, flat, 0), members(online), names(0, 0));
    #[cfg(feature = "sealed")]
    if keys[0].sealed() {
        script.program.guard(online, false);
    }
    let (mut plan, mut stage, mut most) = (script.stage(0), 0, 0);
    let (mut runs, mut relay) = (Vec::with_capacity(ids.len()), Relay::open(plan.clone(), &g));
    for &j in &ids {
        let mut own = Some(plan.clone());
        let mut open = || runs.push(Run::open(&keys[j], &g, &[item], own.take().unwrap()).unwrap());
        most = most.max(past::<Run>(&mut open));
    }
    for round in 1.. {
        if round > plan.rounds() {
            stage += 1;
            if stage == 3 {
                break;
            }
            plan = script.stage(stage);
            relay.grow(plan.clone()).unwrap();
            for (run, &j) in runs.iter_mut().zip(&ids) {
                let mut own = Some(plan.clone());
                most = most.max(left(&mut || run.grow(&keys[j], own.take().unwrap()).unwrap()));
            }
        }
        let mut sent = vec![Vec::new(); ids.len()];
        for (rank, &j) in ids.iter().enumerate() {
            let run = &mut runs[rank];
            script.given.iter().filter(|g| g.2 + 1 == round).for_each(|g| g.1.give(&a.terms, run, g.0, j));
            most = most.max(left(&mut || sent[rank] = run.send(&keys[j]).unwrap()));
        }
        let replies = relay.round(&sent).unwrap();
        for (rank, &j) in ids.iter().enumerate() {
            most = most.max(left(&mut || runs[rank].take(&keys[j], &replies[rank]).unwrap()));
        }
    }
    most
}

/// The most that a step of any party leaves in an honest firm batch.
#[cfg(feature = "firm")]
fn firm(t: &Terms, plan: &seed_engine::program::Plan, before: &dyn Fn(usize, &mut Run)) -> usize {
    use common::firm::{coins, crews, request};
    use seed_engine::run::firm::Phase;
    let (keys, set, ids, mut most) = (dealt(t, SEEDS), plan.parties().preparers, plan.targets(), 0);
    let (crews, (salts, request)) = (crews(&keys, set), request(&keys, set, 0));
    let (mut runs, mut sent) = (Vec::with_capacity(ids.len()), Vec::with_capacity(ids.len()));
    for (rank, salt) in salts.into_iter().enumerate() {
        let (j, asked, mut own) = (ids[rank], (&request, &b""[..]), Some((salt, plan.clone())));
        let secret = coins(j, 0);
        most = most.max(far_past::<Run>(&mut || {
            let (salt, plan) = own.take().unwrap();
            let (run, message) = Run::start_firm(&keys[j], &crews[rank], salt, asked, plan, &secret).unwrap();
            runs.push(run);
            sent.push(message);
        }));
    }
    let mut relay = Relay::new(plan.clone(), &seed_engine::firm::tally::Birth::of(&request, b"").rid());
    for _ in 0..plan.rounds() + 2 {
        let replies = relay.round_firm(&sent).unwrap();
        for (rank, &j) in ids.iter().enumerate() {
            most = most.max(left(&mut || runs[rank].take(&keys[j], &replies[rank]).unwrap()));
            if runs[rank].phase() == Phase::Working {
                before(j, &mut runs[rank]);
            }
            most = most.max(left(&mut || sent[rank] = runs[rank].send(&keys[j]).unwrap()));
        }
    }
    let replies = relay.round_firm(&sent).unwrap();
    for (run, reply) in runs.iter_mut().zip(&replies) {
        most = most.max(left(&mut || _ = run.finish(reply).unwrap()));
    }
    most
}

fn deep(run: fn()) {
    std::thread::Builder::new().stack_size(8 * DEPTH).spawn(run).unwrap().join().unwrap();
}

/// The calls of a wipe leave a few bytes of their own.
const FEW: usize = 128;

#[test]
fn the_steps_of_a_batch_wipe_their_stack() {
    deep(|| {
        let folded = [
            (terms(3, 1), parties(1, 3, 3)),
            (terms(5, 1), parties(1, 3, 4)),
            (terms(16, 1), parties(1, 3, 3)),
        ];
        for (t, p) in
            folded.into_iter().chain([flat(4, 1, 1), flat(4, 1, 2), flat(15, 1, 2), on_slots(6, 2, 2)])
        {
            for wide in [false, true] {
                let most = batch(&t, &Rings::new(&t, p, wide));
                assert!(most <= FEW, "{} holders leave {most} bytes", t.n);
            }
        }
        for (t, p) in folded {
            assert!(batch(&t, &Adder::new(&t, p, 600).unwrap()) <= FEW);
            assert!(batch(&t, &Exact::new(&t, p, 132).unwrap()) <= FEW);
            assert!(batch(&t, &Primes::new(&t, p)) <= FEW);
        }
        for (t, p) in [folded[0], flat(4, 1, 2)] {
            assert!(batch(&t, &Large::new(&t, p)) <= FEW);
        }
        assert!(batch(&spare(2), &Spread::new(&spare(2), 300)) <= FEW);
        assert!(batch(&on_slots(6, 2, 2).0, &Parted::new(on_slots(6, 2, 2), 1024, false)) <= FEW);
        for (t, folds) in [(terms(3, 1), true), (terms(16, 1), true), (spare(1), false)] {
            let p = common::dots::parties(&t, folds);
            assert!(batch(&t, &Short::new(&t, p, 700).unwrap()) <= FEW);
            assert!(batch(&t, &Ties::new((t, p), 100)) <= FEW);
            for ring in [Ring::Bit, Ring::Short] {
                assert!(batch(&t, &Dots::new(&t, ring, folds, &SHAPES, 30)) <= FEW);
            }
        }
    });
}

#[test]
fn the_calls_of_a_run_wipe_their_stack() {
    deep(|| {
        for (n, f, slots, online, flat) in SETTINGS {
            let t = common::signer::terms(n, f, slots);
            let most = after(&dealt(&t, SEEDS), &Attempt::new(&t, 1), online, flat);
            assert!(most <= FEW, "{n} holders leave {most} bytes");
        }
    });
}

#[cfg(feature = "sealed")]
fn attached(t: &Terms) -> Vec<Keys> {
    use seed_engine::sealed::{Process, attach};
    let seal = |k: Keys| {
        let lasting = SEEDS.get("lasting", k.me, 0);
        attach(k, &lasting, &mut Process::new(&[5; 64])).unwrap()
    };
    dealt(t, SEEDS).into_iter().map(seal).collect()
}

#[test]
#[cfg(feature = "sealed")]
fn sealed_batches_and_runs_wipe_their_stack() {
    deep(|| {
        for (t, p) in [(terms(3, 1), parties(1, 3, 3)), (terms(5, 2), parties(2, 5, 5)), flat(4, 1, 2)] {
            let mut program = Program::new(&t, p);
            program.guard(p.preparers, false);
            program.seal(true);
            let rings = Rings::of(program, &t, p.preparers, true);
            assert_eq!(rings.plan.sealers(1).0, p.preparers);
            let most = batch_on(&attached(&t), &rings);
            assert!(most <= FEW, "{} holders leave {most} bytes in a batch", t.n);
        }
        for (n, f, slots, online, flat) in SETTINGS {
            let t = common::signer::terms(n, f, slots);
            let most = after(&attached(&t), &Attempt::new(&t, 1), online, flat);
            assert!(most <= FEW, "{n} holders leave {most} bytes in a run");
        }
    });
}

#[test]
#[cfg(feature = "sealed")]
fn calls_on_sealed_keys_wipe_their_stack() {
    use seed_engine::name::Salt;
    use seed_engine::sealed::{Process, attach, load};
    deep(|| {
        let few = |call: &str, most: usize| assert!(most <= FEW, "{call} leaves {most} bytes");
        let (mut plain, lasting) = (dealt(&terms(4, 1), SEEDS).pop(), SEEDS.get("lasting", 3, 0));
        let (mut first, mut second) = (Process::new(&[5; 64]), Process::new(&[5; 64]));
        let (mut keys, mut stored, mut out) = (Vec::with_capacity(2), None, vec![0; 300]);
        few("sent", past::<()>(&mut || drop(plain.as_ref().unwrap().sent().unwrap())));
        let mut seal = || keys.push(attach(plain.take().unwrap(), &lasting, &mut first).unwrap());
        few("attach", past::<Keys>(&mut seal));
        few("encode", past::<()>(&mut || stored = Some(keys[0].encode())));
        few("load", past::<Keys>(&mut || keys.push(load(stored.as_ref().unwrap(), &mut second).unwrap())));
        few("digest", past::<()>(&mut || drop(keys[1].digest())));
        few("own", past::<()>(&mut || drop(keys[1].own(&[1; 64]).unwrap())));
        few("private", past::<()>(&mut || keys[1].private(&[2; 64], b"x", &mut out).unwrap()));
        let mut draw = || drop(Salt::sealed(&mut keys[1], &[7; 64], &[1; 64], &[2; 64]).unwrap());
        few("a salt", past::<Salt>(&mut draw));
    });
}

#[test]
#[cfg(feature = "sealed")]
fn a_sealed_set_up_wipes_its_stack() {
    use seed_engine::sealed::Process;
    use seed_engine::setup::{self, Setup};
    deep(|| {
        let seeds: Vec<[u8; 64]> = (0..4).map(|j| SEEDS.get("kem", j, 0)).collect();
        let kems: Vec<_> = seeds.iter().map(setup::kem_key).collect();
        let t = Terms { holders: setup::holders(&kems).unwrap(), ..terms(4, 1) };
        let (mut states, mut sent) = (Vec::with_capacity(4), Vec::with_capacity(4));
        for (j, seed) in seeds.iter().enumerate() {
            let (lasting, mut own) = (SEEDS.get("lasting", j, 0), Process::new(&[5; 64]));
            let most = left(&mut || {
                let (state, salt) =
                    Setup::sealed(&t, j, &kems, seed, (&lasting, &mut own), &[0; 64]).unwrap();
                states.push(Some(state));
                sent.push(salt);
            });
            assert!(most <= FEW, "the start leaves {most} bytes");
        }
        for round in 1..setup::ROUNDS {
            for (j, reply) in setup::relay(&t, round, &sent).unwrap().iter().enumerate() {
                let most = far_past::<Setup>(&mut || {
                    let (state, message) = states[j].take().unwrap().step(reply).unwrap();
                    (states[j], sent[j]) = (Some(state), message);
                });
                assert!(most <= FEW, "step {round} leaves {most} bytes");
            }
        }
        for (j, reply) in setup::relay(&t, setup::ROUNDS, &sent).unwrap().iter().enumerate() {
            let most = past::<Setup>(&mut || drop(states[j].take().unwrap().finish(reply).unwrap()));
            assert!(most <= FEW, "the end leaves {most} bytes");
        }
    });
}

#[test]
#[cfg(feature = "firm")]
fn the_steps_of_a_firm_batch_wipe_their_stack() {
    use common::firm::{Batch, some, terms};
    use common::rings_firm::Wide;
    deep(|| {
        for (f, m) in [(1, 3), (1, 4), (2, 5), (2, 7)] {
            let t = terms(f);
            let (plain, wide) = (Batch::new(&t, some(&t, m), 300), Wide::new(&t, some(&t, m), 300));
            let most = firm(&t, &plain.plan, &|j, run| plain.before(j, run));
            assert!(most <= FEW, "{m} preparers leave {most} bytes");
            let most = firm(&t, &wide.plan, &|_, run| wide.before(run));
            assert!(most <= FEW, "{m} preparers leave {most} bytes modulo 2^n");
        }
    });
}

/// The origin of a run leaves 64 bytes unset, which take what lay on the stack. A drop overwrites them.
#[test]
fn a_drop_of_keys_wipes_their_origin() {
    let memory = std::fs::File::options().read(true).write(true).open("/proc/self/mem").unwrap();
    let (t, mut raw) = (terms(3, 1), vec![0; size_of::<Keys>()]);
    let lists = [dealt(&t, SEEDS), generated(&mut Meter::new(3), &t, SEEDS)];
    memory.read_exact_at(&mut raw, lists[0].as_ptr() as u64).unwrap();
    let at = raw.windows(64).position(|x| x == [5; 64]).unwrap();
    for mut keys in lists {
        let (origin, place) = (keys[0].origin(), keys.as_ptr() as u64);
        if origin == Origin::Run {
            memory.write_all_at(&[5; 64], place + at as u64).unwrap();
        }
        memory.read_exact_at(&mut raw, place).unwrap();
        assert!(raw[at..at + 64] == [5; 64] && black_box(&keys)[0].origin() == origin);
        keys.clear();
        memory.read_exact_at(&mut raw, place).unwrap();
        assert_eq!(raw[at..at + 64], [0; 64], "{origin:?}");
    }
}

/// Copies of such an origin carry zeros.
#[test]
fn a_copy_of_an_origin_takes_nothing_along() {
    deep(copies_of_origins);
}

/// A set-up whose first steps start on a marked stack.
fn marked(t: &Terms, on: Option<&Sets>, start: &dyn Fn(usize) -> (Setup, Vec<u8>)) -> Vec<Keys> {
    let mut moves = Vec::with_capacity(t.n);
    (0..t.n).for_each(|j| _ = below(0, &mut || moves.push(start(j))));
    for round in (1..=setup::ROUNDS).filter(|&r| r != 2 || on.is_none()) {
        let (states, sent): (Vec<_>, Vec<_>) = moves.into_iter().unzip();
        let replies =
            on.map_or_else(|| setup::relay(t, round, &sent), |x| setup::relay_on((t, x), round, &sent));
        let all = states.into_iter().zip(replies.unwrap());
        if round == setup::ROUNDS {
            return all.map(|(s, reply)| s.finish(&reply).unwrap()).collect();
        }
        moves = all.map(|(s, reply)| s.step(&reply).unwrap()).collect();
    }
    unreachable!()
}

fn copies_of_origins() {
    let memory = std::fs::File::options().read(true).write(true).open("/proc/self/mem").unwrap();
    let (t, mut raw) = (terms(3, 1), vec![0; size_of::<Keys>()]);
    let (dealt, kems, [covering, signers]) = (dealt(&t, SEEDS), kems(3, SEEDS), pairs());
    let own = Terms { holders: setup::holders(&kems).unwrap(), ..t };
    let keys =
        marked(&own, None, &|j| Setup::new(&own, j, &kems, &SEEDS.get("kem", j, 0), &[1; 64]).unwrap());
    let first = seed_engine::keys::deal_on(&on_slots(6, 2, 2).0, &covering, &[5; 64], &[1; 64]).unwrap();
    let beside =
        marked(&first[0].terms, Some(&signers), &|j| Setup::beside(&first[j], &signers, &[1; 64]).unwrap());
    memory.read_exact_at(&mut raw, dealt.as_ptr() as u64).unwrap();
    let at = raw.windows(64).position(|x| x == [5; 64]).unwrap();
    // Keys from a set-up or a store hold zeros there.
    let (stored, mut read, mut origin) = (keys[0].encode(), Vec::with_capacity(1), Box::new(Origin::of(&[])));
    below(0, &mut || read.push(Keys::decode(&stored).unwrap()));
    below(0, &mut || *origin = Origin::decode(&[0; 65]).unwrap());
    let made = keys.iter().chain(&read).chain(&beside).map(|k| &raw const *k as u64 + at as u64);
    for place in made.chain([&raw const *origin as u64 + 1]) {
        memory.read_exact_at(&mut raw[..64], place).unwrap();
        assert_eq!(raw[..64], [0; 64]);
    }
    memory.write_all_at(&[5; 64], keys.as_ptr() as u64 + at as u64).unwrap();
    memory.write_all_at(&[5; 64], &raw const *origin as u64 + 1).unwrap();
    let holds = |place: u64, len: usize| {
        let mut raw = vec![0; len];
        memory.read_exact_at(&mut raw, place).unwrap();
        raw.windows(8).any(|x| x == [5; 8])
    };
    let copy = black_box(Box::new(black_box(&keys)[0].origin()));
    assert!(*copy == Origin::Run && !holds(&raw const *copy as u64, size_of::<Origin>()));
    let report = black_box(Box::new(Report::of(&keys[0], &[1; 64], &[2; 64], &[3], *black_box(origin))));
    assert!(!holds(&raw const *report as u64, size_of::<Report>()));
    assert!(holds(keys.as_ptr() as u64, size_of::<Keys>()));
}

#[test]
fn calls_on_keys_wipe_their_stack() {
    use seed_engine::keys::{deal, take};
    use seed_engine::name::Salt;
    use seed_engine::roots;
    deep(|| {
        let (t, fresh) = (Terms { slots: 2, ..terms(7, 2) }, SEEDS.get("fresh", 0, 0));
        let keys = dealt(&t, SEEDS);
        let (stored, sent) = (keys[1].encode(), keys[1].sent().unwrap());
        let points: Vec<u32> = (1..=600).collect();
        let calls: [(&str, &mut dyn FnMut()); 10] = [
            ("deal", &mut || drop(deal(&t, &[5; 64], &fresh).unwrap())),
            ("take", &mut || drop(take(&t, 1, &[5; 64], &[], &sent).unwrap())),
            ("encode", &mut || drop(keys[1].encode())),
            ("decode", &mut || drop(Keys::decode(&stored).unwrap())),
            ("sent", &mut || drop(keys[1].sent().unwrap())),
            ("receipt", &mut || drop(keys[1].receipt().unwrap())),
            ("repeats", &mut || assert!(keys[1].repeats(&sent))),
            ("draw", &mut || _ = black_box(Salt::draw(&keys[1], &[1; 64], &fresh))),
            ("bits", &mut || drop(roots::bits(&points, &[4; 600], 300).unwrap())),
            ("trits", &mut || drop(roots::trits(&points, &points, &[8; 600], 300).unwrap())),
        ];
        for (name, call) in calls {
            let most = past::<Keys>(call);
            assert!(most <= FEW, "{name} leaves {most} bytes");
        }
    });
}

#[test]
fn draws_outside_a_batch_wipe_their_stack() {
    deep(|| {
        for (n, long, count) in
            [(3, Long::Aes, 3), (5, Long::Keccak, 3), (5, Long::Aes, 9000), (16, Long::Keccak, 9000)]
        {
            let t = Terms { long, ..terms(n, 1) };
            let mut p = Program::new(&t, parties(1, 3, 3));
            for ring in
                [Ring::Bit, Ring::Residue, Ring::K, Ring::F, Ring::P, Ring::Z(9), Ring::Z(17), Ring::Z(41)]
            {
                p.source(Family::All, ring, count);
            }
            let _ = (p.source(Family::Known(0, 0), Ring::P, count), p.source_up(count), p.source_down(count));
            p.source_small(count);
            p.source(Family::All, Ring::Large, count);
            let (keys, plan) = (dealt(&t, SEEDS), p.outside().unwrap());
            let most = left(&mut || drop(outside(&keys[0], &plan, &[1; 64])));
            assert!(most <= FEW, "{n} holders leave {most} bytes");
            let pieces = Pieces::new(&keys[0], &[2; 64]);
            // The move of the result leaves pointers and the public start of cSHAKE.
            let most = left(&mut || drop(Pieces::new(&keys[0], &[2; 64])));
            assert!(most <= 3 * FEW, "pieces leave {most} bytes");
            assert!(left(&mut || _ = black_box(pieces.spare(0, 7))) <= FEW);
            assert!(left(&mut || _ = black_box(pieces.spare_under(1, 8, 1 << 63))) <= FEW);
            let (mut words, runs) = (vec![0; 2 * 303], [(5, 3), (1 << 20, 300)]);
            // Now and then the allocator takes a longer way and leaves more pointers, so the least of three runs counts.
            let mut least = [usize::MAX; 2];
            for _ in 0..3 {
                let mut held = [0; 2].map(|_| Some(Box::new(Pieces::new(&keys[0], &[2; 64]))));
                least[0] =
                    least[0].min(past::<()>(&mut || held[0].take().unwrap().read(1, &runs, &mut words)));
                held[1].as_mut().unwrap().fix(&runs);
                least[1] = least[1].min(past::<()>(&mut || held[1].take().unwrap().fill(1)));
            }
            assert!(least[0] <= FEW, "read and drop leave {} bytes", least[0]);
            assert!(least[1] <= FEW, "fill and drop leave {} bytes", least[1]);
            // A move takes no state of a stream along.
            let mut moved = || {
                let mut pieces = Pieces::new(&keys[0], &[2; 64]);
                pieces.read(1, &runs, &mut words);
                drop(black_box(pieces));
            };
            let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; 1 << 16]);
            below(0, &mut moved);
            memory.read_exact_at(&mut stack, (here() - (1 << 16)) as u64).unwrap();
            assert!(stack.windows(8).all(|x| !words.contains(&u64::from_le_bytes(x.try_into().unwrap()))));
        }
        // The control: a call with no wipe leaves more.
        let mut bare = || {
            let mut held = [0u8; 8192];
            hash::oracle("test", &[]).squeeze(black_box(&mut held));
        };
        assert!(left(&mut bare) > 4096);
    });
}

#[cfg(feature = "firm")]
#[test]
fn mirrors_wipe_their_stack() {
    deep(|| {
        for long in [Long::Aes, Long::Keccak] {
            let t = Terms { long, ..terms(4, 1) };
            let mut p = Program::new(&t, parties(1, 3, 3));
            let rings = [Ring::Bit, Ring::Residue, Ring::K, Ring::F, Ring::Z(17)];
            let wires = rings.map(|ring| p.source(Family::All, ring, 300));
            let (keys, plan, names) = (dealt(&t, SEEDS), p.outside().unwrap(), [[1; 64]]);
            let mut m = seed_engine::firm::mirror::Mirror::holder(plan);
            let runs = wires.map(|w| (w, 7, 90));
            let most = left(&mut || drop(m.runs(&keys[0], &names, &runs).unwrap()));
            assert!(most <= FEW, "runs leave {most} bytes");
            let most = left(&mut || assert!(m.probe(&keys[0], &names, &mut [(1, 5), (1, 200)])));
            assert!(most <= FEW, "probe leaves {most} bytes");
            let most = left(&mut || assert!(m.form(Some(&keys[0]), &names, &wires)));
            assert!(most <= FEW, "form leaves {most} bytes");
            // Drawn wires in the check ring over 2^22 take deeper frames.
            let t = Terms { long, ..common::firm::terms(1) };
            let plan = common::rings_firm::Wide::new(&t, common::firm::some(&t, 4), 300).plan;
            let all = (0..1 << 12).filter_map(|w| plan.basic(w, 0));
            let wires: Vec<_> = all.filter(|x| matches!(x.1, Ring::L(_))).map(|x| x.0).collect();
            assert!(!wires.is_empty());
            let (keys, mut m) = (dealt(&t, SEEDS), seed_engine::firm::mirror::Mirror::holder(plan));
            let runs: Vec<_> = wires.iter().map(|&w| (w, 0, 1)).collect();
            let most = left(&mut || drop(m.runs(&keys[0], &names, &runs).unwrap()));
            assert!(most <= FEW, "runs in the check ring leave {most} bytes");
            let most = left(&mut || assert!(m.form(Some(&keys[0]), &names, &wires)));
            assert!(most <= FEW, "form in the check ring leaves {most} bytes");
        }
    });
}

#[test]
#[cfg(all(feature = "firm", feature = "lab"))]
fn firm_runs_audits_and_accounts_wipe_their_stack() {
    use common::ran::{KID, Play, Role, World, audited, flip, give, none, sheet};
    use seed_engine::firm::account::{self, Record, Sheet, Unread};
    use seed_engine::firm::claims::{Signer, Tag};
    use seed_engine::firm::{Data, crew, mirror::Mirror};
    deep(|| {
        for (f, online) in [(1, 0b1111), (1, 0b1101), (2, 0b1101111)] {
            let (p, ids, coins) =
                (Play::new(f, online, 2, true, 0), members(online), SEEDS.get("coins", 0, 0));
            let (mut w, mut relay, j) = (World::new(&p.t), Relay::open(p.plan.clone(), &KID), ids[0]);
            let few = |name: &str, most: usize| assert!(most <= FEW, "{name} leaves {most} bytes at f = {f}");
            let mut runs = Vec::with_capacity(ids.len());
            for &l in &ids {
                let mut own = Some(p.plan.clone());
                let mut open = || {
                    runs.push(
                        Run::open_firm(&w.keys[l], &KID, &p.names, own.take().unwrap(), &coins).unwrap(),
                    )
                };
                few("open", far_past::<Run>(&mut open));
            }
            for _ in 0..p.plan.rounds() {
                let mut sent = vec![Vec::new(); ids.len()];
                for (rank, &l) in ids.iter().enumerate() {
                    give(&p, &mut runs[rank], l);
                    few("send", left(&mut || sent[rank] = runs[rank].send(&w.keys[l]).unwrap()));
                }
                let replies = relay.round_firm(&sent).unwrap();
                for (rank, &l) in ids.iter().enumerate() {
                    few("take", left(&mut || runs[rank].take(&w.keys[l], &replies[rank]).unwrap()));
                }
            }
            let plays = [Play::new(f, online, 1, false, 1)];
            let (rans, audit) = audited(&w, &plays, &[&flip(2, ids[1])], &none, None);
            let (p, keys) = (&plays[0], &w.keys[j]);
            let mut part = None;
            few("the audit", far_past::<Run>(&mut || part = audit.0.open(keys, (&KID, &KID), &coins).ok()));
            few("pour", left(&mut || audit.0.pour(0, part.as_mut().unwrap(), &rans[0].runs[0]).unwrap()));
            let (mut from, mut into) =
                (p.fill(Mirror::holder(p.plan.clone()), Some(j)), Mirror::holder(audit.0.plan.clone()));
            let commit = audit.0.plan.commit(audit.0.check);
            let records = [(&rans[0].relay, rans[0].done), (&audit.1.relay, commit)];
            let ([first, last], mut s) =
                (records.map(|x| Record::of_relay(x.0, x.1).unwrap()), Sheet::new(&p.t, ids[1], Some(keys)));
            few(
                "closed",
                left(&mut || s.closed(Some(keys), &mut from, (&p.names, &first), &Unread, 0).unwrap()),
            );
            few("fill", left(&mut || audit.0.fill(0, &mut into, &from).unwrap()));
            let seen = (&p.names[..], &last);
            few("check", left(&mut || s.check(Some(keys), &mut into, seen, &Unread, audit.0.check).unwrap()));
            let (rows, wide) = (Data::Residues(vec![77; 300]), vec![99; 300 * p.t.small().m]);
            few("plain", past::<()>(&mut || s.plain(Ring::Residue, 300, &rows).unwrap()));
            few("plain_in", left(&mut || s.plain_in(17, 22, 300, &wide).unwrap()));
            let x = Data::K(vec![seed_engine::k::K([7; 4]); 1]);
            few("row", left(&mut || s.row(Ring::K, &x, &x, &x).unwrap()));
            let runs = [(p, &rans[0])];
            let made = |l, role| sheet(&w.keys, &runs, Some(&audit), l, role, 0).unwrap();
            let (mut own, kept) = (Some((made(j, Role::Holder(j)), made(j, Role::Own))), made(j, Role::Kept));
            let (mut holder, mut message) = (Some(made(j, Role::Holder(ids[1]))), Vec::new());
            few(
                "prove",
                far_past::<[Sheet; 2]>(&mut || {
                    let (own, shadow) = own.take().unwrap();
                    message = account::prove(&mut w.signers[j], &w.keys[j], &KID, b"", own, shadow).unwrap();
                }),
            );
            let tail = account::summarize(&w.roster, &KID, b"", kept, &message).unwrap().tail;
            let mut answer = || {
                drop(account::answer(&w.roster, &w.keys[ids[1]], &KID, b"", &tail, holder.take().unwrap()))
            };
            few("answer", far_past::<Sheet>(&mut answer));
            few("a crew", left(&mut || drop(crew::Crew::new(&w.keys[j], &KID, online).unwrap())));
            few("layers", left(&mut || drop(crew::layers(&w.keys[j], &KID))));
            few("a layer", past::<[u8; 32]>(&mut || _ = black_box(crew::layer(&KID, 3, &[9; 32]))));
            few("sign", left(&mut || drop(w.signers[j].sign(&KID, Tag::Value, &KID, &[1]))));
            few("a signer", left(&mut || drop(Signer::new(&[3; 32], 0, &coins).unwrap())));
            few("coins", past::<[u8; 64]>(&mut || _ = black_box(w.signers[j].coins())));
            few("lasting coins", past::<[u8; 64]>(&mut || _ = black_box(w.signers[j].lasting())));
        }
    });
}

#[test]
#[cfg(all(feature = "firm", feature = "lab"))]
fn claims_in_a_dead_batch_wipe_their_stack() {
    use common::dead::{At, Cheat, Group, More, Play, batch};
    use common::firm::{Batch, crews, some, terms};
    use seed_engine::program::members;
    deep(|| {
        let mut answered = [0; 9];
        for (f, m, second) in [(1, 3, false), (1, 4, true), (2, 7, false)] {
            let t = terms(f);
            let (mut g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, m));
            let play =
                if second { Play::Second(More::new(&t, p)) } else { Play::First(Batch::new(&t, p, 600)) };
            let mut cheat = Cheat {
                who: 1 << members(p)[0],
                rules: 0,
                carried: 0,
                points: 0,
                alter: &mut |_, _, _| {},
                sent: &mut |step, _, _, m| m.iter_mut().take((step == 3) as usize).for_each(|x| *x ^= 1),
                answer: &mut |_, _, _, x| Some(x),
            };
            let mut runs = batch(&g, &crews(&g.keys, p), &play, &mut cheat).0;
            let (run, k) = (&mut runs[1], members(p)[1]);
            let pair = 1 << k | 1 << members(p)[0];
            let mut all = vec![
                (0, [0; 5]),
                (1, [0; 5]),
                (6, [0; 5]),
                (7, [pair, 0, 1, 0, 0]),
                (7, [pair, 0, 20, 0, 0]),
            ];
            all.extend([(0, 1), (0, 30), (1, 100)].map(|(a, b)| (3, [a, b, 0, 0, 0])));
            all.extend([(0, 1), (1, 30), (2, 30), (2, 100)].map(|(sum, b)| (2, [sum, 0, 0, 0, b])));
            all.extend((0..play.plan().all_wires().len() as u32).step_by(7).map(|w| (2, [3, w, 0, 0, 1])));
            for place in (0..36).step_by(3) {
                all.extend([(4, [place, 0, 0, 0, 0]), (5, [place, 0, 0, 0, 0]), (8, [place, 0, pair, 0, 0])]);
            }
            run.open_batch().unwrap();
            for (test, (kind, n)) in (0..3).flat_map(|test| all.iter().map(move |x| (test, *x))) {
                let q: Vec<u8> =
                    [kind, test].into_iter().chain(n.iter().flat_map(|x| x.to_le_bytes())).collect();
                run.ask_again();
                let (mut by, mut good) = (Some((&mut g.signers[k], &common::KID)), false);
                let most = left(&mut || {
                    good = run.claim(&g.keys[k], by.take().unwrap(), &At(&play, k, 0), &q).is_ok()
                });
                assert!(most <= FEW, "a question of kind {kind} leaves {most} bytes");
                answered[kind as usize] += good as usize;
            }
        }
        assert!(!answered.contains(&0), "{answered:?}");
    });
}
