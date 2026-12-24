//! What a call leaves unwritten in a value that it moves to the heap comes from the stack, where older calls left
//! their values. Here the stack holds a mark before each call, and no freed block may hold the mark.
mod common;

use common::steps::*;
use common::world::{NOW, World, ids};
use harness::seed::Seeds;
use rime_earned::{Coordinator, File, Host, Process, Row, plays};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

const MARK: u8 = 0xa7;
thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static LONGEST: Cell<usize> = const { Cell::new(0) };
}
/// Notes the longest run of the mark in freed blocks, on a thread that asks for it. A block that grows moves.
struct Looks;
#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System. Unset bytes of a block are read too, outside Rust's rules.
unsafe impl GlobalAlloc for Looks {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(Cell::get) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let run = bytes.split(|&b| b != MARK).map(<[u8]>::len).max().unwrap_or(0);
            LONGEST.set(LONGEST.get().max(run));
        }
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static LOOKS: Looks = Looks;

#[inline(never)]
fn stain() {
    black_box(&mut [MARK; 1 << 20]);
}
#[inline(never)]
fn below<T>(call: impl FnOnce() -> T) -> T {
    call()
}
/// Runs a call on a marked stack, under the watch.
#[inline(never)]
fn stained<T>(call: impl FnOnce() -> T) -> T {
    stain();
    ON.set(true);
    let result = below(call);
    ON.set(false);
    result
}
/// The longest run that a call and the drop of its value leave.
fn left<T>(call: impl FnOnce() -> T) -> usize {
    LONGEST.set(0);
    stained(|| drop(call()));
    LONGEST.take()
}
/// Padding, and a pointer that is not set, stay under 16 bytes.
#[track_caller]
fn short(runs: &[usize], number: u8) {
    assert!(runs.iter().all(|&x| x < 16), "row {number}: {runs:?}");
}
fn on_a_deep_stack(run: fn()) {
    std::thread::Builder::new().stack_size(8 << 20).spawn(run).unwrap().join().unwrap();
}
/// Three sessions and one that ends at Open, and the longest runs that hosts and the coordinator leave.
fn sessions(number: u8) -> [usize; 2] {
    let mut w = World::new(&keys(number, 0), &common::files::stored(), Seeds::Run(1), 0);
    let (set, gid) = (w.last_set(), w.gid());
    w.meet(set);
    let mut hosts: Vec<Host> = ids(set).into_iter().map(|i| w.hosts[i].take().unwrap()).collect();
    hosts.iter_mut().for_each(|h| h.approve_message(&gid, b"", b"m"));
    let (c, mut most) = (&*w.coordinator, [0; 2]);
    for n in 1..5 {
        let mut round = |r: Vec<Vec<u8>>| {
            most[1] = most[1].max(LONGEST.take());
            let all = hosts.iter_mut().zip(&r).map(|(h, r)| stained(|| h.request(&LEAD, &[n; 48], NOW, r)));
            let replies: Vec<_> = all.map(Result::unwrap_or_default).collect();
            most[0] = most[0].max(LONGEST.take());
            replies
        };
        let (s, r) = c.begin(set, &[n; 32]).unwrap();
        let replies = round(r);
        let (s, r) = s.committed(c, &replies).unwrap();
        if n == 4 {
            assert!(round(r.iter().map(|r| r[..r.len() - 1].to_vec()).collect()).iter().all(Vec::is_empty));
            assert!(round(r).iter().all(Vec::is_empty), "the session has ended");
            break;
        }
        let replies = round(r);
        let (s, r) = stained(|| s.opened(c, &replies)).unwrap();
        let replies = round(r);
        let (s, r) = stained(|| s.refined(c, &replies)).unwrap().reveal(c, b"", b"m").unwrap();
        let replies = round(r);
        let (s, r) = stained(|| s.revealed(c, &replies)).unwrap();
        let replies = round(r);
        let s = stained(|| s.flagged(c, &replies)).unwrap();
        if let Some((s, r)) = stained(|| s.ask(c)) {
            let replies = round(r);
            stained(|| drop(s.responded(c, &replies)));
        }
    }
    stained(|| drop(hosts));
    [most[0].max(LONGEST.take()), most[1]]
}
#[test]
fn hosts_leave_no_mark() {
    on_a_deep_stack(|| [201, 203, 205].into_iter().for_each(|number| short(&sessions(number), number)));
}
#[test]
fn the_watch_sees_an_empty_place() {
    on_a_deep_stack(|| {
        #[inline(never)]
        fn place(x: bool) -> Option<(Vec<u8>, [u8; 512])> {
            x.then(|| (Vec::new(), [0; 512]))
        }
        let pushed = |x| black_box(vec![black_box(place(black_box(x)))]);
        assert!(left(|| pushed(false)) >= 512);
        short(&[left(|| pushed(true))], 0);
    });
}
#[test]
fn steps_with_empty_places_leave_no_mark() {
    on_a_deep_stack(|| {
        for at in ALL {
            let (d, mut runs) = (&mut Desk::new(at, 50), Vec::new());
            // No attempt is named, none is live, one responds, and none is admitted.
            let (mut states, _, r) = open(d);
            let none = [&r[0][..d.named()], &[0]].concat();
            runs.push(left(|| ok(refine_one(d, 0, states.remove(0), &none))));
            let (mut states, _, r) = refine(d);
            let none = [&r[0][..HEAD], &[0, 0], b"m"].concat();
            runs.push(left(|| ok(reveal_one(d, 0, states.remove(0), &none))));
            let (mut states, _, r) = wanted(d);
            runs.push(left(|| ok(respond_one(d, 0, states.remove(0), &r[0]))));
            d.change_first(plays::admit_none);
            let (mut states, _, r) = reveal(d);
            runs.push(left(|| ok(sign_one(d, 0, states.remove(0), &r[0]))));
            short(&runs, at.0);
        }
    });
}
#[test]
fn a_coordinator_leaves_no_mark() {
    on_a_deep_stack(|| {
        for at in ALL {
            let (d, mut runs) = (&mut Desk::new(at, 51), Vec::new());
            // Sessions open until an attempt finds no offset.
            let mut named = d.size.0;
            while named == d.size.0 {
                let (states, session, r) = commit(d);
                let replies = each(d, states, &r, open_one).1;
                runs.push(left(|| named = session.opened(&d.c, &replies).unwrap().0.in_play()));
            }
            // Each signer drops all attempts.
            let (_, session, r) = open(d);
            let replies = echoed(&r, &[0]);
            runs.push(left(|| session.refined(&d.c, &replies).unwrap()));
            let (states, session, r) = refine(d);
            let replies = each(d, states, &r, reveal_one).1;
            runs.push(left(|| session.revealed(&d.c, &replies).unwrap()));
            let (_, session, r) = reveal(d);
            let replies = echoed(&r, &[0]);
            runs.push(left(|| session.flagged(&d.c, &replies).unwrap()));
            let (states, session, r) = wanted(d);
            let replies = each(d, states, &r, respond_one).1;
            runs.push(left(|| session.responded(&d.c, &replies).unwrap()));
            short(&runs, at.0);
        }
    });
}
#[test]
fn keys_leave_no_mark() {
    on_a_deep_stack(|| {
        for at in ALL {
            let d = Desk::new(at, 52);
            let taken = || {
                let mut p = Process::new(&[1; 32], &[2; 32]);
                assert!(p.take_up(d.signer(ids(at.1)[0]), DATE));
                p
            };
            short(&[left(taken)], at.0);
        }
    });
}
/// Runs a call under the watch, and asks for short runs in what it frees.
#[track_caller]
fn clean<T>(call: impl FnOnce() -> T) -> T {
    LONGEST.set(0);
    let x = stained(call);
    assert!(LONGEST.take() < 16);
    x
}
#[test]
fn a_fixed_set_leaves_no_mark() {
    use rime_earned::fixed_set::{self, KeyGen, Next, Relay};
    on_a_deep_stack(|| {
        let parties = common::fixed::holders(&Row::find(201).unwrap(), Seeds::Run(3)).unwrap();
        let d = &parties[0].description;
        let start = |p: &common::fixed::Holder| {
            let next = clean(|| KeyGen::start(&p.seed, d, &[1; 32]).unwrap());
            clean(|| next.release())
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = parties.iter().map(start).unzip();
        let mut relay = clean(|| Relay::new(d).unwrap());
        for _ in 0..4 {
            let replies = clean(|| relay.round(&sent).unwrap());
            sent.clear();
            for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
                let mut next = clean(|| k.reply(reply).unwrap());
                while let Next::Check(search) = next {
                    let tallies = vec![clean(|| search.part(0, search.samples()))];
                    next = clean(|| search.finish(tallies).unwrap());
                }
                match next {
                    Next::Round(next) => {
                        let (k, out) = clean(|| next.release());
                        runs.push(k);
                        sent.push(out);
                    }
                    Next::Certified(done) => sent.push(clean(|| done.release())),
                    Next::Check(_) => unreachable!(),
                }
            }
        }
        let data = clean(|| relay.finish(&sent).unwrap());
        clean(|| drop(fixed_set::recover(&parties[1].seed, d, &data).unwrap()));
        clean(|| drop(fixed_set::group(d, &data).unwrap()));
    });
}
#[test]
fn replicated_pieces_leave_no_mark() {
    use rime_earned::pieces::{self, KeyGen, Next, Relay};
    on_a_deep_stack(|| {
        for row in [203, 204] {
            let parties = common::pieces::holders(&Row::find(row).unwrap(), Seeds::Run(3)).unwrap();
            let (d, mut stores) = (&parties[0].description, Vec::new());
            let start = |(i, p): (usize, &common::pieces::Holder)| {
                let next = clean(|| KeyGen::start(&p.seed, d, &Seeds::Run(3).get("run", i, 0)).unwrap());
                clean(|| next.release())
            };
            let (mut runs, mut sent): (Vec<_>, Vec<_>) = parties.iter().enumerate().map(start).unzip();
            let mut relay = clean(|| Relay::new(d).unwrap());
            for _ in 0..7 {
                let reply = clean(|| relay.round(&sent).unwrap());
                sent.clear();
                for k in std::mem::take(&mut runs) {
                    let Next::Back(k, _) = clean(|| k.reply(&[]).unwrap()) else { panic!("the run") };
                    let done = match clean(|| k.reply(&reply).unwrap()) {
                        Next::Round(next) => {
                            let (k, out) = clean(|| next.release());
                            runs.push(k);
                            sent.push(out);
                            continue;
                        }
                        Next::Check(search) => {
                            let tallies = vec![clean(|| search.part(0, search.samples()))];
                            clean(|| search.finish(tallies).unwrap())
                        }
                        Next::Certified(done) => clean(|| *done),
                        Next::Back(..) => panic!("a true reply"),
                    };
                    stores.push(done.store().to_vec());
                    sent.push(clean(|| done.release()));
                }
            }
            let x = clean(|| relay.finish(&sent).unwrap());
            clean(|| drop(pieces::load(&parties[1].seed, d, &stores[1], &x.signatures).unwrap()));
            clean(|| drop(pieces::group(d, &x.record, &x.first, &x.signatures).unwrap()));
        }
    });
}
#[test]
fn a_run_on_groups_leaves_no_mark() {
    use rime_earned::groups::run::{self, KeyGen, Next, Relay};
    on_a_deep_stack(|| {
        let (own, d) = common::runs::enrolled(&Row::find(206).unwrap(), Seeds::Run(3));
        let start = |seed| clean(|| KeyGen::start(seed, &d, 1, &[1; 64]).unwrap());
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = own.iter().map(start).unzip();
        let (mut relay, mut disks) = (clean(|| Relay::new(&d).unwrap()), Vec::new());
        for _ in 0..4 {
            let replies = clean(|| relay.round(&sent).unwrap());
            sent.clear();
            for (k, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
                match clean(|| k.reply(reply).unwrap()) {
                    Next::Round(k, out) => {
                        runs.push(k);
                        sent.push(out);
                    }
                    Next::Certified(done) => {
                        disks.push((*done.kid(), clean(|| done.string(&[9; 32]).unwrap())));
                        sent.push(clean(|| done.release()));
                    }
                }
            }
        }
        let certificate = clean(|| relay.round(&sent).unwrap()).swap_remove(0);
        let (record, kid) = clean(|| relay.record().unwrap());
        clean(|| drop(run::load(&d, &kid, 1, disks[1].1.bytes(), &[9; 32], &certificate).unwrap()));
        clean(|| drop(run::group(&d, &kid, &record, &certificate).unwrap()));
        clean(|| drop((relay, disks)));
    });
}
#[test]
fn a_deal_leaves_no_mark() {
    use rime_earned::groups::{self, Deal, NotTaken, Receiver};
    on_a_deep_stack(|| {
        let c = common::groups::Committee::new(&Row::find(205).unwrap(), Seeds::Run(3), 1);
        let (d, asks) = (&c.description, c.asks(1));
        let x = clean(|| Receiver::start(&c.seeds[1], d, &[1; 64]).unwrap()).0;
        let deal = clean(|| Deal::new(&c.dealer, d, &asks, &[2; 64]).unwrap());
        let drawn = (0..asks.len()).map(|i| clean(|| deal.drawn(i).unwrap())).collect();
        let dealt = clean(|| deal.finish(drawn).unwrap());
        let Err(NotTaken::Stays(x, _)) = clean(|| x.take(&[], &[9; 32])) else { panic!("the receiver") };
        let taken = clean(|| x.take(&dealt.parcels[1], &[9; 32])).ok().expect("a string");
        clean(|| drop(groups::load(d, &dealt.kid, 1, taken.string(), &[9; 32]).unwrap()));
        clean(|| drop(groups::group(d, &dealt.kid, &dealt.record).unwrap()));
        clean(|| drop(taken));
    });
}
#[test]
fn installs_and_the_first_steps_of_a_coordinator_leave_no_mark() {
    on_a_deep_stack(|| {
        for at in ALL {
            let (d, stored) = (&mut Desk::new(at, 53), common::files::stored());
            let file = clean(|| File::install(d.c.group(), &stored).unwrap());
            let (g, set) = (d.keys.group(), d.set);
            let c = clean(|| Coordinator::new(g, file).unwrap());
            clean(|| drop(c.begin(set, &[1; 32]).unwrap()));
            clean(|| drop(c));
            let (_, session, replies) = commits(d);
            clean(|| drop(session.committed(&d.c, &replies).unwrap()));
            let mut host = World::new(&d.keys, &stored, Seeds::Run(1), 0).process(ids(set)[0], 0);
            let mut other = stored.to_vec();
            other[0] ^= 1;
            clean(|| host.install(&LEAD, &d.gid(), &other).unwrap());
            clean(|| drop(host));
        }
    });
}
#[test]
fn an_attempt_has_no_padding() {
    assert_eq!(rime_earned::units::coordinator::padding(), 0);
}
