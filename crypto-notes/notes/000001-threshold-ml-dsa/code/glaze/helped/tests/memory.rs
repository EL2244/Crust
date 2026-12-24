//! The memory of a signer with helpers online, step by step: what its pool keeps, the peak inside each call and the
//! depth of stack. The bounds are those of pingo's README, with the one change that this crate's README names.
//! Run with --nocapture to see the figures.
#[allow(dead_code)]
mod common;
use common::{approval, keys};
use glaze_helped::Layout;
use glaze_helped::coordinator::{After, Coordinator};
use glaze_helped::keygen::{self, KeyGen, Next, Relay};
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::session::Pool;
use harness::seed::Seeds;
use pingo::engine::levels;
use rayon::prelude::*;
use std::alloc::{GlobalAlloc, Layout as Block, System};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::hint::black_box;

thread_local! {
    /// The bytes that this thread holds, and their greatest count.
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

struct Count;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, block: Block) -> *mut u8 {
        let (now, most) = HELD.get();
        HELD.set((now + block.size() as isize, most.max(now + block.size() as isize)));
        unsafe { System.alloc(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Block) {
        let (now, most) = HELD.get();
        HELD.set((now - block.size() as isize, most));
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

const DEPTH: usize = 1 << 21;

#[inline(never)]
fn paint() {
    black_box(&mut [0xa5u8; DEPTH]);
}

/// The bytes below this call that differ from the paint, up to the deepest.
#[allow(unsafe_code)]
#[inline(never)]
fn touched() -> usize {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: paint has touched these bytes of a stack that is larger than DEPTH, so each read is of mapped memory.
    let painted = |i: &usize| unsafe { ((top - i) as *const u8).read_volatile() } == 0xa5;
    (1..DEPTH - 4096).rev().find(|i| !painted(i)).unwrap_or(0)
}

/// A signer, with the bytes that it keeps.
struct Signer {
    party: usize,
    pool: Pool,
    kept: isize,
}

/// For each step the most that a signer keeps after it, holds during it above what it keeps before or after, holds in
/// all, and takes of the stack.
type Figures = BTreeMap<&'static str, [isize; 4]>;

fn round(
    (figures, name): (&mut Figures, &'static str),
    signers: &mut [Signer],
    places: &[usize],
    step: impl Fn(usize, &mut Signer) -> Vec<u8> + Sync,
) -> Vec<Vec<u8>> {
    let one = |(place, s): (usize, &mut Signer)| {
        paint();
        HELD.set((0, 0));
        let out = step(place, s);
        let ((now, most), depth, before) = (HELD.get(), touched(), s.kept);
        s.kept += now - out.capacity() as isize;
        (place, out, [s.kept, before + most - before.max(s.kept), before + most, depth as isize])
    };
    let mut all: Vec<_> =
        signers.par_iter_mut().enumerate().filter(|x| places.contains(&x.0)).map(one).collect();
    all.sort_by_key(|x| places.iter().position(|&p| p == x.0));
    let most = figures.entry(name).or_default();
    all.iter().for_each(|x| (0..4).for_each(|i| most[i] = most[i].max(x.2[i])));
    all.into_iter().map(|x| x.1).collect()
}

/// A pool on the engine, and its first blocks, each as far as it comes.
fn measured(plan: &Plan, layout: Layout, blocks: usize) -> Figures {
    let (n, seeds) = (plan.row().base.n, Seeds::Fixed("memory"));
    let (set, named) = keys::sets(plan, 0);
    let own = keys::keys(&keys::deal(plan, &seeds.get("deal", 0, 0)).unwrap().0, &set, &named);
    let (mut c, request) = Coordinator::new(own[0].group().clone(), &set, &named, layout).unwrap();
    let name = |key: &std::sync::Arc<glaze_helped::key::Key>| {
        HELD.set((0, 0));
        let (pool, out) =
            Pool::name(key.clone(), &request, layout, &seeds.get("name", key.party(), 0)).unwrap();
        (Signer { party: key.party(), pool, kept: HELD.get().0 - out.capacity() as isize }, out)
    };
    let (mut s, fresh): (Vec<_>, Vec<_>) = own.iter().map(name).unzip();
    let (all, mut f, list): (Vec<_>, _, _) =
        ((0..s.len()).collect(), Figures::new(), c.named(&fresh).unwrap());
    let mut sent = round((&mut f, "engine"), &mut s, &all, |_, x| x.pool.start(&list).unwrap());
    let roots = loop {
        match c.coins(&sent).unwrap() {
            After::Coins(m) => {
                sent = round((&mut f, "engine"), &mut s, &all, |_, x| x.pool.coins(&m).unwrap())
            }
            After::Roots(m) => {
                let step = |p: usize, x: &mut Signer| x.pool.roots(&m[p], &seeds.get("roots", p, 0)).unwrap();
                break round((&mut f, "roots"), &mut s, &all, step);
            }
        }
    };
    let lists = c.rooted(&roots).unwrap();
    let points = round((&mut f, "toss"), &mut s, &all, |p, x| x.pool.toss(&lists[p]).unwrap());
    let toss = c.tossed(&points).unwrap();
    round((&mut f, "ready"), &mut s, &all, |_, x| x.pool.ready(&toss).map(|()| Vec::new()).unwrap());
    let counted = |x: &Signer| x.pool.stored() as isize == x.kept + size_of::<Pool>() as isize;
    assert!(s.iter().all(counted), "stored counts what a ready pool keeps");
    let v = set[..plan.row().base.f + 1].iter().map(|i| 1u64 << i).sum();
    for b in 0..blocks {
        s.iter_mut().for_each(|x| x.kept = 0);
        let (actives, fresh) = (c.actives(b), |what, p| seeds.get(what, p, b as u64));
        round((&mut f, "ahead"), &mut s, &all, |_, x| x.pool.ahead(b).map(|()| Vec::new()).unwrap());
        s.iter_mut().for_each(|x| x.kept = 0);
        let step = |p, x: &mut Signer| x.pool.commit(&c.commit(b), &fresh("commit", p)).unwrap();
        let sent = round((&mut f, "commit"), &mut s, &actives, step);
        let (mut block, each) = c.reveal(c.committed(b, &sent).unwrap(), v, b"", b"m").unwrap();
        let sent = round((&mut f, "reveal"), &mut s, &all, |p, x| {
            let word = approval(own[0].group(), &set, x.party, b"", b"m");
            let out =
                if (v >> x.party) & 1 == 1 { x.pool.approve(&each[p], &word) } else { x.pool.help(&each[p]) };
            out.unwrap()
        });
        let mut replies = vec![Vec::new(); n];
        s.iter().zip(sent).for_each(|(x, m)| replies[x.party] = m);
        let request = c.revealed(&mut block, &replies).unwrap();
        let step = |p, x: &mut Signer| x.pool.score(&request, &fresh("score", p)).unwrap();
        let sent = round((&mut f, "score"), &mut s, &actives, step);
        if let Some((_, request)) = c.scored(&mut block, &sent).unwrap() {
            let sent = round((&mut f, "prove"), &mut s, &actives, |_, x| x.pool.prove(&request).unwrap());
            let each = c.proved(&mut block, &sent).unwrap();
            round((&mut f, "answer"), &mut s, &all, |p, x| x.pool.answer(&each[p]).unwrap());
        }
        s.iter_mut().for_each(|x| x.pool.close(b));
    }
    f
}

/// Runs on threads whose stacks hold the paint.
fn painted<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    rayon::ThreadPoolBuilder::new().stack_size(4 * DEPTH).build().unwrap().install(work)
}

/// Three pools of a row: blocks of one attempt in each turn, blocks of 16, and the least count of attempts at which the
/// engine's check takes this many levels, where it needs the most for an attempt.
fn keeps_to_the_bounds(kind: Kind, n: usize, active: usize, depth: usize) {
    let plan = keys::plan(&find(kind, false, n, active).unwrap());
    let (row, layout) = (plan.row().base, |blocks, attempts| Layout { blocks, attempts });
    let step = (1..).find(|&count| levels(&row, layout(1, count)).len() == depth).unwrap();
    for (layout, blocks) in [(layout(row.t, 1), row.t), (layout(8, 16), 8), (layout(1, step), 0)] {
        let f = painted(|| measured(&plan, layout, blocks));
        println!("{kind:?} {n} {active}, {} x {}: {f:?}", layout.blocks, layout.attempts);
        let (count, each) = (layout.count() as isize, layout.attempts as isize);
        let engine = [27_000, 36_000, 40_000][(row.t > 5) as usize + (row.t > 13) as usize];
        assert!(f["engine"][2] <= 250_000 + engine * count);
        let fixed = if (n, active) == (11, 9) { 410_000 } else { 300_000 };
        assert!(f["ready"][0] <= fixed + 16_000 * layout.blocks as isize + 300 * count);
        let kept = [("ahead", 9_000 * active as isize), ("score", 25_000 * each), ("prove", 300_000)];
        assert!(kept.iter().all(|(step, most)| f.get(step).is_none_or(|x| x[0] <= *most)));
        assert!(f.iter().all(|(&step, x)| step == "engine" || x[1] <= 1_500_000 + 10_000 * each));
        assert!(f.values().all(|x| x[3] <= 290 << 10) && (each != 16 || f.contains_key("answer")));
    }
}

#[test]
fn pools_of_up_to_11_signers() {
    let rows = [(Kind::Ramp, 5, 3), (Kind::Triangle, 7, 4), (Kind::Ramp, 9, 7), (Kind::Ramp, 11, 9)];
    rows.iter().for_each(|&(kind, n, active)| keeps_to_the_bounds(kind, n, active, 6));
}

#[test]
#[ignore = "takes minutes"]
fn larger_pools_and_up_to_17_signers() {
    let rows = [(Kind::Ramp, 5, 3), (Kind::Ramp, 13, 13), (Kind::Ramp, 17, 17), (Kind::Teams, 25, 12)];
    rows.iter().for_each(|&(kind, n, active)| keeps_to_the_bounds(kind, n, active, 7));
}

/// The depth of stack of a call.
fn depth<T>(most: &mut usize, call: impl FnOnce() -> T) -> T {
    paint();
    let out = call();
    *most = touched().max(*most);
    out
}

#[test]
fn the_stack_of_key_generation() {
    for (kind, stock) in [(Kind::Ramp, false), (Kind::Triangle, true)] {
        let (plan, seeds) = (keys::plan(&find(kind, stock, 5, 3).unwrap()), Seeds::Fixed("memory"));
        let most = painted(|| {
            let (made, mut most) = (keys::generated(&mut harness::Meter::new(5), &plan, seeds), 0);
            let (d, kid, seed) = (&made.description, &made.group.kid, |i| seeds.get("party", i, 0));
            depth(&mut most, || keygen::enrol(&seed(0)));
            let start =
                |i| KeyGen::start(&seed(i), &keygen::digest(d), i, d, &seeds.get("run", i, 0)).unwrap();
            let (mut runs, mut sent): (Vec<_>, Vec<_>) =
                (0..5).map(|i| depth(&mut most, || start(i))).unzip();
            let mut relay = Relay::new(d).unwrap();
            while !runs.is_empty() {
                let replies = relay.round(&sent).unwrap();
                sent.clear();
                for (run, m) in std::mem::take(&mut runs).into_iter().zip(&replies) {
                    if let Next::Send(run, out) = depth(&mut most, || run.reply(m).unwrap()) {
                        runs.push(*run);
                        sent.push(out);
                    }
                }
            }
            depth(&mut most, || keygen::verify(d, kid, &made.record, &made.certificate).unwrap());
            let store =
                depth(&mut most, || keygen::load(d, (kid, 0), &made.disks[0], &made.certificate).unwrap());
            let (set, named) = keys::sets(&plan, 0);
            depth(&mut most, || store.key(&set, &named).unwrap());
            most
        });
        println!("{kind:?}: {most}");
        assert!(most <= 750 << 10);
    }
}
