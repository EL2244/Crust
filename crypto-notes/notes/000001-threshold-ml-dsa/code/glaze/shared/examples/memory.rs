//! The heap bytes of one signer: the peak of the engine, what a pool and a block keep, and what a call needs.
//! Run: cargo run --release -p pingo --example memory [T N ACTIVE]   (all rows: 40 minutes on eight cores, 3 GB)
//! Bytes are those asked of the allocator, without its own overhead, the stack, the key and the requests. A reply counts
//! while its call runs, and a list that grows counts beside its old place. What a block keeps is what its close frees,
//! and a call needs its peak less the larger of what is kept before and after it. Each figure is the most over the
//! signers, but that of ahead is for an active signer. Keys are dealt. The engine runs alone on replies of zeros, since
//! its sizes read no value, and once for each row in an honest pool. Blocks take dealt coins, under which all attempts pass.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
#[path = "../tests/engine_support/mod.rs"]
mod engine_support;
#[path = "../tests/common/peak.rs"]
mod peak;

use common::rig::{CTX, MSG};
use common::{Source, bound};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use peak::watch;
use pingo::bound::Form;
use pingo::engine::{Engine, Layout, Next, levels, message_bits};
use pingo::key::Key;
use pingo::params::{MOST_ATTEMPTS, ROWS, Row, row};
use pingo::session::Approval;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const SEEDS: Seeds = Seeds::Fixed("memory");
const SIZES: [usize; 6] = [1, 3, 10, 65, 256, 513];
const KEPT: [&str; 4] = ["Commit", "Reveal", "Score", "Prove"];
const CALLS: [&str; 6] = ["Commit", "Ahead", "Reveal", "Score", "Prove", "Answer"];

/// A call: its name, and the bytes of the signer before it, after it and at its peak.
type Line = (&'static str, isize, isize, isize);
/// A signer's pool with its calls.
type Seen<P> = (Option<P>, Vec<Line>);
/// A block to run, whether its signers work ahead, and whether it goes on from Prove to Answer and close.
type Block = (usize, bool, bool);

fn note(lines: &mut Vec<Line>, step: &'static str, call: impl FnOnce() -> Vec<u8>) -> Vec<u8> {
    let before = lines.last().map_or(0, |l| l.2);
    let (out, left, most) = watch(call);
    lines.push((step, before, before + left - out.capacity() as isize, before + most));
    out
}

/// One call at each of the first places. In a block of turn 0 the active signers come first.
fn each<P: Send, E: std::fmt::Debug>(
    step: &'static str,
    all: &mut [Seen<P>],
    call: impl Fn(usize, &mut P) -> Result<Vec<u8>, E> + Sync,
) -> Vec<Vec<u8>> {
    let one =
        |(p, s): (usize, &mut Seen<P>)| note(&mut s.1, step, || call(p, s.0.as_mut().unwrap()).expect(step));
    all.par_iter_mut().enumerate().map(one).collect()
}

/// Closes all blocks and drops the pools. The counts start at zero on a ready pool, so they are moved up by its bytes.
fn end<P: Send>(
    mut all: Vec<Seen<P>>,
    blocks: usize,
    close: impl Fn(&mut P, usize) + Sync,
) -> Vec<Vec<Line>> {
    each("Close all", &mut all, |_, x| Ok::<_, ()>(((0..blocks).for_each(|b| close(x, b)), Vec::new()).1));
    let one = |(pool, mut lines): Seen<P>| {
        note(&mut lines, "Drop", || (drop(pool), Vec::new()).1);
        let ready = -lines.last().unwrap().2;
        lines.into_iter().map(|l| (l.0, l.1 + ready, l.2 + ready, l.3 + ready)).collect()
    };
    all.into_iter().map(one).collect()
}

fn approvals(keys: &[Arc<Key>]) -> Vec<Approval> {
    keys[0]
        .set()
        .iter()
        .map(|&i| common::approval(&(keys[0].group().did, keys[0].group().kid), keys[0].set(), i, CTX, MSG))
        .collect()
}

/// Answered blocks, and those among them whose sum fits the format.
static ENDS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

fn check(keys: &[Arc<Key>], sig: Option<Vec<u8>>) {
    ENDS[..1 + sig.is_some() as usize].iter().for_each(|x| _ = x.fetch_add(1, Relaxed));
    sig.iter().for_each(|s| harness::stock::assert_verifies(&keys[0].group().public.pk, CTX, MSG, s));
}

fn plain(keys: &[Arc<Key>], layout: Layout, blocks: &[Block]) -> Vec<Vec<Line>> {
    let (row, yes) = (keys[0].group().d.row, approvals(keys));
    let run =
        common::pool(&mut Meter::new(row.n), keys, layout, Source::Middle(0), SEEDS, 0, &|_, _| {}).unwrap();
    let (c, mut s): (_, Vec<_>) =
        (run.coordinator, run.pools.into_iter().take(row.t).map(|p| (p, vec![])).collect());
    for &(b, ahead, answer) in blocks {
        let m = c.commit(b);
        let sent = each("Commit", &mut s[..row.active], |p, x| x.commit(&m, &fixed("commit", p as u64)));
        if ahead {
            each("Ahead", &mut s, |_, x| x.ahead(b).map(|()| Vec::new()));
        }
        let (mut v, m) = c.reveal(c.committed(b, &sent).unwrap(), CTX, MSG).unwrap();
        let sent = each("Reveal", &mut s, |p, x| x.reveal_for(&m[p], &yes[p]));
        let m = c.revealed(&mut v, &sent).unwrap();
        let sent = each("Score", &mut s[..row.active], |p, x| x.score(&m, &fixed("score", p as u64)));
        let m = c.scored(&mut v, &sent).unwrap().expect("a call").1;
        let sent = each("Prove", &mut s[..row.active], |_, x| x.prove(&m));
        if answer {
            let m = c.proved(&mut v, &sent).unwrap();
            check(keys, c.answered(v, &each("Answer", &mut s, |p, x| x.answer(&m[p]))).unwrap());
            each("Close", &mut s, |_, x| Ok::<_, ()>((x.close(b), Vec::new()).1));
        }
    }
    end(s, layout.blocks, |x, b| x.close(b))
}

fn bound(keys: &[Arc<Key>], form: Form, layout: Layout, blocks: &[Block]) -> Vec<Vec<Line>> {
    let (row, yes, own) = (keys[0].group().d.row, approvals(keys), bound::bind_as(keys, form));
    let run = bound::pool(&mut Meter::new(row.n), &own, layout, Source::Middle(0), SEEDS, 0, false).unwrap();
    let (c, mut s): (_, Vec<_>) =
        (run.coordinator, run.signers.into_iter().flatten().map(|p| (Some(p.pool), vec![])).collect());
    for &(b, ahead, answer) in blocks {
        let m = c.commit(b);
        let sent = each("Commit", &mut s[..row.active], |p, x| x.commit(&m, &fixed("commit", p as u64)));
        if ahead {
            each("Ahead", &mut s, |_, x| x.ahead(b).map(|()| Vec::new()));
        }
        let (mut v, m) = c.reveal(c.committed(b, &sent).unwrap(), CTX, MSG).unwrap();
        let sent = each("Reveal", &mut s, |p, x| x.reveal_for(&m[p], &yes[p]));
        let m = c.revealed(&mut v, &sent).unwrap();
        let sent = each("Score", &mut s[..row.active], |p, x| x.score(&m[p]));
        let m = c.scored_from(&mut v, &sent, 0).unwrap().expect("a call").1;
        let sent = each("Prove", &mut s, |p, x| x.prove(&m[p]));
        if answer {
            let m = c.proved(&mut v, &sent).unwrap().expect("proofs");
            check(keys, c.answered(v, &each("Answer", &mut s, |p, x| x.answer(&m[p]))).unwrap());
            each("Close", &mut s, |_, x| Ok::<_, ()>((x.close(b), Vec::new()).1));
        }
    }
    end(s, layout.blocks, |x, b| x.close(b))
}

fn run(keys: &[Arc<Key>], form: Option<Form>, layout: Layout, blocks: &[Block]) -> Vec<Vec<Line>> {
    form.map_or_else(|| plain(keys, layout, blocks), |f| bound(keys, f, layout, blocks))
}

/// The peak of the engine at one place, on replies of zeros.
fn engine(held: &engine_support::Held, row: &Row, layout: Layout) -> isize {
    let rounds = 1..27 + levels(row, layout).len();
    let replies: Vec<_> = rounds.map(|r| vec![0u8; message_bits(row, layout, r).div_ceil(8)]).collect();
    let all = || {
        let mut e = Engine::start_on(&held.parts(), &[1; 64], layout).unwrap().0;
        for reply in &replies {
            let Ok(Next::Send(next, _)) = e.step_on(&held.parts(), reply) else { panic!("a step") };
            e = next;
        }
        assert!(e.at_verdict());
    };
    watch(all).2
}

/// The peaks of an honest pool under late binding, up to the engine's last message and from there to Ready.
fn making(keys: &[Arc<Key>], row: &Row, layout: Layout) -> (isize, isize, isize) {
    let own = bound::bind_as(keys, Form::Late);
    let run = bound::pool(&mut Meter::new(row.n), &own, layout, Source::Engine, SEEDS, 0, true).unwrap();
    let again = |s: &bound::Signer| {
        let log = s.log.as_ref().unwrap();
        let (mut copy, mut lines) = (s.copy_before(log.len()), Vec::new());
        copy.log = None;
        for (step, m, reply) in log {
            let name = if let bound::Step::Start | bound::Step::Coins = step { "engine" } else { "after" };
            assert_eq!(&note(&mut lines, name, || copy.step(step, m).unwrap()), reply);
        }
        let most = |name| lines.iter().filter(|l| l.0 == name).map(|l| l.3).max().unwrap();
        (most("engine"), most("after"), lines.last().unwrap().2)
    };
    let all: Vec<_> = run.signers.par_iter().flatten().map(again).collect();
    all.into_iter().fold((0, 0, 0), |a, x| (a.0.max(x.0), a.1.max(x.1), a.2.max(x.2)))
}

fn engines(keys: &[Arc<Key>], row: &Row) {
    let (group, one) = (engine_support::group(row, 1), |attempts| Layout { blocks: 1, attempts });
    let held = &group[0];
    // The first level folds only two blocks just past a power of 8 in the count of products, which needs the most.
    let past = |&k: &usize| levels(row, one(k)).len() > levels(row, one(k - 1)).len();
    let steps: Vec<usize> = (2..MOST_ATTEMPTS).filter(past).collect();
    let many = |blocks| Layout { blocks, attempts: 1 };
    let all: Vec<_> =
        steps.iter().map(|&k| one(k)).chain((1..=200).flat_map(|k| [one(k), many(k)])).collect();
    let mut peaks: Vec<_> = all.par_iter().map(|&l| (l.count() as isize, engine(held, row, l))).collect();
    // The order of the seeds, which the engine forms first, differs a little among the places.
    peaks.extend(group.iter().map(|h| (1, engine(h, row, one(1)))));
    let top = peaks[steps.len() - 1];
    let slope = top.1 / top.0 + 1;
    let above = peaks.iter().map(|x| x.1 - slope * x.0).max().unwrap();
    let usual = Layout { blocks: 100, attempts: 10 };
    println!("engine: attempts and peak {:?}", &peaks[..steps.len()]);
    println!("engine: at most {slope} an attempt above {above}, on these counts and on 1 to 200 attempts");
    let (first, later, ready) = making(keys, row, usual);
    let alone = engine(held, row, usual);
    println!(
        "engine: 100 blocks of 10: alone {alone}, in a pool {first}, from Roots to Ready {later}, ready {ready}"
    );
}

/// The least and the most of each figure.
type Ends = BTreeMap<(&'static str, &'static str), (isize, isize)>;

fn blocks(keys: &[Arc<Key>], row: &Row, name: &'static str, form: Option<Form>, ends: &mut Ends) {
    let mut put = |what, x: isize| {
        let e = ends.entry((name, what)).or_insert((x, x));
        *e = (e.0.min(x), e.1.max(x));
    };
    let (turns, mut needs, mut own) = (row.turns(), Vec::new(), None);
    let left = |all: &[Vec<Line>]| all.iter().map(|l| l[l.len() - 1].1).max().unwrap();
    let layout = |m, attempts| Layout { blocks: m * turns, attempts };
    let (two, four) = (left(&run(keys, form, layout(2, 1), &[])), left(&run(keys, form, layout(4, 1), &[])));
    let slot = (four - two) / (2 * turns) as isize;
    let (bare, lists) = (two - slot * 2 * turns as isize, turns * row.active);
    println!(
        "{name}: a pool keeps {bare} for {lists} lists of points of kappa, and {slot} for each block, own or not"
    );
    put("a pool, apart from its blocks", bare);
    put("the same for each list of points", bare / lists as isize);
    for k in SIZES {
        let all = run(keys, form, layout(2, k), &[(0, false, true), (turns, true, true)]);
        // The first block of each active signer, above what is left after its close.
        let first = |l: &Vec<Line>, of: &dyn Fn(&Line) -> Option<isize>| {
            l.iter().find_map(of).unwrap() - l.iter().find(|x| x.0 == "Close").unwrap().2
        };
        let most = |of: &dyn Fn(&Line) -> Option<isize>| {
            all[..row.active].iter().map(|l| first(l, of)).max().unwrap()
        };
        let (ready, kept) = (most(&|x| Some(x.1)), KEPT.map(|s| most(&|x| (x.0 == s).then_some(x.2))));
        let of =
            |s, f: &dyn Fn(&Line) -> isize| all.iter().flatten().filter(|x| x.0 == s).map(f).max().unwrap();
        let need = CALLS.map(|s| of(s, &|x| x.3 - x.1.max(x.2)));
        let ahead = all[0].iter().find(|x| x.0 == "Ahead").map(|x| x.2 - x.1).unwrap();
        println!(
            "{name}, blocks of {k}: Ready {ready}, {KEPT:?} {kept:?}, ahead {ahead}; calls need {need:?}"
        );
        // A tree has two nodes of 64 bytes for each place of a leaf. The two bytes of a coin stay with the pool at a close.
        let (tree, count) = (128 << pingo::tree::depth(k), k as isize);
        assert_eq!(*own.get_or_insert(ready - tree), ready - tree);
        put("an own block at Ready, less its tree, with its place in the pool", ready - tree + slot);
        put("the tree, for each attempt", tree / count);
        put("Commit, above Ready, for each attempt", (kept[0] - ready) / count);
        put("Reveal, above Ready, for each attempt", (kept[1] - ready) / count);
        put("Score, above Ready, for each attempt", (kept[2] - ready) / count);
        put("Score, above Commit, for each attempt", (kept[2] - kept[0]) / count);
        put("Prove", kept[3]);
        put("ahead, for each other active signer", ahead / (row.active as isize - 1));
        needs.push((count, need));
    }
    let ((few, low), (many, high)) = (needs[4], needs[5]);
    let slope = (0..CALLS.len()).map(|c| (high[c] - low[c]) / (many - few) + 1).max().unwrap();
    put("a call, for each attempt", slope);
    put("a call, above this", needs.iter().flat_map(|(k, n)| n.map(|x| x - slope * k)).max().unwrap());
}

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap_or(0)).collect();
    let rows: Vec<Row> =
        if a.len() == 3 { row(a[0], a[1], a[2]).into_iter().collect() } else { ROWS.to_vec() };
    let (forms, mut ends) =
        ([("plain", None), ("bound", Some(Form::Bound)), ("late", Some(Form::Late))], Ends::new());
    peak::control();
    println!("calls: {CALLS:?}");
    for row in &rows {
        println!("\n{} of {}, {} active", row.t, row.n, row.active);
        let keys = common::dealt(row, &Vec::from_iter(0..row.t), SEEDS).1;
        engines(&keys, row);
        forms.iter().for_each(|&(name, form)| blocks(&keys, row, name, form, &mut ends));
        if (row.t, row.active) == (5, 5) {
            let (layout, all) =
                (Layout { blocks: 200, attempts: 1 }, Vec::from_iter((0..200).map(|b| (b, false, false))));
            let held = |form| run(&keys, form, layout, &all).iter().flatten().map(|l| l.2).max().unwrap();
            let peak = engine(&engine_support::group(row, 1)[0], row, layout);
            println!("200 blocks of one attempt, all proved: {:?}; engine {peak}", forms.map(|f| held(f.1)));
        }
    }
    let [answered, signed] = ENDS.each_ref().map(|x| x.load(Relaxed));
    println!(
        "\n{signed} of {answered} answered blocks gave a signature, and the stock verifiers accept each"
    );
    println!("least and most over these rows and blocks of {SIZES:?}");
    ends.iter().for_each(|((form, what), (low, high))| println!("{form}: {what}: {low} to {high}"));
}
