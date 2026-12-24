//! A placement for a circuit whose bulk is one loop of k equal iterations, k a power of two. One iteration is
//! placed alone, and iteration j takes instance k n + j wherever that placement has instance n, within each
//! kind of bank. So the matrix entries of all iterations differ in the low bits of their instances alone, and
//! an evaluator of the term list values them once. The items outside the loop are placed after them.
//! place::valid judges the result, so nothing rests on this module.
use super::context::Circuit;
use super::context::Csr;
use super::context::Ev;
use super::context::GROUP;
use super::context::K_AND;
use super::context::K_CALL;
use super::context::K_RAW;
use super::context::K_WIRE;
use super::context::Mark;
use super::context::Placement;
use super::context::Shape;
use super::context::Var;
use super::layout::ANDS;
use super::layout::COLS;
use super::layout::Layout;
use super::place;
use super::place::Goal;
use super::place::Memo;
use core::ops::Range;

/// The kinds of items: words, calls, AND slots, plain rows, groups and linear rows.
const KINDS: usize = 6;
/// The bits of a variable below its kind.
const LOW: u64 = (1 << 60) - 1;
/// The items of each kind recorded before a mark.
fn counts(m: &Mark) -> [u32; KINDS] {
    [m.wires, m.calls, m.ands, m.rows, m.groups, m.lins]
}
/// The mark at these counts.
fn mark(c: [u32; KINDS]) -> Mark {
    Mark { wires: c[0], calls: c[1], ands: c[2], rows: c[3], groups: c[4], lins: c[5] }
}

/// The loop: the range of its events, the event that starts its second iteration, and the counts at its start
/// and of one iteration.
struct Loop {
    events: Range<usize>,
    second: usize,
    start: [u32; KINDS],
    size: [u32; KINDS],
}
/// The outermost loop of this site, if its k iterations record the same counts.
fn find(sh: &Shape, site: &str, k: usize) -> Option<Loop> {
    let enter = sh.ev.iter().position(|e| matches!(e, Ev::Enter(s, n) if *s == site && *n as usize == k))?;
    let (mut depth, mut marks) = (0, Vec::new());
    for (i, e) in sh.ev.iter().enumerate().skip(enter) {
        match e {
            Ev::Enter(..) => depth += 1,
            Ev::Iter(_, m) if depth == 1 => marks.push((i, counts(m))),
            Ev::Iter(..) => {}
            Ev::Leave(m) => {
                depth -= 1;
                if depth == 0 {
                    marks.push((i, counts(m)));
                    break;
                }
            }
        }
    }
    let size: [u32; KINDS] = core::array::from_fn(|x| marks[1].1[x] - marks[0].1[x]);
    let equal = marks.windows(2).all(|w| (0..KINDS).all(|x| w[1].1[x] - w[0].1[x] == size[x]));
    let before = sh.ev[..enter].iter().filter(|e| matches!(e, Ev::Enter(..))).count();
    let closed = sh.ev[..enter].iter().filter(|e| matches!(e, Ev::Leave(..))).count();
    (equal && before == closed && marks.len() == k + 1).then(|| Loop {
        events: enter..marks[k].0 + 1,
        second: marks[1].0,
        start: marks[0].1,
        size,
    })
}

/// The part of a recording that holds the items in these ranges, renumbered in order. A column outside the
/// part becomes a fixed address, which outside gives; only the price of a placement reads it.
fn part(sh: &Shape, keep: &[[Range<u32>; KINDS]], ev: Vec<Ev>, outside: impl Fn(Var) -> u64) -> Shape {
    let items = |x: usize| keep.iter().flat_map(move |r| r[x].clone());
    let mut first = Vec::with_capacity(sh.wsz.len() + 1);
    first.push(0u32);
    sh.wsz.iter().for_each(|&s| first.push(first[first.len() - 1] + u32::from(s)));
    let (mut word, mut call, mut run, mut and) = (
        vec![u32::MAX; sh.words as usize],
        vec![u32::MAX; sh.lanes_set.len()],
        vec![u32::MAX; sh.run_order.len()],
        vec![u32::MAX; sh.nand as usize],
    );
    let mut out = Shape::new();
    for g in items(0) {
        for w in first[g as usize]..first[g as usize + 1] {
            word[w as usize] = out.words as u32;
            out.words += 1
        }
        out.wsz.push(sh.wsz[g as usize])
    }
    for u in items(1) {
        let id = sh.run_order[u as usize] as usize;
        (call[id], run[u as usize]) = (out.run_order.len() as u32, out.run_order.len() as u32);
        out.run_order.push(call[id]);
        out.lanes_set.push(u32::MAX);
        out.lanes_fixed.push(Vec::new())
    }
    for a in items(2) {
        and[a as usize] = out.nand as u32;
        out.nand += 1
    }
    let moved = |v: Var| {
        let x = v & LOW;
        let (own, shift) = match v >> 60 {
            K_WIRE => (word[x as usize], 0),
            K_CALL => (call[(x >> 6) as usize], 6),
            K_AND => (and[(x >> 2) as usize], 2),
            _ => return v,
        };
        if own == u32::MAX {
            K_RAW << 60 | outside(v)
        } else {
            v & !LOW | u64::from(own) << shift | x & ((1 << shift) - 1)
        }
    };
    let copy = |to: &mut Csr<Var>, from: &Csr<Var>, i: usize| {
        to.ent.extend(from.row(i).iter().map(|&(v, e)| (moved(v), e)));
        to.ptr.push(to.ent.len() as u32)
    };
    for m in 0..3 {
        items(3).for_each(|i| copy(&mut out.plain[m], &sh.plain[m], i as usize));
        items(4)
            .for_each(|g| (0..GROUP).for_each(|r| copy(&mut out.grp[m], &sh.grp[m], GROUP * g as usize + r)));
    }
    for i in items(5) {
        copy(&mut out.lin, &sh.lin, i as usize);
        let (u, row) = sh.lin_call[i as usize];
        out.lin_call.push((if u == u32::MAX { u } else { run[u as usize] }, row))
    }
    (out.nstmt, out.ev) = (sh.nstmt, ev);
    out
}
/// An event with its marks moved down by the given counts.
fn shifted(e: &Ev, by: impl Fn(usize) -> u32) -> Ev {
    let less = |m: &Mark| mark(core::array::from_fn(|x| counts(m)[x] - by(x)));
    match e {
        Ev::Enter(..) => *e,
        Ev::Iter(i, m) => Ev::Iter(*i, less(m)),
        Ev::Leave(m) => Ev::Leave(less(m)),
    }
}

/// A placed part with the instances that it uses of each kind: calls, AND banks, free instances and row
/// instances.
struct Placed {
    plan: place::Plan,
    lay: Layout,
    at: Placement,
    used: [u32; 4],
}
/// Places a part alone.
fn placed(mut sh: Shape) -> Option<Placed> {
    // The smallest banks and steps of the cut leave the fewest instances unused.
    let goal = Goal { lu: (4, 4), k0: Some(12), ..Goal::default() };
    let (plan, lay, at) = place::solve(&mut sh, &goal, None, &Memo::default())?;
    Some(counted(plan, lay, at))
}
/// A placed part, with the instances that it uses counted.
fn counted(plan: place::Plan, lay: Layout, at: Placement) -> Placed {
    let (a0, w0) = ((lay.nb << lay.lu) as u32, ((lay.nb + lay.na) << lay.lu) as u32);
    let end = |v: &mut dyn Iterator<Item = u32>, from: u32| v.max().map_or(0, |n| n + 1 - from);
    let words = || at.wire.iter().map(|a| a / COLS as u32);
    let slots = at.and.iter().map(|s| s / ANDS as u32);
    let rows = at.row.iter().chain(&at.lin).map(|x| x >> 5);
    let used = [
        end(&mut at.call.iter().copied(), 0),
        end(&mut slots.chain(words().filter(|&n| n < w0)), a0),
        end(&mut words().filter(|&n| n >= w0), w0),
        end(&mut rows.chain(at.group.iter().copied()), 0),
    ];
    Placed { plan, lay, at, used }
}
impl Placed {
    /// The placement with each instance n of a kind moved to base + step n + lane.
    fn moved(&self, base: [u32; 4], step: u32, lane: u32) -> Placement {
        let (a0, w0) =
            ((self.lay.nb << self.lay.lu) as u32, ((self.lay.nb + self.lay.na) << self.lay.lu) as u32);
        let to = |class: usize, n: u32| base[class] + step * n + lane;
        let column = |n: u32| if n < w0 { to(1, n - a0) } else { to(2, n - w0) };
        let map = |v: &[u32], f: &dyn Fn(u32) -> u32| v.iter().map(|&x| f(x)).collect();
        let within = |size: u32, f: &dyn Fn(u32) -> u32, x: u32| size * f(x / size) + x % size;
        Placement {
            wire: map(&self.at.wire, &|a| within(COLS as u32, &column, a)),
            call: map(&self.at.call, &|n| to(0, n)),
            and: map(&self.at.and, &|s| within(ANDS as u32, &column, s)),
            row: map(&self.at.row, &|x| within(32, &|n| to(3, n), x)),
            group: map(&self.at.group, &|n| to(3, n)),
            lin: map(&self.at.lin, &|x| within(32, &|n| to(3, n), x)),
            tags: self.at.tags.clone(),
        }
    }
}

/// The layout and the placement, with banks of 2^lu instances and a cut that keeps whole columns of the first
/// level of the opening after k0 folds. None if the recording has no such loop.
pub fn solve(sh: &mut Shape, site: &str, k: usize, lu: usize, k0: usize) -> Option<(Layout, Placement)> {
    sh.flush();
    let c = sh.counts();
    if !k.is_power_of_two() {
        return None;
    }
    let (l, all, step) = (find(sh, site, k)?, counts(&sh.mark()), k as u32);
    let range =
        |from: &dyn Fn(usize) -> u32, to: &dyn Fn(usize) -> u32| core::array::from_fn(|x| from(x)..to(x));
    let after = |x: usize| l.start[x] + step * l.size[x];
    let ev = sh.ev[l.events.start + 2..l.second].iter().map(|e| shifted(e, |x| l.start[x])).collect();
    let mut one = placed(part(sh, &[range(&|x| l.start[x], &|x| l.start[x] + l.size[x])], ev, |_| 0))?;
    // The rest is priced against the addresses of the iterations, with each kind of bank right after the one
    // before.
    let near = [0, step * one.used[0], step * (one.used[0] + one.used[1]), 0];
    let lanes: Vec<Placement> = (0..step).map(|j| one.moved(near, step, j)).collect();
    let (words, mut run) = (one.at.wire.len() as u64, vec![0u32; sh.lanes_set.len()]);
    let first: u64 = sh.wsz[..l.start[0] as usize].iter().map(|&s| u64::from(s)).sum();
    sh.run_order.iter().enumerate().for_each(|(i, &u)| run[u as usize] = i as u32);
    let address = |v: Var| {
        let x = v & LOW;
        let of = |i: u64, size: u64| (&lanes[(i / size) as usize], (i % size) as usize);
        match v >> 60 {
            K_WIRE => {
                let (p, i) = of(x - first, words);
                u64::from(p.wire[i])
            }
            K_CALL => {
                let (p, i) = of(u64::from(run[(x >> 6) as usize] - l.start[1]), l.size[1].into());
                COLS as u64 * u64::from(p.call[i]) + (x & 63)
            }
            _ => {
                let (p, i) = of((x >> 2) - u64::from(l.start[2]), l.size[2].into());
                let s = u64::from(p.and[i]);
                COLS as u64 * (s / ANDS as u64) + s % ANDS as u64 + ANDS as u64 * (x & 3)
            }
        }
    };
    let later = sh.ev[l.events.end..].iter().map(|e| shifted(e, |x| step * l.size[x]));
    let ev = sh.ev[..l.events.start].iter().copied().chain(later).collect();
    let rest = placed(part(sh, &[range(&|_| 0, &|x| l.start[x]), range(&after, &|x| all[x])], ev, address))?;
    // An iteration placed alone fills its own power of two of row instances before it shares those of its
    // calls. Where that leaves the rest no room, it is placed again in fewer. Only the systems of the module
    // digest take this step, and their pinned layouts rest on it.
    let room = (k << one.lay.mi).saturating_sub(rest.used[3] as usize) / k;
    if cfg!(feature = "module")
        && (one.lay.calls()..one.used[3] as usize).contains(&room)
        && let Some(at) = one.plan.place_within(&one.lay, room)
    {
        one = counted(one.plan, one.lay, at)
    }
    // Each kind of bank holds the iterations, then the rest.
    let need: [usize; 4] = core::array::from_fn(|x| (step * one.used[x] + rest.used[x]) as usize);
    let lg = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
    let (nb, na, sl) = (need[0].div_ceil(1 << lu), need[1].div_ceil(1 << lu), lg(c.stmt).max(6));
    let least = COLS * (((nb + na) << lu) + need[2]) + (1 << sl);
    let mu = lg(least);
    let top = least.next_multiple_of((COLS << lu).max(1 << sl).max(1 << mu.saturating_sub(k0)));
    let lay = Layout { mu, lu, nb, na, mi: lg(need[3]), sl, cut: (1 << mu) - top };
    let base = [0, (nb << lu) as u32, ((nb + na) << lu) as u32, 0];
    let mut rest = rest.moved(core::array::from_fn(|x| base[x] + step * one.used[x]), 1, 0);
    // The arrays of the two parts keep names of their own.
    let named = one.at.tags.iter().flatten().max().map_or(0, |t| t + 1);
    rest.tags.iter_mut().flatten().for_each(|t| *t += named);
    let lanes: Vec<Placement> = (0..step).map(|j| one.moved(base, step, j)).collect();
    let joined = |start: usize, f: &dyn Fn(&Placement) -> &Vec<u32>| {
        let (head, tail) = f(&rest).split_at(start);
        head.iter().chain(lanes.iter().flat_map(f)).chain(tail).copied().collect()
    };
    let at = Placement {
        wire: joined(first as usize, &|p| &p.wire),
        call: joined(l.start[1] as usize, &|p| &p.call),
        and: joined(l.start[2] as usize, &|p| &p.and),
        row: joined(l.start[3] as usize, &|p| &p.row),
        group: joined(l.start[4] as usize, &|p| &p.group),
        lin: joined(l.start[5] as usize, &|p| &p.lin),
        tags: core::array::from_fn(|x| {
            joined(if x == 0 { first as usize } else { l.start[x] as usize }, &|p| &p.tags[x])
        }),
    };
    Some((lay, at))
}
/// Ends a recording with solve's placement, if it is valid and its layout is this one.
pub fn finish(mut sh: Shape, site: &str, k: usize, lay: Layout, k0: usize) -> Option<Circuit> {
    let (found, at) = solve(&mut sh, site, k, lay.lu, k0)?;
    (found == lay && place::valid(&sh, &lay, &at).is_ok()).then(|| sh.finish_placed(lay, at))
}
