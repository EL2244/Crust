//! Both programs for draws on the grid, which are 64 times as large. The first empties its sums of 32 bits after 2^12
//! draws. The second keeps draws in 32 bits where 16 do not hold them.
use super::All;
use super::Asked;
use super::BATCH;
use super::Memory;
use super::Plan;
use super::SIDE;
use super::Slice;
use super::Tables;
use super::Totals;
use super::Worker;
use super::clear;
use super::each;
use super::fold;
use super::gather;
use super::part;
use super::pass_count;
use super::settle;
use crate::Abort;
use crate::Workers;
use crate::class::Class;
use crate::draws::Source;
use crate::room;
use crate::space;
use glaze::ring::Int;
use zeroize::Zeroizing;

/// Batches whose sum fits 32 bits, for values under 2^19.
const RUN: usize = (1 << 12) / BATCH;

/// Some coefficients of one draw, and of all draws.
type Value = [i32; SIDE];
type Values = Zeroizing<Vec<Value>>;

/// The largest size that the sampler returns at the variance num / den: 12 deviations on the top level J, and under
/// 7 2^J on the levels below.
pub(crate) fn most(num: u64, den: u64) -> u64 {
    let mut levels = 0;
    while num > (496 * den) << (2 * levels) {
        levels += 1;
    }
    (144 * num / den).isqrt() + 1 + (7 << levels)
}

/// Whether all draws of a class fit 16 bits.
pub(super) fn short(class: &Class) -> bool {
    let (den, mut fits) = (1 << (16 - 2 * class.list.grid()), true);
    for a in 0..class.m() {
        fits &= most(class.levels[a][0].max(class.levels[a][1]), den) < 1 << 15;
    }
    fits
}

/// The job of worker w in the first program.
#[allow(clippy::too_many_arguments)]
pub(super) fn direct_part(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    asked: &Asked,
    w: usize,
    worker: &mut Worker,
    sums: &mut [gauss::Poly],
    out: &mut [Int],
) -> Result<(), Abort> {
    let (class, m, polys) = (&source.class, source.class.m(), source.class.polys());
    for a in 0..m {
        for run in plan.sets(a, w).chunks(BATCH * RUN) {
            for batch in run.chunks(BATCH) {
                worker.make(source, seeds, a, batch)?;
                gather(class, &asked.idle, batch, &worker.batch, sums);
                worker.count(source, &plan.factors, a, batch);
            }
            for x in 0..asked.idle.len() {
                let (own, to) = (
                    &mut sums[x * m * polys..(x + 1) * m * polys],
                    &mut out[2 * x * polys..2 * (x + 1) * polys],
                );
                fold(class, a, &asked.tables[asked.sized[x]][a], own, to);
            }
        }
    }
    Ok(())
}

/// The job of worker w in the first half of the second program: it keeps its draws.
fn kept_part(
    source: &Source,
    seeds: &[u8],
    plan: &Plan,
    w: usize,
    kept: &mut [&mut [Value]],
) -> Result<Totals, Abort> {
    let (mut worker, mut next, polys) = (Worker::new(source)?, 0, source.class.polys());
    for a in 0..plan.levels.len() {
        for batch in plan.sets(a, w).chunks(BATCH) {
            worker.draw(source, seeds, &plan.factors, a, batch)?;
            for s in 0..kept.len() {
                for x in 0..batch.len() {
                    let from = &worker.batch[polys * x + s * SIDE / 256];
                    kept[s][next + x].copy_from_slice(&from[s * SIDE % 256..][..SIDE]);
                }
            }
            next += batch.len();
        }
    }
    Ok(worker.totals)
}

/// One pass, as in the parent module.
fn pass(t: &Tables, drawn: &[Value], starts: &[usize], memory: &mut Memory) -> Result<Vec<Slice>, Abort> {
    for x in 0..memory.sums.len() {
        clear(&mut memory.sums[x]);
    }
    let mut next = starts.to_vec();
    for a in 0..t.at.len() {
        let table = &mut memory.level[..t.lines[t.n][a]];
        clear(table);
        for w in 0..next.len() {
            let (from, to) = part(t.at[a].len(), w, next.len());
            for x in from..to {
                for c in 0..SIDE {
                    table[t.at[a][x] as usize][c] = drawn[next[w] + x - from][c] as u64;
                }
            }
            next[w] += to - from;
        }
        t.sum(table, t.n, a, false);
        for x in 0..memory.sums.len() {
            t.weigh(&mut memory.sums[x], table, t.n, t.terms[x].0, a, &t.terms[x].1[a]);
        }
    }
    let mut out = Vec::with_capacity(memory.sums.len());
    for x in 0..memory.sums.len() {
        out.push(t.rests(t.terms[x].0, &mut memory.sums[x])?);
    }
    Ok(out)
}

fn passes(t: &Tables, groups: Vec<Values>, starts: &[usize]) -> Result<Vec<Vec<Slice>>, Abort> {
    let mut out = Vec::with_capacity(groups.len());
    if groups.is_empty() {
        return Ok(out);
    }
    let mut memory = t.memory()?;
    for group in groups {
        out.push(pass(t, &group, starts, &mut memory)?);
    }
    Ok(out)
}

/// The second program.
pub(crate) fn all<W: Workers + ?Sized>(source: &Source, seeds: &[u8], workers: &W) -> Result<All, Abort> {
    let (plan, polys) = (Plan::new(source, pass_count(&source.class, workers.count())), source.class.polys());
    let ((starts, count), groups) = (plan.starts(), polys * 256 / SIDE);
    let mut kept = Vec::with_capacity(groups);
    for _ in 0..groups {
        kept.push(room(count, [0i32; SIDE])?);
    }
    let mut items: Vec<(usize, Vec<&mut [Value]>)> = Vec::with_capacity(plan.parts);
    for w in 0..plan.parts {
        items.push((w, space(groups)?));
    }
    for group in kept.iter_mut() {
        let mut left = &mut group[..];
        for w in (0..plan.parts).rev() {
            let (before, own) = left.split_at_mut(starts[w]);
            items[w].1.push(own);
            left = before;
        }
    }
    let sums = each(workers, items, &|(w, mut places)| kept_part(source, seeds, &plan, w, &mut places))?;
    let mut totals = Totals::new(&source.class)?;
    for w in 0..sums.len() {
        totals.add(&sums[w]);
    }
    settle(&mut totals.carried[polys..]);
    let (tables, mut runs) = (Tables::new(&source.class, &plan.levels), Vec::with_capacity(plan.parts));
    for w in 0..plan.parts {
        let (from, to) = part(groups, w, plan.parts);
        runs.push(kept[from..to].iter_mut().map(core::mem::take).collect());
    }
    let made = each(workers, runs, &|run| passes(&tables, run, &starts))?;
    Ok(All { slices: made.into_iter().flatten().collect(), totals })
}
