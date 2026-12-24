//! The points that a party gives in a run.
use crate::count;
use crate::count::Count;
use crate::count::Table;
use crate::items::Near;
use crate::key::Share;
use crate::pool::Pool;
use crate::profile::HIGH_ENTRIES;
use crate::profile::LOW;
use crate::profile::LOW_ENTRIES;
use crate::sign::NONCE;
use crate::sign::PARTS;
use crate::sign::Script;
use crate::sign::Try;
use crate::sign::Want;
use mldsa::Poly;
use mldsa::Q;
use mldsa::ring;
use seed_engine::fp;
use seed_engine::run::Run;
use seed_engine::wire::copy_bits;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// 1 / 16 modulo q.
const SIXTEENTH: u32 = 7856641;

/// The places in the pool of an attempt and of its K.
pub(crate) type At = (usize, usize);

/// The slots of a part of an attempt.
fn near(pool: &Pool, at: At, part: usize) -> &Near {
    if part == 0 {
        &pool.attempts[at.0].low.near
    } else if part == 1 {
        &pool.parts[at.1].item.near
    } else {
        &pool.attempts[at.0].fresh.near
    }
}

/// Reads polynomial i of a vector of points.
fn signed(points: &[u32], i: usize, to: &mut [i32; 256]) {
    for k in 0..256 {
        to[k] = points[256 * i + k] as i32;
    }
}

/// Appends sums under 49 times the modulus in size, modulo p if short is set and else modulo q.
fn put_reduced(out: &mut Vec<u32>, sum: &[i32; 256], short: bool) {
    for k in 0..256 {
        out.push(if short {
            fp::reduce((sum[k] as u32).wrapping_add(49 * fp::MOD))
        } else {
            ring::reduce((sum[k] as u32).wrapping_add(49 * Q) as u64)
        });
    }
}

/// c times polynomials of points, modulo p if short is set and else modulo q. The sums stay under 49 q.
pub fn times(c: &Poly, points: &[u32], short: bool) -> Vec<u32> {
    let (mut out, mut s) = (Vec::with_capacity(points.len()), [0i32; 256]);
    for i in 0..points.len() / 256 {
        signed(points, i, &mut s);
        let mut sum = ring::challenge_times(c, &s);
        put_reduced(&mut out, &sum, short);
        sum.zeroize();
    }
    s.zeroize();
    out
}

/// Adds lane from of each of the m planes of source to lane to of target.
fn add_lane(m: usize, target: &mut [u64], to: usize, source: &[u64], from: usize) {
    let (a, b) = (target.len() / m, source.len() / m);
    for c in 0..m {
        target[c * a + to / 64] ^= ((source[c * b + from / 64] >> (from % 64)) & 1) << (to % 64);
    }
}

/// Adds the entries of slot j among slots that a set holds, one bit for each of count entries.
fn add_set(
    m: usize,
    target: &mut [u64],
    to: usize,
    source: &[u64],
    (set, count): (u64, usize),
    slots: usize,
    j: usize,
) {
    for l in 0..count {
        if (set >> l) & 1 == 1 {
            add_lane(m, target, to, source, slots * l + j);
        }
    }
}

/// The left (side 0) or right factors of Mark in slot j among slots.
fn factors(m: usize, out: &mut [u64], near: &Near, table: &Table, side: usize, slots: usize, j: usize) {
    for i in 0..table.rows.len() {
        let (h, row) = table.rows[i];
        if side == 0 {
            add_lane(m, out, slots * i + j, &near.high, slots * h + j);
        } else {
            add_set(m, out, slots * i + j, &near.low, (row as u64, LOW_ENTRIES), slots, j);
        }
    }
}

/// One side of Mark.
pub fn mark(m: usize, near: &Near, v: &[u32], side: usize) -> Vec<u64> {
    let slots = v.len();
    let mut out = if side == 2 { near.lambda.clone() } else { vec![0; m * (3 * slots).div_ceil(64)] };
    for j in 0..slots {
        let table = count::table(v[j]);
        if side == 2 {
            add_set(m, &mut out, j, &near.high, (table.full, HIGH_ENTRIES), slots, j);
        } else {
            factors(m, &mut out, near, &table, side, slots, j);
        }
    }
    out
}

/// The points of y that lie in a slot, with zeros elsewhere.
fn nonce(t: &Try, pool: &Pool, at: At, slot: usize) -> Vec<u32> {
    let mut y = vec![0; NONCE];
    if t.facts.long[0] == slot {
        y[..768].copy_from_slice(&pool.parts[at.1].item.y);
    }
    if t.facts.long[1] == slot {
        y[768..].copy_from_slice(&pool.attempts[at.0].fresh.y);
    }
    y
}

/// Cuts a vector into polynomials.
pub fn unflatten(flat: &[u32], to: &mut [Poly]) {
    for i in 0..to.len() {
        to[i].copy_from_slice(&flat[256 * i..256 * (i + 1)]);
    }
}

/// c s_2 in slot 0, and zeros elsewhere.
fn low_shift(share: &Share, t: &Try, slot: usize) -> Vec<u32> {
    if slot == 0 { times(&t.c, &share.long[NONCE..], false) } else { vec![0; LOW] }
}

/// Subtracts w.
pub fn less(out: &mut [u32], w: &[Poly; 6]) {
    for n in 0..LOW {
        out[n] = ring::sub(out[n], w[n / 256][n % 256]);
    }
}

/// Adds the gate and the public term.
fn add_gate(out: &mut [u32], w1: &[Poly; 6], gate: &[u32]) {
    for n in 0..LOW {
        let public = ring::mul((Q - 1) / 2 - w1[n / 256][n % 256], SIXTEENTH);
        out[n] = ring::add(out[n], ring::add(gate[n], public));
    }
}

/// The part of V in a slot.
fn low(share: &Share, t: &Try, pool: &Pool, at: At, gate: &[u32], slot: usize) -> Vec<u32> {
    let (mut y, mut polys, mut w) = (nonce(t, pool, at, slot), [[0; 256]; 5], [[0; 256]; 6]);
    unflatten(&y, &mut polys);
    share.group.a.times(&polys, &mut w);
    let mut out = low_shift(share, t, slot);
    less(&mut out, &w);
    if slot == 0 {
        add_gate(&mut out, &t.w1, gate);
    }
    y.zeroize();
    polys.zeroize();
    w.zeroize();
    out
}

/// The part of z in a slot.
fn release(share: &Share, t: &Try, pool: &Pool, at: At, slot: usize) -> Vec<u32> {
    let mut out = nonce(t, pool, at, slot);
    if slot == 0 {
        let shift = Zeroizing::new(times(&t.c, &share.long[..NONCE], false));
        for n in 0..NONCE {
            out[n] = ring::add(out[n], shift[n]);
        }
    }
    out
}

/// count lanes of each of m planes, from lane from on.
fn top(m: usize, planes: &[u64], from: usize, count: usize) -> Vec<u64> {
    let (words, each) = (count.div_ceil(64), planes.len() / m);
    let mut out = vec![0; m * words];
    for c in 0..m {
        copy_bits(&mut out[c * words..(c + 1) * words], 0, &planes[c * each..], from, count);
    }
    out
}

/// The shifts e of a part, from the points of the key modulo p.
pub fn shifts(c: &Poly, key: &[u32], part: usize) -> Vec<u32> {
    let (from, to) = ([NONCE, 0, 768][part], [NONCE + LOW, 768, NONCE][part]);
    times(c, &key[from..to], true)
}

/// The vectors b of these slots of the test, one after another.
pub fn inner(b: &[u32], held: &[usize], size: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(size * held.len());
    for k in 0..size * held.len() {
        out.push(b[size * held[k / size] + k % size]);
    }
    out
}

/// Their vectors a, entry by entry.
pub fn outer(a: &[u32], held: &[usize], rows: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(rows * held.len());
    for k in 0..rows * held.len() {
        out.push(a[rows * held[k % held.len()] + k / held.len()]);
    }
    out
}

/// The values at count places of a list, from place from on.
pub fn gather(values: &[u32], places: &[usize], from: usize, count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(count);
    for k in from..from + count {
        out.push(values[places[k]]);
    }
    out
}

/// The gate on a run of the places in doubt.
pub fn band(count: &Count, gate: &[u32], from: usize, len: usize) -> Vec<u32> {
    if let Count::Band(_, doubt) = count { gather(gate, doubt, from, len) } else { Vec::new() }
}

/// The points of bits that the script wants, or None if it wants residues.
fn bits(m: usize, script: &Script, pool: &Pool, places: &[At], what: Want) -> Option<Vec<u64>> {
    match what {
        Want::Top(a, s, from, count) => Some(top(m, &pool.attempts[places[a].0].low.w1[s], from, count)),
        Want::Mark(a, part, side) => {
            Some(mark(m, near(pool, places[a], part), &script.tries[a].parts[part].v, side))
        }
        _ => None,
    }
}

/// The points modulo p.
fn short(share: &Share, script: &Script, pool: &Pool, places: &[At], what: Want) -> Vec<u32> {
    let p = &share.group.profile;
    match what {
        Want::Shifts(a, part, s) => shifts(&script.tries[a].c, &share.short[s], part),
        Want::Inner(a, part, s) => {
            let held = script.tries[a].facts.held_in(p, part, s);
            inner(&near(pool, places[a], part).b, &held, 1 << PARTS[part].shape().inner)
        }
        Want::Outer(a, part, s) => {
            let held = script.tries[a].facts.held_in(p, part, s);
            outer(&near(pool, places[a], part).a, &held, PARTS[part].shape().rows())
        }
        Want::Masks(a, part, s) => {
            let held = script.tries[a].facts.held_in(p, part, s);
            gather(&near(pool, places[a], part).zeta, &held, 0, held.len())
        }
        _ => Vec::new(),
    }
}

/// The points of residues. whole keeps the parts of V or z, slot by slot, once they are formed.
fn residues(
    share: &Share,
    script: &Script,
    pool: &Pool,
    places: &[At],
    gate: &[u32],
    what: Want,
    whole: &mut [Vec<u32>],
) -> Vec<u32> {
    match what {
        Want::Band(from, count) => band(&script.count, gate, from, count),
        Want::Low(a, s, from, count) => {
            if whole[s].is_empty() {
                whole[s] = low(share, &script.tries[a], pool, places[a], gate, s);
            }
            whole[s][from..from + count].to_vec()
        }
        Want::Release(a, s, from, count) => {
            if whole[s].is_empty() {
                whole[s] = release(share, &script.tries[a], pool, places[a], s);
            }
            whole[s][from..from + count].to_vec()
        }
        _ => short(share, script, pool, places, what),
    }
}

/// Gives wire number i among those that the script wants.
#[allow(clippy::too_many_arguments)]
fn give_one(
    share: &Share,
    m: usize,
    script: &Script,
    pool: &Pool,
    places: &[At],
    gate: &[u32],
    i: usize,
    whole: &mut [Vec<u32>],
    run: &mut Run,
) {
    let (w, what) = script.wants[i];
    match bits(m, script, pool, places, what) {
        Some(planes) => run.give_bits(w, planes),
        None => run.give_residues(w, residues(share, script, pool, places, gate, what, whole)),
    }
}

/// The wires that the script wants, and room for the parts of V or z.
fn room(share: &Share, script: &Script) -> (usize, Zeroizing<Vec<Vec<u32>>>) {
    (script.wants.len(), Zeroizing::new(vec![Vec::new(); share.group.profile.slots]))
}

/// Gives all wires that the script wants. gate holds the points of the present gate once a check 1 has begun.
pub(crate) fn give(
    share: &Share,
    m: usize,
    script: &Script,
    pool: &Pool,
    places: &[At],
    gate: &[u32],
    run: &mut Run,
) {
    let (count, mut whole) = room(share, script);
    for i in 0..count {
        give_one(share, m, script, pool, places, gate, i, &mut whole, run);
    }
}
