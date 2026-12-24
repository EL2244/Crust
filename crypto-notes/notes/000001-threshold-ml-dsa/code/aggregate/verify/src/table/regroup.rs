//! A list of one table, regrouped by the low bits of its instances. The pair of instances (2^b x + i, 2^b y +
//! j) has the weight eq(high row, x) eq(high column, y) eq(low row, i) eq(low column, j). So the list equals
//! a list over the high coordinates whose table i + 2^b j is weighed by the low ones, for any b. Where equal
//! parts of a circuit lie side by side, an evaluator then builds shorter tables and values a run once for all
//! parts.

use crate::E;
use crate::table::terms::Run;
use crate::table::terms::Term;
use crate::table::terms::Terms;
use crate::table::terms::TypeDims;
use crate::table::terms::sort_keys;
use alloc::vec;
use alloc::vec::Vec;

/// The low bits of a template's rows and columns.
const RB: usize = 5;
const CB: usize = 6;
/// The most bits that are regrouped.
const MOST: u32 = 4;
/// A bound on the cells read and the terms kept.
const MOST_CELLS: usize = 1 << 20;
/// A set of tables of the regrouped list.
type Mask = [u64; 4];
/// The mark of a cell that stands for a whole block.
const BLOCK: u64 = 256;

/// The bits to regroup. Only speed rests on the choice.
pub(crate) fn bits(t: &Terms<4>) -> u32 {
    if t.types.len() == 0 || t.types[0].rb != RB as u32 {
        return 0;
    }
    let along = blocks(t, 0, true);
    let mut b = MOST;
    while b > 0
        && !(t.mu_max >= CB as u32 + b + 3 && t.m_max >= RB as u32 + b + 3 && blocks(t, b, false) > along / 2)
    {
        b -= 1
    }
    b
}
/// The count of runs that are whole blocks.
fn blocks(t: &Terms<4>, b: u32, points: bool) -> usize {
    let mut count = 0;
    for i in 0..t.terms.len() {
        if points && t.terms[i].run.len == 1 || whole(&t.terms[i].run, b) {
            count += 1
        }
    }
    count
}

/// The point of the regrouped list.
pub(crate) fn point<T: Copy>(t: &Terms<4>, b: u32, p: &[T]) -> Vec<T> {
    let (b, (col, rest)) = (b as usize, p.split_at(t.mu_max as usize));
    let (row, rest) = rest.split_at(t.m_max as usize);
    let (low_row, low_col) = (&row[RB..RB + b], &col[CB..CB + b]);
    let (first, second) = (low_row, low_col);
    let mut out = col[..CB].to_vec();
    out.extend_from_slice(&col[CB + b..]);
    out.extend_from_slice(&row[..RB]);
    out.extend_from_slice(&row[RB + b..]);
    out.extend_from_slice(&rest[..2]);
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    out
}

fn holds(m: &Mask, y: usize) -> bool {
    m[y / 64] >> (y % 64) & 1 == 1
}
fn flip(m: &mut Mask, y: usize) {
    m[y / 64] ^= 1 << (y % 64)
}
fn plus(a: &Mask, b: &Mask) -> Mask {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}
fn within(m: &Mask, p: &Mask) -> bool {
    m[0] & p[0] == p[0] && m[1] & p[1] == p[1] && m[2] & p[2] == p[2] && m[3] & p[3] == p[3]
}
fn keyed(p: &Mask, r: u64, c: u64) -> [u64; 6] {
    [p[0], p[1], p[2], p[3], r, c]
}
/// The n tables from, from + step and so on.
fn line(n: usize, from: usize, step: usize) -> Mask {
    let mut m = [0; 4];
    for i in 0..n {
        flip(&mut m, from + step * i)
    }
    m
}
/// Masks that many pairs share: the diagonal, each row and each column.
fn shapes(n: usize) -> Vec<Mask> {
    let mut out = Vec::new();
    out.push(line(n, 0, n + 1));
    for j in 0..n {
        out.push(line(n, j, n));
        out.push(line(n, n * j, 1))
    }
    out
}
/// Splits the mask of the pair (r, c) into shapes and single tables.
fn parts(mut m: Mask, n: usize, shapes: &[Mask], r: u64, c: u64, out: &mut Vec<[u64; 6]>) {
    for s in 0..shapes.len() {
        if within(&m, &shapes[s]) {
            m = plus(&m, &shapes[s]);
            out.push(keyed(&shapes[s], r, c))
        }
    }
    for y in 0..n * n {
        if holds(&m, y) {
            out.push(keyed(&line(1, y, 0), r, c))
        }
    }
}

/// The place of (r, c) among sorted pairs, or their count.
fn find(pairs: &[[u64; 2]], r: u64, c: u64) -> usize {
    let (mut low, mut high) = (0, pairs.len());
    while low < high {
        let mid = low + (high - low) / 2;
        let (x, y) = (pairs[mid][0], pairs[mid][1]);
        if x == r && y == c {
            return mid;
        }
        if x < r || x == r && y < c { low = mid + 1 } else { high = mid }
    }
    pairs.len()
}
/// The same, if the pair is not yet taken.
fn open(pairs: &[[u64; 2]], left: &[bool], r: u64, c: u64) -> usize {
    let x = find(pairs, r, c);
    if x < pairs.len() && left[x] { x } else { pairs.len() }
}
/// For each pair, the rows to the next pair of its column, or 0.
fn downs(pairs: &[[u64; 2]]) -> Vec<u64> {
    let mut by_column = Vec::new();
    for i in 0..pairs.len() {
        by_column.push([pairs[i][1], pairs[i][0], i as u64])
    }
    sort_keys(&mut by_column);
    let mut down = vec![0; pairs.len()];
    for k in 1..by_column.len() {
        let (x, y) = (by_column[k - 1], by_column[k]);
        if x[0] == y[0] && x[1] < y[1] {
            let step = y[1] - x[1];
            down[x[2] as usize] = step
        }
    }
    down
}
/// The columns to the next pair of the row, or 0.
fn right(pairs: &[[u64; 2]], i: usize) -> u64 {
    if i + 1 >= pairs.len() {
        return 0;
    }
    let (x, y) = (pairs[i], pairs[i + 1]);
    if x[0] == y[0] && x[1] < y[1] { y[1] - x[1] } else { 0 }
}
/// The length of the run of free pairs from pair i by these strides.
fn reach(pairs: &[[u64; 2]], left: &[bool], i: usize, sr: u64, sc: u64) -> usize {
    if sr | sc == 0 {
        return 1;
    }
    let (mut len, mut r, mut c) = (1, pairs[i][0], pairs[i][1]);
    while len < pairs.len() && open(pairs, left, r + sr, c + sc) < pairs.len() {
        (len, r, c) = (len + 1, r + sr, c + sc)
    }
    len
}
/// Takes such a run.
fn take(pairs: &[[u64; 2]], left: &mut [bool], i: usize, sr: u64, sc: u64, most: usize) -> Run {
    let (r0, c0) = (pairs[i][0], pairs[i][1]);
    let (mut len, mut r, mut c) = (1, r0, c0);
    left[i] = false;
    while len < most {
        let x = open(pairs, left, r + sr, c + sc);
        if x == pairs.len() {
            break;
        }
        left[x] = false;
        (len, r, c) = (len + 1, r + sr, c + sc)
    }
    Run { r0, sr, c0, sc, len: len as u64 }
}
/// The longest run from pair i along a diagonal, its row or its column.
fn longest(pairs: &[[u64; 2]], left: &[bool], i: usize, down: u64) -> (usize, u64, u64) {
    let ways = [[2, 2], [0, right(pairs, i)], [down, 0], [1, 1]];
    let mut best = (1, 0, 0);
    for w in 0..4 {
        let (sr, sc) = (ways[w][0], ways[w][1]);
        let len = reach(pairs, left, i, sr, sc);
        if len > 1 && len >= best.0 {
            best = (len, sr, sc)
        }
    }
    best
}
/// Disjoint runs that cover sorted, distinct pairs.
fn cover(pairs: &[[u64; 2]]) -> Vec<Run> {
    let down = downs(pairs);
    let mut left = vec![true; pairs.len()];
    let mut out = Vec::new();
    for i in 0..pairs.len() {
        if left[i] {
            let (len, sr, sc) = longest(pairs, &left, i, down[i]);
            out.push(take(pairs, &mut left, i, sr, sc, len))
        }
    }
    out
}

/// Whether a run is a diagonal of whole blocks.
fn whole(r: &Run, b: u32) -> bool {
    let low = (1u64 << b) - 1;
    r.sr == 1 && r.sc == 1 && r.r0 & low == 0 && r.c0 & low == 0 && r.len & low == 0
}
fn same<const N: usize>(x: &[u64; N], y: &[u64; N], w: usize) -> bool {
    let mut i = 0;
    while i < w && x[i] == y[i] {
        i += 1
    }
    i == w
}
/// The end of the keys from "at" on that share their first w words.
fn stretch<const N: usize>(keys: &[[u64; N]], at: usize, w: usize) -> usize {
    let mut end = at + 1;
    while end < keys.len() && same(&keys[at], &keys[end], w) {
        end += 1
    }
    end
}
/// The terms as sorted keys: template, coefficient and run.
fn by_template(t: &Terms<4>) -> Vec<[u64; 10]> {
    let mut out = Vec::new();
    for i in 0..t.terms.len() {
        let (r, e) = (t.terms[i].run, t.terms[i].coef.0);
        out.push([u64::from(t.terms[i].tpl), e[0], e[1], e[2], e[3], r.r0, r.sr, r.c0, r.sc, r.len])
    }
    sort_keys(&mut out);
    out
}
/// Adds cells of a run: high row, high column, and the table or BLOCK.
fn add_cells(r: &Run, b: u32, block: bool, count: u64, out: &mut Vec<[u64; 3]>) {
    let low = (1u64 << b) - 1;
    for i in 0..count {
        if block {
            out.push([(r.r0 >> b) + i, (r.c0 >> b) + i, BLOCK])
        } else {
            let (x, y) = (r.r0 + r.sr * i, r.c0 + r.sc * i);
            out.push([x >> b, y >> b, (x & low) + ((y & low) << b)])
        }
    }
}
fn cells(order: &[[u64; 10]], at: usize, end: usize, b: u32, room: usize) -> Option<Vec<[u64; 3]>> {
    let mut out = Vec::new();
    for i in at..end {
        let k = order[i];
        let r = Run { r0: k[5], sr: k[6], c0: k[7], sc: k[8], len: k[9] };
        let block = whole(&r, b);
        let count = if block { r.len >> b } else { r.len };
        if count > (room - out.len()) as u64 {
            return None;
        }
        add_cells(&r, b, block, count, &mut out)
    }
    sort_keys(&mut out);
    Some(out)
}
/// The mask of some cells. A table that two cells hold cancels.
fn mask(cells: &[[u64; 3]], at: usize, end: usize, diagonal: &Mask) -> Mask {
    let mut m = [0; 4];
    for i in at..end {
        if cells[i][2] >= BLOCK { m = plus(&m, diagonal) } else { flip(&mut m, cells[i][2] as usize) }
    }
    m
}
/// The parts of each pair's mask, as sorted keys.
fn shared(cells: &[[u64; 3]], n: usize, shapes: &[Mask]) -> Vec<[u64; 6]> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < cells.len() {
        let end = stretch(cells, at, 2);
        parts(mask(cells, at, end, &shapes[0]), n, shapes, cells[at][0], cells[at][1], &mut out);
        at = end
    }
    sort_keys(&mut out);
    out
}
fn pairs_of(shared: &[[u64; 6]], at: usize, end: usize) -> Vec<[u64; 2]> {
    let mut out = Vec::new();
    for i in at..end {
        out.push([shared[i][4], shared[i][5]])
    }
    out
}
/// Adds a term for each table of the mask.
fn add_terms(m: &Mask, n: usize, r: &Run, head: &[u64; 10], out: &mut Vec<[u64; 11]>) {
    for y in 0..n * n {
        if holds(m, y) {
            out.push([y as u64, head[0], r.r0, r.sr, r.c0, r.sc, r.len, head[1], head[2], head[3], head[4]])
        }
    }
}
fn add_runs(m: &Mask, n: usize, runs: &[Run], head: &[u64; 10], out: &mut Vec<[u64; 11]>) -> bool {
    for i in 0..runs.len() {
        add_terms(m, n, &runs[i], head, out);
        if out.len() > MOST_CELLS {
            return false;
        }
    }
    true
}
fn add_shared(shared: &[[u64; 6]], n: usize, head: &[u64; 10], out: &mut Vec<[u64; 11]>) -> bool {
    let mut at = 0;
    while at < shared.len() {
        let end = stretch(shared, at, 4);
        let m = [shared[at][0], shared[at][1], shared[at][2], shared[at][3]];
        if !add_runs(&m, n, &cover(&pairs_of(shared, at, end)), head, out) {
            return false;
        }
        at = end
    }
    true
}
fn regrouped_keys(t: &Terms<4>, b: u32) -> Option<Vec<[u64; 11]>> {
    let n = 1usize << b;
    let (order, shapes) = (by_template(t), shapes(n));
    let (mut out, mut at, mut room) = (Vec::new(), 0, MOST_CELLS);
    while at < order.len() {
        let end = stretch(&order, at, 5);
        let cells = cells(&order, at, end, b, room)?;
        if !add_shared(&shared(&cells, n, &shapes), n, &order[at], &mut out) {
            return None;
        }
        room -= cells.len();
        at = end
    }
    Some(out)
}
fn terms_of(keys: &[[u64; 11]]) -> Vec<Term<4>> {
    let mut out = Vec::new();
    for i in 0..keys.len() {
        let k = keys[i];
        let run = Run { r0: k[2], sr: k[3], c0: k[4], sc: k[5], len: k[6] };
        out.push(Term { ty: k[0] as u32, tpl: k[1] as u32, run, coef: E([k[7], k[8], k[9], k[10]]) })
    }
    out
}
/// The regrouped list of a well-formed list of table 0. None if it would be too long.
pub(crate) fn regrouped(t: &Terms<4>, b: u32) -> Option<Terms<4>> {
    let mut keys = regrouped_keys(t, b)?;
    sort_keys(&mut keys);
    let (mu, m) = (t.mu_max - b, t.m_max - b);
    let types = vec![TypeDims { mu, m, rb: RB as u32 }; 1 << (2 * b)];
    let out = Terms {
        mu_max: mu,
        m_max: m,
        lty: 2 * b,
        types,
        templates: t.templates.clone(),
        terms: terms_of(&keys),
    };
    match out.check_form() {
        Ok(()) => Some(out),
        Err(_) => None,
    }
}
