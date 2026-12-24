//! The small part of the check in K. The 256 lanes of a group in one plane are the coefficients of an element of K, so
//! the sum of the lanes times x^a costs one product for each plane. A loop counter that passes black_box keeps the
//! compiler working on the four words of an element side by side, and not across turns of the loop.
use super::Big;
use super::Groups;
use super::Whole;
use super::add_pairs;
use crate::k;
use crate::k::K;
use crate::k::Wide;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use core::hint::black_box;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The four words of a group in a plane of w words that starts at word from, with zeros past the plane's end.
#[inline(always)]
fn words(v: &[u64], from: usize, w: usize, group: usize) -> K {
    let mut out = K::ZERO;
    if 4 * group + 4 <= w {
        out.0.copy_from_slice(&v[from + 4 * group..from + 4 * group + 4]);
    } else {
        out.0[..w - 4 * group].copy_from_slice(&v[from + 4 * group..from + w]);
    }
    out
}

/// The planes of a group of a wire.
#[inline(always)]
fn planes<const M: usize>(store: &Store, wire: Wire, group: usize) -> [K; M] {
    let (v, mut out) = (store.point(wire).words(), [K::ZERO; M]);
    let w = v.len() / M;
    for c in 0..M {
        out[c] = words(v, c * w, w, group);
    }
    out
}

#[inline(always)]
fn and(a: &K, b: &K) -> K {
    K([a.0[0] & b.0[0], a.0[1] & b.0[1], a.0[2] & b.0[2], a.0[3] & b.0[3]])
}

/// The products in E, lane by lane.
#[inline(always)]
fn product<const M: usize>(x: &[K; M], y: &[K; M]) -> [K; M] {
    let mut p = [K::ZERO; 15];
    for a in 0..M {
        for b in 0..M {
            p[a + b] = p[a + b].plus(&and(&x[a], &y[b]));
        }
    }
    for i in 0..M - 1 {
        let k = 2 * M - 2 - i;
        p[k - M] = p[k - M].plus(&p[k]);
        p[k - M + 1] = p[k - M + 1].plus(&p[k]);
        if M == 8 {
            p[k - 5] = p[k - 5].plus(&p[k]);
            p[k - 4] = p[k - 4].plus(&p[k]);
        }
    }
    let mut out = [K::ZERO; M];
    out.copy_from_slice(&p[..M]);
    out
}

/// The images of the powers of z.
fn powers<const M: usize>(plan: &Plan) -> [K; M] {
    let mut out = [K::ZERO; M];
    out.copy_from_slice(&K::powers(plan.terms.small())[..M]);
    out
}

/// Groups that one inner product takes.
const RUN: usize = 32;

fn rows<const M: usize>(plan: &Plan, store: &Store, line: &Line, weights: &[K], products: bool) -> K {
    let (groups, mut sums, mut run) = (line.count.div_ceil(256), [Wide::default(); M], [[K::ZERO; RUN]; M]);
    let mut from = 0;
    while from < groups {
        let here = if groups - from < RUN { groups - from } else { RUN };
        for i in 0..here {
            let mut row = [K::ZERO; M];
            if let Some(a) = line.form.linear {
                row = planes(store, a, from + i);
            }
            if let Some(a) = line.wire {
                let p: [K; M] = planes(store, a, from + i);
                for c in 0..M {
                    row[c] = row[c].plus(&p[c]);
                }
            }
            if let Some(a) = line.public {
                let v = store.public(a).words();
                row[0] = row[0].plus(&words(v, 0, v.len(), from + i));
            }
            for t in 0..if products { line.form.products.len() } else { 0 } {
                let (left, right) = line.form.products[t];
                let p: [K; M] = product(&planes(store, left, from + i), &planes(store, right, from + i));
                for c in 0..M {
                    row[c] = row[c].plus(&p[c]);
                }
            }
            for c in 0..M {
                run[c][i] = row[c];
            }
        }
        for c in 0..M {
            sums[c].add_dot(&weights[from..from + here], &run[c][..here]);
        }
        from += here;
    }
    let mut reduced = [K::ZERO; M];
    for c in 0..M {
        reduced[c] = sums[c].reduce();
    }
    let out = K::dot(&powers::<M>(plan), &reduced);
    sums.zeroize();
    run.zeroize();
    reduced.zeroize();
    out
}

/// The planes of the left and of the right factors at one place of all blocks, block by block, with zeros for blocks
/// that have ended, and the factors times the weights of the left planes.
fn column<const M: usize>(
    store: &Store,
    g: &Groups<K>,
    i: usize,
    factors: &[K],
    w: &mut [K],
    x: &mut [K],
    y: &mut [K],
) {
    let here = if i < g.size { (g.entries.len() - i).div_ceil(g.size) } else { 0 };
    for m in 0..here {
        let e = g.entries[m * g.size + i];
        w[M * m..M * (m + 1)].fill(g.weights[e.weight]);
        x[M * m..M * (m + 1)].copy_from_slice(&planes::<M>(store, e.left, e.group));
        y[M * m..M * (m + 1)].copy_from_slice(&planes::<M>(store, e.right, e.group));
    }
    w[M * here..8 * M].fill(K::ZERO);
    x[M * here..8 * M].fill(K::ZERO);
    y[M * here..8 * M].fill(K::ZERO);
    k::times_each(&mut w[..8 * M], &factors[..8 * M]);
}

fn block<const M: usize>(v: &[K], m: usize) -> [K; M] {
    let mut out = [K::ZERO; M];
    out.copy_from_slice(&v[M * m..M * (m + 1)]);
    out
}

/// Planes that one inner product takes.
const SIDE: usize = 32;

fn cross<const M: usize>(plan: &Plan, store: &Store, g: &Groups<K>) -> Vec<K> {
    let (z, mut factors, mut sums) = (powers::<M>(plan), [K::ZERO; 64], [Wide::default(); 64]);
    for j in 0..8 * M {
        factors[j] = z[j % M];
    }
    let (mut w, mut x, mut y) = ([K::ZERO; 8 * SIDE], [K::ZERO; 8 * SIDE], [K::ZERO; 8 * SIDE]);
    let (mut left, mut p) = ([K::ZERO; SIDE], [K::ZERO; SIDE]);
    for run in 0..g.size.div_ceil(SIDE / M) {
        for i in 0..SIDE / M {
            let at = 8 * M * i;
            column::<M>(store, g, SIDE / M * run + i, &factors, &mut w[at..], &mut x[at..], &mut y[at..]);
        }
        for m in 0..8 {
            for i in 0..SIDE / M {
                left[M * i..M * (i + 1)].copy_from_slice(&block::<M>(&w, 8 * i + m));
            }
            for n in 0..8 {
                for i in 0..SIDE / M {
                    p[M * i..M * (i + 1)]
                        .copy_from_slice(&product::<M>(&block(&x, 8 * i + m), &block(&y, 8 * i + n)));
                }
                sums[8 * m + n].add_dot(&left, &p);
            }
        }
    }
    let mut out = Vec::with_capacity(64);
    for m in 0..64 {
        out.push(sums[m].reduce());
    }
    sums.zeroize();
    x.zeroize();
    y.zeroize();
    p.zeroize();
    out
}

/// Exchanges the high bits of each run of 2J bits of a with the low bits of b.
#[inline(always)]
fn swap<const J: usize>(a: K, b: K) -> (K, K) {
    let (mask, mut x, mut y) = (u64::MAX / ((1 << J) + 1), [0; 4], [0; 4]);
    for w in 0..4 {
        let t = ((a.0[w] >> J) ^ b.0[w]) & mask;
        x[w] = a.0[w] ^ t << J;
        y[w] = b.0[w] ^ t;
    }
    (K(x), K(y))
}

/// Two steps of a transposition, at the distances A = 2B. They pair entries by the top two bits of their places, which
/// become the low two in out, so that three calls bring each entry back to its place.
#[inline(never)]
fn steps<const A: usize, const B: usize>(v: &[K; 64], out: &mut [K; 64]) {
    for step in 0..16 {
        let i = black_box(step) % 16;
        let ((a, c), (b, d)) = (swap::<A>(v[i], v[i + 32]), swap::<A>(v[i + 16], v[i + 48]));
        (out[4 * i], out[4 * i + 1]) = swap::<B>(a, b);
        (out[4 * i + 2], out[4 * i + 3]) = swap::<B>(c, d);
    }
}

/// Transposes four matrices of 64 by 64 bits side by side: word w of entry i is row i of matrix w. The result stands in
/// out, and v is overwritten.
pub(super) fn transpose(v: &mut [K; 64], out: &mut [K; 64]) {
    steps::<32, 16>(v, out);
    steps::<8, 4>(out, v);
    steps::<2, 1>(v, out);
}

/// Planes whose sums one table holds.
const SPAN: usize = 6;
const TABLES: usize = 64usize.div_ceil(SPAN);

/// Sums of public factors over the set bits of each lane. Entry r of rows[w] holds bit 64 w + r of the sums of all lanes.
struct Sums {
    rows: [[K; 64]; 4],
    turned: [[K; 64]; 4],
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.rows.zeroize();
        self.turned.zeroize();
    }
}

impl Sums {
    /// Adds, for each lane, the factors of the first 8 M planes in which its bit is set. picks holds the factors,
    /// transposed. Each bit of these sums is a sum of planes, which tables give at public places. keep is all ones, or
    /// zero to start new sums.
    fn add<const M: usize>(&mut self, tables: &mut Tables, picks: &[K; 64], planes: &[K; 64], keep: u64) {
        let (count, used) = (8 * M, (8 * M).div_ceil(SPAN));
        for t in 0..used {
            for j in 0..if count - SPAN * t < SPAN { count - SPAN * t } else { SPAN } {
                for i in 0..1 << j {
                    tables[t][(1 << j) + i] = tables[t][i].plus(&planes[SPAN * t + j]);
                }
            }
        }
        for k in 0..256 {
            let (mut sum, mut pick) = (and(&self.rows[k % 4][k / 4], &K([keep; 4])), picks[k / 4].0[k % 4]);
            for t in 0..used {
                sum = sum.plus(&tables[t][pick as usize % (1 << SPAN)]);
                pick >>= SPAN;
            }
            self.rows[k % 4][k / 4] = sum;
        }
    }

    /// After this, word q of turned[w][r] is word w of the sum of lane 64 q + r.
    fn turn(&mut self) {
        for w in 0..4 {
            transpose(&mut self.rows[w], &mut self.turned[w]);
        }
    }

    /// Multiplies the sum of lane 64 q + r by x^(64 q + r). The four lanes of an entry share the shift by r.
    fn shift(&mut self) {
        let [odd, high] = black_box([K([0, u64::MAX, 0, u64::MAX]), K([0, 0, u64::MAX, u64::MAX])]);
        for step in 0..64 {
            let r = black_box(step) % 64;
            let (mut y, mut moved, mut p) = ([K::ZERO; 6], [K::ZERO; 8], [K::ZERO; 8]);
            for w in 0..4 {
                for q in 0..4 {
                    y[w].0[q] ^= self.turned[w][r].0[q] << r;
                    y[w + 1].0[q] = (self.turned[w][r].0[q] >> 1) >> (63 - r);
                }
            }
            moved[0] = y[0].plus(&and(&y[0], &odd));
            for w in 1..6 {
                moved[w] = y[w].plus(&and(&y[w].plus(&y[w - 1]), &odd));
            }
            p[0] = moved[0].plus(&and(&moved[0], &high));
            p[1] = moved[1].plus(&and(&moved[1], &high));
            for w in 2..8 {
                p[w] = moved[w].plus(&and(&moved[w].plus(&moved[w - 2]), &high));
            }
            for i in 0..4 {
                for q in 0..4 {
                    let t = p[7 - i].0[q];
                    p[3 - i].0[q] ^= t ^ (t << 2) ^ (t << 5) ^ (t << 10);
                    p[4 - i].0[q] ^= (t >> 62) ^ (t >> 59) ^ (t >> 54);
                }
            }
            for w in 0..4 {
                self.turned[w][r] = p[w];
            }
        }
    }

    /// Writes the sum of each lane.
    fn take(&self, out: &mut [K]) {
        let out = &mut out[..256];
        for r in 0..64 {
            for q in 0..4 {
                let rows = &self.turned;
                out[64 * q + r] = K([rows[0][r].0[q], rows[1][r].0[q], rows[2][r].0[q], rows[3][r].0[q]]);
            }
        }
    }
}

type Tables = [[K; 1 << SPAN]; TABLES];

/// What a fold of groups works in.
struct Room {
    tables: Tables,
    left: Sums,
    right: Sums,
    x: [K; 64],
    y: [K; 64],
}

impl Drop for Room {
    fn drop(&mut self) {
        self.tables.zeroize();
        self.x.zeroize();
        self.y.zeroize();
    }
}

/// The factors scale at[m] z^c of the planes, as a list and transposed.
struct Factors {
    list: [K; 64],
    picks: [K; 64],
}

fn factors<const M: usize>(plan: &Plan, at: &[K], scale: &K) -> Factors {
    let (z, mut list) = (powers::<M>(plan), [K::ZERO; 64]);
    for j in 0..8 * M {
        list[j] = at[j / M].times(&z[j % M]).times(scale);
    }
    let (mut copy, mut picks) = (list, list);
    transpose(&mut copy, &mut picks);
    Factors { list, picks }
}

impl Room {
    fn new() -> Room {
        let zero = [[K::ZERO; 64]; 4];
        let (left, right) = (Sums { rows: zero, turned: zero }, Sums { rows: zero, turned: zero });
        Room { tables: [[K::ZERO; 1 << SPAN]; TABLES], left, right, x: [K::ZERO; 64], y: [K::ZERO; 64] }
    }

    /// Adds the groups at place i of all blocks, or starts with them.
    fn add<const M: usize>(&mut self, store: &Store, g: &Groups<K>, i: usize, f: &Factors, start: bool) {
        let keep = if start { 0 } else { u64::MAX };
        let (mut w, mut picks) = ([K::ZERO; 64], [K::ZERO; 64]);
        column::<M>(store, g, i, &f.list, &mut w, &mut self.x, &mut self.y);
        transpose(&mut w, &mut picks);
        self.left.add::<M>(&mut self.tables, &picks, &self.x, keep);
        self.right.add::<M>(&mut self.tables, &f.picks, &self.y, keep);
    }

    /// Writes the 256 entries of X and of Y.
    fn take(&mut self, x: &mut [K], y: &mut [K]) {
        self.left.turn();
        self.left.shift();
        self.left.take(x);
        self.right.turn();
        self.right.take(y);
    }
}

fn fold<const M: usize>(
    plan: &Plan,
    store: &Store,
    g: &Groups<K>,
    at: &[K],
    then: &[K],
    x: &mut Vec<K>,
    y: &mut Vec<K>,
) {
    let (mut room, mut f, size) = (Room::new(), Vec::new(), g.size.div_ceil(then.len()));
    let (mut left, mut right) = ([K::ZERO; 256], [K::ZERO; 256]);
    for n in 0..then.len() {
        f.push(factors::<M>(plan, at, &then[n]));
    }
    for i in 0..size {
        for n in 0..(g.size - i).div_ceil(size) {
            room.add::<M>(store, g, n * size + i, &f[n], n == 0);
        }
        room.take(&mut left, &mut right);
        x.extend_from_slice(&left);
        y.extend_from_slice(&right);
    }
    left.zeroize();
    right.zeroize();
}

fn second<const M: usize>(plan: &Plan, store: &Store, g: &Groups<K>, at: &[K], sums: &mut [K]) {
    let (mut room, f, size) = (Room::new(), factors::<M>(plan, at, &K::ONE), g.size.div_ceil(8));
    let (mut x, mut y) = (vec![K::ZERO; 8 * 256], vec![K::ZERO; 8 * 256]);
    for i in 0..size {
        let here = (g.size - i).div_ceil(size);
        for n in 0..here {
            room.add::<M>(store, g, n * size + i, &f, true);
            room.take(&mut x[256 * n..256 * (n + 1)], &mut y[256 * n..256 * (n + 1)]);
        }
        add_pairs(&x[..256 * here], &y[..256 * here], 8, 256, sums);
    }
    x.zeroize();
    y.zeroize();
}

impl Whole for K {
    #[inline(always)]
    fn plus(&self, b: &K) -> K {
        K::plus(self, b)
    }

    #[inline(always)]
    fn minus(&self, b: &K) -> K {
        K::plus(self, b)
    }

    #[inline(always)]
    fn times(&self, b: &K) -> K {
        K::times(self, b)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<K>) {
        let mut bytes = vec![0u8; 32 * count];
        s.squeeze(&mut bytes);
        for i in 0..count {
            out.push(K::decode(&bytes[32 * i..32 * i + 32]));
        }
    }

    fn node(m: usize) -> K {
        K::node(m)
    }

    fn is_node(&self) -> bool {
        K::is_node(self)
    }

    fn basis(n: usize, at: &K) -> Vec<K> {
        K::basis(n, at)
    }

    #[inline(always)]
    fn dot(a: &[K], b: &[K]) -> K {
        K::dot(a, b)
    }

    fn of(data: &Data) -> &[K] {
        data.k()
    }

    fn wrap(v: Vec<K>) -> Data {
        Data::K(v)
    }

    fn mix(v: &mut [K], w: &[K], size: usize, count: usize) {
        clmul::mix(v, w, size, count);
    }
}

impl Big for K {
    const PACK: usize = 256;

    fn rows(plan: &Plan, store: &Store, line: &Line, weights: &[K], products: bool) -> K {
        match plan.terms.small().m {
            2 => rows::<2>(plan, store, line, weights, products),
            4 => rows::<4>(plan, store, line, weights, products),
            _ => rows::<8>(plan, store, line, weights, products),
        }
    }

    fn joined(plan: &Plan, store: &Store, line: &Line, w: &[K], x: &mut Vec<K>, y: &mut Vec<K>) -> K {
        super::dots::bits(plan, store, line, w, x, y)
    }

    fn cross(plan: &Plan, store: &Store, g: &Groups<K>) -> Vec<K> {
        match plan.terms.small().m {
            2 => cross::<2>(plan, store, g),
            4 => cross::<4>(plan, store, g),
            _ => cross::<8>(plan, store, g),
        }
    }

    fn fold(plan: &Plan, store: &Store, g: &Groups<K>, at: &[K], then: &[K], x: &mut Vec<K>, y: &mut Vec<K>) {
        match plan.terms.small().m {
            2 => fold::<2>(plan, store, g, at, then, x, y),
            4 => fold::<4>(plan, store, g, at, then, x, y),
            _ => fold::<8>(plan, store, g, at, then, x, y),
        }
    }

    fn second(plan: &Plan, store: &Store, g: &Groups<K>, at: &[K], sums: &mut [K]) {
        match plan.terms.small().m {
            2 => second::<2>(plan, store, g, at, sums),
            4 => second::<4>(plan, store, g, at, sums),
            _ => second::<8>(plan, store, g, at, sums),
        }
    }
}
