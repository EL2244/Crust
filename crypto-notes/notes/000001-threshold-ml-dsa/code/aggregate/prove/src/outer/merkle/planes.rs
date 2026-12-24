//! The trees of the outer proof, whose codes have low rates. No codeword is kept: a task encodes and hashes small
//! cosets whole in memory of its own, and the tasks pass large ones to each other through a few places in memory.
//!
//! The encoder writes K over the AES field A of vgf2p8mulb, in the basis u^i v^j X^k with u = beta_8 and v = beta_16. A
//! twiddle lies in GF(2^32), where it is a 4 x 4 matrix over A on both halves of a word, or in GF(2^16), where it is a
//! 2 x 2 matrix on each quarter. A unit holds eight columns of eight rows in eight planes, one for each byte of the
//! words: byte l of lane c is row l of column c. The eight rows differ in the top three bits of their index in a coset,
//! and the other bits give the unit's position. So only the top three layers move bytes, and each lane of the hash
//! climbs a subtree of its own.
use super::bit_maps::Lin;
use super::*;
use crate::outer::arr::from_fn;
use crate::outer::bit_linear::byte_t;
use crate::outer::field::gf8_embedding;
use crate::outer::field::phi8;
use crate::outer::ntt::mul_add;
use crate::outer::sha_lanes::frame::LEVEL3_DIGEST;
use crate::outer::sha_lanes::frame::OUTER_DIGEST;
use crate::outer::sha_lanes::keyed_rows8_paced;
use core::cell::Cell;
use core::ops::Range;
use core::sync::atomic::AtomicBool;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::Acquire;
use core::sync::atomic::Ordering::Relaxed;
use core::sync::atomic::Ordering::Release;
use std::sync::Mutex;
use std::sync::OnceLock;

/// Whether the build runs this encoder's instructions as they are. Other builds take the plain encoder of merkle.rs,
/// which is faster than their emulation and gives the same tree.
pub(super) const NATIVE: bool = cfg!(all(target_feature = "gfni", target_feature = "avx512vbmi"));

type Unit = [K8; 8];
/// The matrices of eight twiddles: byte l of word 4 i + j is entry (i, j) for row l.
type Twiddle = [[u64; 8]; 2];

struct Basis {
    into: Lin,
    back: Lin,
    /// The matrices of omega(x << 8 k) for x < 256, one byte an entry.
    matrix: [[u128; 256]; 4],
}
fn basis() -> &'static Basis {
    static B: OnceLock<Basis> = OnceLock::new();
    B.get_or_init(|| {
        let (emb, beta) = (gf8_embedding(), &tables().basis);
        let element =
            |p: usize| (0..3).filter(|i| p >> i & 1 == 1).fold(1, |e, i| kmul(e, [beta[8], beta[16], 2][i]));
        let back = |w: u64| (0..8).fold(0, |s, p| s ^ kmul(phi8(&emb, (w >> (8 * p)) as u8), element(p)));
        let into = bit_maps::inverse(back);
        let matrix = from_fn(|k| {
            from_fn(|x| {
                let column = |j: usize| into(kmul(omega(tables(), x << (8 * k)), element(j)));
                (0..16).fold(0, |m, e| m | ((column(e % 4) >> (8 * (e / 4)) & 255) as u128) << (8 * e))
            })
        });
        Basis { into: Lin::new(into), back: Lin::new(back), matrix }
    })
}
impl Basis {
    /// The matrix of omega(x), x < 2^32. It is linear in the bits of x.
    #[inline(always)]
    fn of(&self, x: usize) -> u128 {
        (0..4).fold(0, |m, k| m ^ self.matrix[k][x >> (8 * k) & 255])
    }
    /// The twiddles omega(x(l)) of rows l.
    fn rows(&self, x: impl Fn(usize) -> usize) -> [K8; 2] {
        let m: [u128; 8] = from_fn(|l| self.of(x(l)));
        let word = |e: usize| u64::from_le_bytes(from_fn(|l| (m[l] >> (8 * e)) as u8));
        from_fn(|h| K8::from_array(from_fn(|e| word(8 * h + e))))
    }
    /// The twiddles of 'rows', each plus omega(x).
    #[inline(always)]
    fn plus(&self, rows: &[K8; 2], x: usize) -> Twiddle {
        let m = self.of(x);
        from_fn(|h| {
            let byte = K8::from_array(from_fn(|e| 0x0101_0101_0101_0101 * e as u64));
            (rows[h] + K8(_mm512_permutexvar_epi8(byte.0, K8::splat((m >> (64 * h)) as u64).0))).to_array()
        })
    }
}
/// Entry (i, j) of the twiddles times a plane.
#[inline(always)]
fn product(t: &Twiddle, (i, j): (usize, usize), b: K8) -> K8 {
    K8(_mm512_gf2p8mul_epi8(K8::splat(t[i / 2][4 * (i % 2) + j]).0, b.0))
}
#[inline(always)]
fn sum3(a: K8, b: K8, c: K8) -> K8 {
    K8(_mm512_ternarylogic_epi64::<0x96>(a.0, b.0, c.0))
}
/// The three products of an element of GF(2^16), whose matrix starts at entry (i, j), by two planes. The first and the
/// second add up to the low plane of the result, and the first and the third to the high one, since u^2 + u lies in A.
#[inline(always)]
fn thirds(t: &Twiddle, (i, j): (usize, usize), b: [K8; 2]) -> [K8; 3] {
    [product(t, (i, j), b[0]), product(t, (i, j + 1), b[1]), product(t, (i + 1, j + 1), b[0] + b[1])]
}
/// The butterfly (a + t b, a + t b + b) on F planes. A twiddle in GF(2^16) acts on pairs of planes. One outside it is
/// wide: it acts on four planes, and takes three products in GF(2^16) since v^2 + v lies there.
#[inline(always)]
fn butterfly<const F: usize>(a: [K8; F], b: [K8; F], t: &Twiddle, wide: bool) -> [[K8; F]; 2] {
    let mut x = a;
    if wide {
        let (low, high) = (thirds(t, (0, 0), [b[0], b[1]]), thirds(t, (0, 2), [b[2], b[3]]));
        let both = thirds(t, (2, 2), [b[0] + b[2], b[1] + b[3]]);
        for i in 0..2 {
            x[i] = sum3(sum3(a[i], low[0], low[1 + i]), high[0], high[1 + i]);
            x[2 + i] = sum3(sum3(a[2 + i], low[0], low[1 + i]), both[0], both[1 + i])
        }
    } else {
        for i in (0..F).step_by(2) {
            let p = thirds(t, (0, 0), [b[i], b[i + 1]]);
            (x[i], x[i + 1]) = (sum3(a[i], p[0], p[1]), sum3(a[i + 1], p[0], p[2]))
        }
    }
    [x, from_fn(|i| x[i] + b[i])]
}
/// Vectors that a group of layers reads or writes, and the distance between its parts.
type Parts<'a> = (&'a [Cell<K8>], usize);
/// The layers between M parts of len vectors, F planes at a time, so that each vector is read and written once. The
/// last W layers are wide, and twiddle 2^s - 1 + j serves block j of layer s. With eight parts, the first two layers
/// run on the even parts and then on the odd ones. Four planes of eight parts fill the registers. So there the even
/// parts wait in memory, and the twiddles are read where they are used: black_box keeps the compiler from reading them
/// ahead, which made it spill five times as many values.
#[inline(always)]
fn layers_on<const M: usize, const F: usize, const W: usize>(
    src: Parts,
    dst: Parts,
    len: usize,
    t: &[Twiddle],
) {
    let t = &t[..M - 1];
    let from: [&[[Cell<K8>; F]]; M] = from_fn(|m| src.0[m * src.1..][..len].as_chunks().0);
    let to: [&[[Cell<K8>; F]]; M] = from_fn(|m| dst.0[m * dst.1..][..len].as_chunks().0);
    for k in 0..len / F {
        let t = if M == 8 && F == 4 { core::hint::black_box(t) } else { t };
        macro_rules! read {
            ($m:expr) => {
                from_fn::<K8, F, _>(|i| from[$m % M][k][i].get())
            };
        }
        macro_rules! last {
            ($m:expr, $a:expr, $b:expr) => {{
                let x = butterfly($a, $b, &t[(M / 2 + $m / 2).max(1) - 1], W > 0);
                (0..2 * F).for_each(|i| to[($m + i / F) % M][k][i % F].set(x[i / F][i % F]))
            }};
        }
        if M == 1 {
            let x = read!(0);
            (0..F).for_each(|i| to[0][k][i].set(x[i]))
        } else if M == 2 {
            last!(0, read!(0), read!(1))
        } else if M == 4 {
            let ([a, c], [b, d]) =
                (butterfly(read!(0), read!(2), &t[0], W > 1), butterfly(read!(1), read!(3), &t[0], W > 1));
            last!(0, a, b);
            last!(2, c, d)
        } else {
            let mut even = two_layers([read!(0), read!(2), read!(4), read!(6)], t, W);
            if F == 4 {
                core::hint::black_box(&mut even);
            }
            let odd = two_layers([read!(1), read!(3), read!(5), read!(7)], t, W);
            last!(0, even[0], odd[0]);
            last!(2, even[1], odd[1]);
            last!(4, even[2], odd[2]);
            last!(6, even[3], odd[3])
        }
    }
}
/// The first two of three layers, the last w of which are wide, on every other part.
#[inline(always)]
fn two_layers<const F: usize>(x: [[K8; F]; 4], t: &[Twiddle], w: usize) -> [[K8; F]; 4] {
    let ([a, c], [b, d]) = (butterfly(x[0], x[2], &t[0], w > 2), butterfly(x[1], x[3], &t[0], w > 2));
    let ([a, b], [c, d]) = (butterfly(a, b, &t[1], w > 1), butterfly(c, d, &t[2], w > 1));
    [a, b, c, d]
}
/// layers_on for r layers, the last w of which are wide.
#[inline(never)]
fn layers_between((r, w): (usize, usize), src: Parts, dst: Parts, len: usize, t: &[Twiddle]) {
    match (r, w) {
        (0, _) => layers_on::<1, 2, 0>(src, dst, len, t),
        (1, 0) => layers_on::<2, 2, 0>(src, dst, len, t),
        (1, _) => layers_on::<2, 4, 1>(src, dst, len, t),
        (2, 0) => layers_on::<4, 2, 0>(src, dst, len, t),
        (2, 1) => layers_on::<4, 4, 1>(src, dst, len, t),
        (2, _) => layers_on::<4, 4, 2>(src, dst, len, t),
        (_, 0) => layers_on::<8, 2, 0>(src, dst, len, t),
        (_, 1) => layers_on::<8, 4, 1>(src, dst, len, t),
        (_, 2) => layers_on::<8, 4, 2>(src, dst, len, t),
        _ => layers_on::<8, 4, 3>(src, dst, len, t),
    }
}
fn cells(d: &mut [Unit]) -> &[Cell<K8>] {
    Cell::from_mut(d.as_flattened_mut()).as_slice_of_cells()
}
/// Asks for a vector's cache line ahead of its use.
#[inline(always)]
fn fetch<T>(v: &T) {
    _mm_prefetch::<_MM_HINT_T1>(v as *const T as *const i8)
}
/// Writes a vector past the caches. The writing thread must fence before any thread reads or writes the place again.
#[inline(always)]
fn stream(to: &Cell<K8>, v: K8) {
    // SAFETY: a Cell may be written through its pointer, as Cell::set does, and K8 has the alignment of the store. The
    // callers, all and lower, stream only in a step of through_memory, into the places of the step's own share and each
    // place once. The step fences before it counts as ended, and End fences before the memory is given back on a panic.
    unsafe { _mm512_stream_si512(to.as_ptr() as *mut _, v.0) }
}
/// Ends a task that streams. It fences, so that a task that unwinds completes its stores, and it tells the tasks that
/// wait of a panic.
struct End<'a>(&'a AtomicBool);
impl Drop for End<'_> {
    fn drop(&mut self) {
        _mm_sfence();
        if std::thread::panicking() {
            self.0.store(true, Relaxed)
        }
    }
}
/// Interleaves the bytes of vectors i and 4 + i. The top bit of a byte's place in its 16 bytes then picks the half of
/// the unit, and the old half is the lowest bit of the place.
#[inline(always)]
fn interleave(u: Unit) -> Unit {
    from_fn(|i| {
        let (a, b) = (u[i % 4].0, u[i % 4 + 4].0);
        K8(if i < 4 { _mm512_unpacklo_epi8(a, b) } else { _mm512_unpackhi_epi8(a, b) })
    })
}
/// The three layers inside a unit, from the top row bit down. src is the unit interleaved twice, so that the top row
/// bit picks its half and the other two lead the place of a byte. Each interleaving brings the next bit out, and the
/// third gives the unit's own form back.
#[inline(always)]
fn inside(src: &Unit, t: &[Twiddle; 3], wide: bool) -> Unit {
    let layer = |u: Unit, t: &Twiddle| {
        let [a, b] = butterfly::<4>(from_fn(|i| u[i]), from_fn(|i| u[4 + i]), t, wide);
        interleave(from_fn(|i| if i < 4 { a[i] } else { b[i - 4] }))
    };
    layer(layer(layer(*src, &t[0]), &t[1]), &t[2])
}

/// The shape of a tree's cosets.
struct Plan<'a> {
    basis: &'a Basis,
    n: usize,
    /// Columns, and units a position.
    wd: usize,
    per: usize,
    /// The layers on position bits from n2 up run on strips, and the others on chunks of 2^n2 positions.
    n2: usize,
    /// Twiddles whose index has this many bits at most lie in GF(2^16).
    narrow: usize,
    /// For each layer, the part of its twiddles that the three top row bits give. In the layers inside a unit the bits
    /// above the layer's own are the lowest of a byte's place.
    rows: Vec<[K8; 2]>,
    tree: KeyedTree,
}
/// The twiddles of a coset's layers above the chunks: those inside units, and the other groups in the order of their
/// use.
struct Above {
    co: usize,
    first: [Twiddle; 3],
    t: Vec<Twiddle>,
}
/// The traffic for one unit: its place in the ring and in mid, and a unit of the strips to fetch.
type Move<'a> = ([&'a [Cell<K8>; 8]; 2], &'a Unit);
/// The layers above the chunks for some strips of one coset: from the strips, through a ring of a few strips, into mid.
struct Upper<'a> {
    above: &'a Above,
    strips: &'a [Unit],
    /// The units of these strips, and the first unit of the strips that the task takes next.
    share: Range<usize>,
    then: usize,
    ring: &'a [Cell<K8>],
    /// Room for the units of one group of layers.
    units: &'a [Cell<K8>],
    /// The units below this one have entered the ring.
    made: usize,
    /// The traffic for one position.
    moves: Vec<Move<'a>>,
    mid: &'a [Cell<K8>],
}
impl Plan<'_> {
    /// The twiddles of the layer on bit b of coset co, for the block that starts at position y.
    #[inline(always)]
    fn twiddle(&self, co: usize, b: usize, y: usize) -> Twiddle {
        self.basis.plus(&self.rows[b], co << (self.n - b) | y >> b)
    }
    /// The count of the layers that run together on the position bits below 'top', down to 'floor' at most, and how
    /// many of them are wide.
    #[inline(always)]
    fn step(&self, co: usize, top: usize, floor: usize) -> (usize, usize) {
        let r = if top - floor == 4 { 2 } else { (top - floor).min(3) };
        (r, (self.wide_below(co) + r).saturating_sub(top).min(r))
    }
    /// The layers of coset co on row bits below this one have twiddles outside GF(2^16).
    #[inline(always)]
    fn wide_below(&self, co: usize) -> usize {
        ((((co + 1) << self.n) - 1).ilog2() as usize + 1).saturating_sub(self.narrow)
    }
    /// The twiddles of the r layers on position bits below 'top', for the block that starts at position y.
    #[inline(always)]
    fn group(&self, co: usize, top: usize, r: usize, y: usize) -> impl Iterator<Item = Twiddle> {
        let blocks = (0..r).flat_map(|s| (0..1 << s).map(move |j| (s, j)));
        blocks.map(move |(s, j)| self.twiddle(co, top - 1 - s, y + (j << (top - s))))
    }
    /// The message as strips: for each position below 2^n2 and each group of columns, the units of all chunks. tall
    /// holds, for each position and column, the coefficients of the eight rows.
    fn strip(&self, tall: &[K8], j: usize, out: &mut [Unit]) {
        let (y, g) = (j / self.per, j % self.per);
        for (h, unit) in out.iter_mut().enumerate() {
            let row = &tall[(h << self.n2 | y) * 8 * self.per + 8 * g..];
            let bytes: [[u64; 8]; 8] = from_fn(|c| K8(byte_t(self.basis.into.apply(row[c]).0)).to_array());
            *unit = interleave(interleave(from_fn(|p| K8::from_array(from_fn(|c| bytes[c][p])))))
        }
    }
    /// The twiddles of the upper layers below 'top' for the block at y: those of its first group, then each part's.
    fn groups(&self, co: usize, top: usize, y: usize, t: &mut Vec<Twiddle>) {
        let r = self.step(co, top, self.n2).0;
        t.extend(self.group(co, top, r, y));
        if top - r > self.n2 {
            (0..1 << r).for_each(|i| self.groups(co, top - r, y + (i << (top - r)), t))
        }
    }
    fn above(&self, co: usize) -> Above {
        let mut t = Vec::with_capacity(1 << (self.n - 3 - self.n2));
        self.groups(co, self.n - 3, 0, &mut t);
        Above { co, first: from_fn(|s| self.twiddle(co, self.n - 1 - s, 0)), t }
    }
    /// The layers inside units and the first group of layers on the strip that starts at unit u. Its units number i, i
    /// + q, ... go to the parts of dst(i).
    #[inline(always)]
    fn top<'b>(&self, up: &Upper, u: usize, dst: impl Fn(usize) -> Parts<'b>) {
        let n3 = self.n - 3;
        let Above { co, first, t } = up.above;
        let step = self.step(*co, n3, self.n2);
        let q = 1 << (n3 - self.n2 - step.0);
        for i in 0..q {
            for (m, out) in up.units[..8 << step.0].as_chunks::<8>().0.iter().enumerate() {
                let src = &up.strips[u + m * q + i];
                let unit = if n3 < self.wide_below(*co) {
                    inside(src, first, true)
                } else {
                    inside(src, first, false)
                };
                (0..8).for_each(|p| out[p].set(unit[p]))
            }
            layers_between(step, (up.units, 8), dst(i), 8, t)
        }
    }
    /// The upper layers below 'top' on a part of a strip. Each of its own parts is finished before the next, so that it
    /// stays in the first-level cache.
    fn deeper(&self, co: usize, top: usize, part: &[Cell<K8>], t: &mut &[Twiddle]) {
        if top > self.n2 {
            let step = self.step(co, top, self.n2);
            let q = part.len() >> step.0;
            layers_between(step, (part, q), (part, q), q, t);
            *t = &t[(1 << step.0) - 1..];
            part.chunks_exact(q).for_each(|p| self.deeper(co, top - step.0, p, t))
        }
    }
    /// Runs the upper layers on strips until the ring holds the units below 'end'.
    fn make(&self, up: &mut Upper, end: usize) {
        let (nl, n3) = (self.n - 3 - self.n2, self.n - 3);
        while up.made < end {
            let work = &up.ring[8 * up.made % up.ring.len()..][..8 << nl];
            let r = self.step(up.above.co, n3, self.n2).0;
            self.top(up, up.made, |i| (&work[8 * i..], 8 << (nl - r)));
            let mut t = &up.above.t[(1 << r) - 1..];
            work.chunks_exact(8 << (nl - r)).for_each(|part| self.deeper(up.above.co, n3 - r, part, &mut t));
            up.made += 1 << nl
        }
    }
    /// Where unit u in the order of the strips lies in the ring, and where it goes in mid.
    #[inline(always)]
    fn placed<'b>(&self, up: &Upper<'b>, u: usize) -> [&'b [Cell<K8>; 8]; 2] {
        let (nl, ring) = (self.n - 3 - self.n2, up.ring.as_chunks().0);
        [
            &ring[u & (ring.len() - 1)],
            &up.mid.as_chunks().0[(u & ((1 << nl) - 1)) * (self.per << self.n2) + (u >> nl)],
        ]
    }
    /// All the upper layers at once. One group of layers writes its results in place.
    fn all(&self, mut up: Upper) {
        let strip = 1 << (self.n - 3 - self.n2);
        for u in up.share.clone().step_by(strip) {
            if strip <= 8 {
                self.top(&up, u, |_| (&up.mid[8 * u / strip..], (8 * self.per) << self.n2));
                continue;
            }
            self.make(&mut up, u + strip);
            for [held, to] in (u..u + strip).map(|u| self.placed(&up, u)) {
                to.iter().zip(held).for_each(|(to, held)| stream(to, held.get()))
            }
        }
    }
    /// The words of the first C columns of a unit.
    #[inline(always)]
    fn words<const C: usize>(&self, unit: &[Cell<K8>; 8], out: &[Cell<K8>; 8]) {
        let words: [K8; C] = from_fn(|c| self.basis.back.of_bytes(|p| unit[p].get().to_array()[c]));
        (0..C).for_each(|c| out[c].set(words[c]))
    }
    /// The index of each lane's node number j at a height of coset co.
    #[inline(always)]
    fn index(&self, co: usize, height: usize, j: usize) -> K8 {
        K8::from_array(from_fn(|l| ((8 * co + l) << (self.n - 3 - height) | j) as u64))
    }
    /// The leaves of h.len() positions from y on. After up to three layers over all of d, each part is finished before
    /// the next, so that the last layers and the hash read the first-level cache. co is the coset's number for its
    /// twiddles and in the tree. The traffic to memory hides behind the hash: 'next' is fetched, and each position runs
    /// and moves an equal part of the share of strips in 'ahead', which belongs to a later coset.
    fn lower(
        &self,
        (co, y): ((usize, usize), usize),
        (src, next): (&[Cell<K8>], &[Cell<K8>]),
        ahead: &mut Option<Upper>,
        d: &[Cell<K8>],
        h: &mut [Digest8],
    ) {
        let l = h.len().ilog2() as usize;
        if l == 0 {
            for (g, (unit, out)) in src.as_chunks().0.iter().zip(d.as_chunks().0).enumerate() {
                match self.wd - 8 * g {
                    ..3 => self.words::<2>(unit, out),
                    3..5 => self.words::<4>(unit, out),
                    5..7 => self.words::<6>(unit, out),
                    _ => self.words::<8>(unit, out),
                }
            }
            let row = &d[..self.wd];
            let at = self.index(co.1, 0, y);
            let Some(up) = ahead else {
                next.iter().for_each(fetch);
                // The later trees of an outer proof have these widths, which the compiler then knows.
                h[0] = match self.wd {
                    32 => keyed_placed8(&self.tree, 0, at, 32, |k| row[..32][k].get()),
                    64 => keyed_placed8(&self.tree, 0, at, 64, |k| row[..64][k].get()),
                    wd => keyed_placed8(&self.tree, 0, at, wd, |k| row[k].get()),
                };
                return;
            };
            // Each position of the chunk moves an equal part of the share.
            let (each, strip) = (up.share.len().div_ceil(1 << self.n2), 1 << (self.n - 3 - self.n2));
            let from = up.share.start + y % (1 << self.n2) * each;
            let part = from..up.share.end.min(from + each);
            self.make(up, part.end);
            up.moves.clear();
            for u in part {
                let later =
                    if u + strip < up.share.end { u + strip } else { up.then + u + strip - up.share.end };
                up.moves.push((self.placed(up, u), &up.strips[later]))
            }
            let traffic = |k: usize| {
                if let Some(([held, to], later)) = up.moves.get(k / 8) {
                    stream(&to[k % 8], held[k % 8].get());
                    fetch(&later[k % 8])
                }
                next.get(k).into_iter().for_each(fetch)
            };
            // A row takes tree_blocks compressions. The vectors are counted in steps of 1/256, so that the traffic
            // spreads evenly over the calls.
            let all = d.len().max(8 * up.moves.len()) << 8;
            let (each, done) =
                (all.div_ceil(5 * crate::outer::sha_lanes::tree_blocks(self.wd)), Cell::new(0));
            h[0] = keyed_rows8_paced(
                &self.tree,
                at,
                self.wd,
                |k| row[k].get(),
                || {
                    let k = done.get();
                    done.set(all.min(k + each));
                    (k >> 8..done.get() >> 8).for_each(traffic)
                },
            );
            return;
        }
        let step = self.step(co.0, l, 0);
        let (q, rows) = (d.len() >> step.0, h.len() >> step.0);
        let mut t = [[[0; 8]; 2]; 7];
        t.iter_mut().zip(self.group(co.0, l, step.0, y)).for_each(|(t, x)| *t = x);
        layers_between(step, (src, q), (d, q), q, &t);
        let parts = d.chunks_exact(q).zip(h.chunks_exact_mut(rows));
        for (i, (d, h)) in parts.enumerate() {
            let next = next.get(i * q..(i + 1) * q).unwrap_or(&[]);
            self.lower((co, y + i * rows), (d, next), ahead, d, h)
        }
    }
    /// The nodes of coset co at height 'low', in the order of the tree, from the top nodes of its chunks.
    fn close(&self, co: usize, low: usize, up: &mut [Digest8], out: &mut [Digest8]) {
        self.climb(co, 0, (self.n2, low), up);
        // Each lane holds a run of the coset's nodes.
        let run = self.n - 3 - low;
        let node = |i: usize, w: usize| up[i % (1 << run)][w].to_array()[i >> run];
        for (b, out) in out.iter_mut().enumerate() {
            *out = from_fn(|w| K8::from_array(from_fn(|l| node(8 * b + l, w))))
        }
    }
    /// The nodes at height 'low' for cosets that go to memory between their two phases. The tasks share a few cosets.
    /// Step c of round r hashes chunk c of coset r - lag, and meanwhile runs the upper layers on share c of the strips
    /// for coset r. So it starts when round r - lag has ended, which filled the one coset and read the coset whose
    /// memory the other takes. A task holds the step that it runs and one that comes later, so the earliest open step
    /// never waits.
    fn through_memory(&self, strips: &[Unit], rate: usize, low: usize, first: &mut [Digest8]) {
        let (n2, nl, cosets, tasks) =
            (self.n2, self.n - 3 - self.n2, 1 << rate, rayon::current_num_threads());
        // The tasks hold two steps each at most, and lag - 1 rounds have room for all of them, so that a task seldom
        // waits.
        let lag = 1 + (2 * (tasks - 1)).div_ceil(1 << nl);
        let (len, places) = ((8 * self.per) << n2, (2 * lag).min(cosets));
        let memory: Buf<K8> = Buf::pooled((places * len) << nl);
        let start = Shared(memory.ptr());
        // SAFETY: place co % places lies inside memory, which outlives the tasks and is reached in no other way, and a
        // Cell<K8> is laid out as a K8. Only steps of round co write coset co, each the units of its own share, and
        // only steps of round co + lag read it. A step fences its stores before it counts itself as ended (Release),
        // and a step of round r starts after it has seen all steps of round r - lag ended (Acquire). So coset co is
        // whole before it is read, and coset co - 2 lag, which had its place, was read in round co - lag before round
        // co writes there. A chunk that is named before that is only fetched, which reads nothing. The only references
        // into the memory are to Cells, which may be written while they live.
        let coset = |co: usize| unsafe {
            core::slice::from_raw_parts(start.at((co % places * len) << nl) as *const Cell<K8>, len << nl)
        };
        let share = |step: usize| ((step % (1 << nl) * len / 8) >> nl) << nl;
        let mut tops: Buf<K8> = Buf::pooled((HW * cosets) << nl);
        let tops: &mut [Digest8] = tops.as_chunks_mut().0;
        let steps = Mutex::new((0..lag << nl).map(|_| None).chain(tops.iter_mut().map(Some)).enumerate());
        let ended: Vec<AtomicUsize> = (0..cosets + lag).map(|_| AtomicUsize::new(0)).collect();
        let failed = AtomicBool::new(false);
        (0..tasks).into_par_iter().with_max_len(1).for_each(|_| {
            // The ring holds the units that one position moves and a strip more.
            let ring =
                (((len / 8).div_ceil(1 << nl) << nl).div_ceil(1 << n2) + (1 << nl)).next_power_of_two();
            let mut own: Buf<K8> = Buf::pooled(64 + 8 * ring + len);
            let (units, rest) = cells(own.as_chunks_mut().0).split_at(64);
            let (ring, d) = rest.split_at(8 * ring);
            let _end = End(&failed);
            let take = || steps.lock().expect("no task panics").next();
            let (mut held, mut above, mut h) = (take(), self.above(0), vec![[K8::zero(); HW]; 1 << n2]);
            while let Some((step, top)) = held {
                held = arrived!(take(), step, lag << nl);
                let (round, c, then) = (step >> nl, step % (1 << nl), held.as_ref().map_or(0, |x| x.0));
                while round >= lag && ended[round - lag].load(Acquire) < 1 << nl {
                    assert!(!failed.load(Relaxed), "another task of the tree panicked");
                    std::thread::yield_now()
                }
                if above.co != round && round < cosets {
                    above = self.above(round)
                }
                let end = if c + 1 == 1 << nl { strips.len() } else { share(c + 1) };
                let mut ahead = (round < cosets).then(|| {
                    let (share, then) = (share(c)..end, share(then));
                    Upper {
                        above: &above,
                        strips,
                        made: share.start,
                        share,
                        then,
                        ring,
                        units,
                        moves: vec![],
                        mid: coset(round),
                    }
                });
                let chunk = |step: usize| &coset((step >> nl) - lag)[step % (1 << nl) * len..][..len];
                if let Some(top) = top {
                    let next = if then >> nl >= lag { chunk(then) } else { &[] };
                    self.lower(
                        ((round - lag, round - lag), c << n2),
                        (chunk(step), next),
                        &mut ahead,
                        d,
                        &mut h,
                    );
                    self.climb(round - lag, c << n2, (0, n2), &mut h);
                    *top = h[0]
                } else if let Some(up) = ahead {
                    self.all(up)
                }
                _mm_sfence();
                ended[round].fetch_add(1, Release);
            }
        });
        let each = tops.par_chunks_mut(1 << nl).zip(first.par_chunks_mut(1 << (self.n - 3 - low)));
        each.enumerate().for_each(|(co, (up, out))| self.close(co, low, up, out))
    }
    /// The parents of these children. A width that the compiler knows keeps the states in registers.
    #[inline(always)]
    fn node<const N: usize>(&self, height: usize, at: K8, pair: [&Digest8; 2]) -> Digest8 {
        assert!(self.tree.digest_words == N);
        keyed_placed8(&KeyedTree { digest_words: N, ..self.tree }, height, at, 2 * N, |k| pair[k / N][k % N])
    }
    /// Replaces the nodes h, the first of which is number j at height 'from', by their ancestors at height 'to'.
    fn climb(&self, co: usize, j: usize, (from, to): (usize, usize), h: &mut [Digest8]) {
        for height in from + 1..=to {
            for i in 0..h.len() >> (height - from) {
                let at = self.index(co, height, (j >> (height - from)) + i);
                let pair = [&h[2 * i], &h[2 * i + 1]];
                h[i] = match self.tree.digest_words {
                    OUTER_DIGEST => self.node::<OUTER_DIGEST>(height, at, pair),
                    _ => self.node::<LEVEL3_DIGEST>(height, at, pair),
                }
            }
        }
    }
}
/// Moves the message to f(X + omega(x)), for x a multiple of 2^n: coefficient z gains omega(x >> b) times coefficient z
/// + 2^b, for each clear bit b of z.
fn shift(tall: &mut [K8], n: usize, x: usize) {
    let width = tall.len() >> (n - 3);
    for b in 0..n - 3 {
        let t = K8::splat(omega(tables(), x >> b));
        for pair in tall.chunks_exact_mut(width << (b + 1)) {
            let (lo, hi) = pair.split_at_mut(width << b);
            lo.iter_mut().zip(hi).for_each(|(a, c)| *a = mul_add(*a, t, *c))
        }
    }
    for e in 0..3 {
        let t = omega(tables(), x >> (n - 3 + e));
        let t = K8::from_array(from_fn(|l| if l >> e & 1 == 0 { t } else { 0 }));
        let above = K8::from_array(from_fn(|l| (l | 1 << e) as u64));
        tall.iter_mut().for_each(|a| *a = mul_add(*a, t, K8(_mm512_permutexvar_epi64(above.0, a.0))))
    }
}

/// Cosets of up to 2^SHIFTED rows are encoded from a shifted message, which brings all their twiddles into GF(2^16).
/// Above that size too few cosets share one shift.
const SHIFTED: usize = 11;
/// The bytes of a chunk, which stays in the second-level cache while its layers run.
const CHUNK: usize = 256 << 10;

/// The tree of Tree::commit_how for this binary tree, up to its root.
pub(super) fn commit(
    n: usize,
    rate: usize,
    wd: usize,
    tree: KeyedTree,
    src: impl Fn(usize, usize) -> K8 + Sync,
) -> Tree {
    let (wp, per, depth, n3) = (wd + (wd & 1), wd.div_ceil(8), n + rate, n - 3);
    // The message in blocks of eight coefficients, which the openings read.
    let mut msg: Buf<K8> = Buf::pooled(wp << n3);
    msg.par_chunks_mut(wp).with_min_len(16).enumerate().for_each(|(b, o)| {
        for (c, o) in o.iter_mut().enumerate() {
            *o = if c < wd { src(c, b) } else { K8::zero() }
        }
    });
    let mut tall: Buf<K8> = Buf::pooled((8 * per) << n3);
    // Eight positions at a time, where a coset has them, are the transpose of eight blocks of a column.
    tall.par_chunks_mut((8 * per) << n3.min(3)).enumerate().for_each(|(b, o)| {
        for c in 0..8 * per {
            let block = |j: usize| if c < wd { msg[j * wp + c] } else { K8::zero() };
            if n3 >= 3 {
                bit_maps::transpose8(&from_fn(|l| block(l << (n3 - 3) | b)), o, 8 * per, c);
                continue;
            }
            for y in 0..1 << n3 {
                let word = |z: usize| block(z / 8).to_array()[z % 8];
                o[y * 8 * per + c] = K8::from_array(from_fn(|l| word(l << n3 | y)))
            }
        }
    });
    // A coset of up to four chunks stays in the cache whole. A larger one goes to memory between its two phases.
    let fit = (CHUNK / (per * size_of::<Unit>())).ilog2() as usize;
    let large = n3 > fit + 2;
    let n2 = if large { fit } else { n3.saturating_sub(3) };
    let (nl, low) = (n3 - n2, n2.max(n3.min(8)));
    let shifted = n <= SHIFTED && !large;
    let narrow = 16;
    let plan = Plan {
        basis: basis(),
        n,
        wd,
        per,
        n2,
        narrow,
        rows: (0..n)
            .map(|b| basis().rows(|l| if b < n3 { l << (n3 - b) } else { (l % (1 << (n - 1 - b))) << 1 }))
            .collect(),
        tree,
    };
    let units = per << n3;
    let mut shared: Buf<K8> = Buf::pooled(if shifted { 8 } else { 8 * units });
    let shared = shared.as_chunks_mut().0;
    if !shifted {
        shared.par_chunks_mut(1 << nl).enumerate().for_each(|(j, o)| plan.strip(&tall, j, o))
    }
    let shared: &[Unit] = shared;
    let mut first = vec![[K8::zero(); HW]; 1 << (depth - low - 3)];
    if large {
        plan.through_memory(shared, rate, low, &mut first)
    }
    let tasks = if large { 0 } else { rayon::current_num_threads().min(1 << rate) };
    // A job is a run of cosets. With a shift it has as many rows as GF(2^16) holds, and fewer near the end, so that the
    // threads finish together. The runs are powers of two that never grow, so each starts at a multiple of its length.
    let (mut left, mut next) = (&mut first[..], 0);
    let jobs = Mutex::new(core::iter::from_fn(|| {
        let cosets = left.len() >> (n3 - low);
        let share = (cosets / (2 * tasks)).max(4).min(cosets).checked_ilog2()? as usize;
        let run = if shifted { 1 << share.min(16 - n) } else { 1 };
        let (out, rest) = core::mem::take(&mut left).split_at_mut(run << (n3 - low));
        (left, next) = (rest, next + run);
        Some((next - run, out))
    }));
    (0..tasks).into_par_iter().with_max_len(1).for_each(|_| {
        let own = if shifted { units } else { 0 };
        let mut memory: Buf<K8> = Buf::pooled(8 * (units + 2 * own + 8));
        let (own_strips, rest) = memory.as_chunks_mut().0.split_at_mut(own);
        let (own_tall, rest) = rest.split_at_mut(own);
        let (room, mid) = cells(rest).split_at(64);
        let zero = [K8::zero(); HW];
        let (mut h, mut up) = (vec![zero; 1 << n2], vec![zero; 1 << nl]);
        let take = || jobs.lock().expect("no task panics").next();
        while let Some((from, out)) = take() {
            if shifted {
                let own_tall = own_tall.as_flattened_mut();
                own_tall.copy_from_slice(&tall);
                shift(own_tall, n, from << n);
                own_strips.chunks_exact_mut(1 << nl).enumerate().for_each(|(j, o)| plan.strip(own_tall, j, o))
            }
            for (i, out) in out.chunks_exact_mut(1 << (n3 - low)).enumerate() {
                let co = (if shifted { i } else { from }, from + i);
                let (above, strips) = (&plan.above(co.0), if shifted { &*own_strips } else { shared });
                plan.all(Upper {
                    above,
                    strips,
                    share: 0..units,
                    then: 0,
                    ring: &[],
                    units: room,
                    made: 0,
                    moves: vec![],
                    mid,
                });
                for (c, (chunk, up)) in mid.chunks_exact((8 * per) << n2).zip(&mut up).enumerate() {
                    plan.lower((co, c << n2), (chunk, &[]), &mut None, chunk, &mut h);
                    plan.climb(co.1, c << n2, (0, n2), &mut h);
                    *up = h[0]
                }
                plan.close(co.1, low, &mut up, out)
            }
        }
    });
    let mut tr = Tree {
        n,
        wd,
        wp,
        held: n,
        how: How::Keyed(tree),
        mid: msg,
        steps: vec![1; depth],
        low,
        top: vec![first],
        capb: 0,
    };
    tr.rise();
    tr
}
