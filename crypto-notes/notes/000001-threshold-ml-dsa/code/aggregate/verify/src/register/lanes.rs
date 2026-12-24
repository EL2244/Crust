//! The values of a key table's columns on one coset. Position y of coset k is the point x w^t, with x = g^k
//! and t the reversal of y's 13 bits. g and w are the generator and the root of the column's prime.
//!
//! A column's polynomial f has f(x w^t) = sum_j a_j w^(j t), where a_j = x^j sum_b f(2^13 b + j) x^(2^13 b).
//! So the kernel folds the blocks, twists them, and runs a transform of size 2^13. Columns go in strips of
//! 16. After four layers each run of 512 positions is a transform of its own, which the kernel finishes for
//! all columns while it is in cache.
use crate::keccak::Path;
use crate::register::KCOLS;
use crate::register::LO;
use crate::register::NP;
use crate::register::cols;
use crate::register::fq::LAZY;
use crate::register::fq::Md;
use crate::register::fq::P2;
use crate::register::fq::Q;
use crate::register::fq::SUB;
use crate::register::fq::SUB_LOG;
use crate::register::fq::brv;
use crate::register::pow_groups;
use crate::register::v32::Arr;
use crate::register::v32::V32;
use alloc::vec;
use alloc::vec::Vec;

/// Columns of a strip.
pub(crate) const SW: usize = 16;
/// Strips of the key columns.
pub(crate) const STRIPS: usize = 10;
/// Positions handed to the caller at once.
pub(crate) const BLK: usize = 512;

/// The columns of some rows of all slots, in strips. Column 4 c + h holds coefficient 64 h + l of row c of
/// slot i at position 64 i + l.
pub(crate) struct Msg {
    ln: usize,
    blocks: usize,
    /// Rows of a slot, and the prime below which their values lie.
    polys: usize,
    prime: u32,
    m: Vec<u32>,
}
impl Msg {
    /// Zero key rows for 2^ln slots.
    pub(crate) fn zero(ln: usize) -> Self {
        Self::of(ln, NP, Q)
    }
    fn of(ln: usize, polys: usize, prime: u32) -> Self {
        assert!(matches!(ln, 6 | 8 | 10 | 12));
        let blocks = (LO << ln).div_ceil(SUB);
        Self { ln, blocks, polys, prime, m: vec![0; (4 * polys).div_ceil(SW) * blocks * SUB * SW] }
    }
    /// Sets the rows of slot i. The bound of the fold needs each value below the prime.
    pub(crate) fn put(&mut self, i: usize, rows: &[u32]) {
        assert!(i < 1 << self.ln && rows.len() == self.polys * 256);
        assert!(rows.iter().all(|&v| v < self.prime), "rows hold canonical values");
        for (col, run) in rows.as_chunks::<LO>().0.iter().enumerate() {
            let at = (col / SW * self.blocks * SUB + i * LO) * SW + col % SW;
            for (l, &v) in run.iter().enumerate() {
                self.m[at + l * SW] = v;
            }
        }
    }
    /// From the key rows of all slots, one after the other.
    pub(crate) fn new(data: &[u32], ln: usize) -> Self {
        assert!(data.len() == (NP * 256) << ln);
        let mut msg = Self::zero(ln);
        for (i, rows) in data.as_chunks::<{ NP * 256 }>().0.iter().enumerate() {
            msg.put(i, rows);
        }
        msg
    }
}

/// The columns of a table, coset by coset.
pub(crate) trait Cosets: Sync {
    /// The working memory of one thread.
    type Work;
    fn work(&self) -> Self::Work;
    /// The table has 2^ln slots.
    fn ln(&self) -> usize;
    /// Values of a row of the tree.
    fn cols(&self) -> usize;
    /// The code in the domains of the tree.
    fn code(&self) -> u64;
    /// Hands the values of coset k to f, 512 positions at a time.
    fn coset(&self, k: usize, work: &mut Self::Work, f: &mut dyn FnMut(usize, &[u32]));
}
impl<const PR: usize, const CODE: u64> Cosets for Columns<PR, CODE> {
    type Work = Scratch2<PR>;
    fn work(&self) -> Scratch2<PR> {
        Scratch2::new(self.keys.ln)
    }
    fn ln(&self) -> usize {
        self.keys.ln
    }
    fn cols(&self) -> usize {
        width_of(self.keys.ln, PR)
    }
    fn code(&self) -> u64 {
        CODE
    }
    fn coset(&self, k: usize, work: &mut Scratch2<PR>, f: &mut dyn FnMut(usize, &[u32])) {
        blocks_of(self, k, work, f)
    }
}

/// A table of pairs with no key. Of the key columns it keeps the four zero ones that fill its first half.
pub(crate) struct Keyless(pub(crate) RingColumns);
impl Cosets for Keyless {
    type Work = (RingScratch, Vec<u32>);
    fn work(&self) -> Self::Work {
        (self.0.work(), vec![0; BLK * self.cols()])
    }
    fn ln(&self) -> usize {
        self.0.ln()
    }
    fn cols(&self) -> usize {
        self.0.cols() - KCOLS / 8 * 8
    }
    fn code(&self) -> u64 {
        2
    }
    fn coset(&self, k: usize, work: &mut Self::Work, f: &mut dyn FnMut(usize, &[u32])) {
        let (wide, width, out) = (self.0.cols(), self.cols(), &mut work.1);
        let second = (wide - KCOLS) / 2;
        self.0.coset(k, &mut work.0, &mut |s0, vals| {
            for (o, v) in out.chunks_exact_mut(width).zip(vals.chunks_exact(wide)) {
                o[..width - second].copy_from_slice(&v[..width - second]);
                o[width - second..].copy_from_slice(&v[wide - second..])
            }
            f(s0, out)
        })
    }
}

/// The memory and tables of one thread for one prime: buffers of the strips, a block of finished positions,
/// and the twists, twiddles and powers in Montgomery form.
pub(crate) struct Work {
    ln: usize,
    s: Vec<u32>,
    blk: Vec<u32>,
    t: Vec<u32>,
    tw: Vec<u32>,
    pw: Vec<u32>,
}
impl Work {
    fn of(ln: usize, md: Md, strips: usize, width: usize) -> Self {
        let (blocks, root) = ((LO << ln).div_ceil(SUB), md.root());
        let mut pw = vec![0u32; SUB];
        let mut v = 1u64;
        for p in pw.iter_mut() {
            *p = md.to_mont(v as u32);
            v = v * root as u64 % md.m as u64;
        }
        // Index h + j, with h the top bit, holds w^(j 2^12 / h).
        let tw = (0..SUB)
            .map(|i| i.checked_ilog2().map_or(0, |b| pw[(i - (1 << b)) << (SUB_LOG - 1 - b as usize)]));
        let tw = tw.collect();
        Self {
            ln,
            s: vec![0; strips * SUB * SW],
            blk: vec![0; BLK * width],
            t: vec![0; blocks * SUB],
            tw,
            pw,
        }
    }
}

/// Rows of a pair modulo one prime.
pub(crate) const PAIR_ROWS: usize = 32;
const fn pair_cols(pr: usize) -> usize {
    4 * pr
}
const fn pair_strips(pr: usize) -> usize {
    pair_cols(pr).div_ceil(SW)
}
/// Values of a row of the tree, with pr rows of the digest for each prime.
pub(crate) const fn width_of(ln: usize, pr: usize) -> usize {
    2 * (pair_cols(pr) + cols(ln) - KCOLS) + KCOLS
}
/// The keys' rows modulo q, and PR rows of the digest modulo each prime.
pub(crate) struct Columns<const PR: usize, const CODE: u64> {
    pub(crate) keys: Msg,
    pub(crate) pairs: [Msg; 2],
}
pub(crate) type RingColumns = Columns<PAIR_ROWS, 1>;
impl<const PR: usize, const CODE: u64> Columns<PR, CODE> {
    pub(crate) fn new(keys: Msg) -> Self {
        let pairs = [Q, P2].map(|m| Msg::of(keys.ln, PR, m));
        Self { keys, pairs }
    }
}
/// The memory of one thread for both primes. The first holds the block of whole rows.
pub(crate) struct Scratch2<const PR: usize>([Work; 2]);
pub(crate) type RingScratch = Scratch2<PAIR_ROWS>;
impl<const PR: usize> Scratch2<PR> {
    pub(crate) fn new(ln: usize) -> Self {
        Self([
            Work::of(ln, Md::of(Q), pair_strips(PR) + STRIPS, width_of(ln, PR)),
            Work::of(ln, Md::of(P2), pair_strips(PR), 0),
        ])
    }
}
/// The values of coset k, on the widest path that the processor has.
#[cfg_attr(feature = "vector", allow(unsafe_code))]
pub(crate) fn blocks_of<const PR: usize, const CODE: u64>(
    msg: &Columns<PR, CODE>,
    k: usize,
    work: &mut Scratch2<PR>,
    f: &mut dyn FnMut(usize, &[u32]),
) {
    let level = Path::current().level();
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    match level {
        // SAFETY: the level names features that the processor executes.
        3 => return unsafe { crate::register::lanes_x86::rows512(level, msg, k, work, f) },
        // SAFETY: as above.
        2 => return unsafe { crate::register::lanes_x86::rows256(level, msg, k, work, f) },
        _ => {}
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_feature = "neon",
        feature = "vector",
        target_endian = "little"
    ))]
    if level == 2 {
        use crate::register::lanes_arm::N;
        // SAFETY: NEON is part of the build's target.
        return rows_with::<N, N<P2>, 4, N, 1, PR, CODE>(msg, k, work, f);
    }
    let _ = level;
    rows_with::<Arr<8>, Arr<8, P2>, 2, Arr<8>, 1, PR, CODE>(msg, k, work, f)
}
/// The kernel of a coset: A and B work modulo q, and C modulo the second prime.
#[inline(always)]
pub(crate) fn rows_with<
    A: V32,
    C: V32,
    const NA: usize,
    B: V32,
    const NB: usize,
    const PR: usize,
    const CODE: u64,
>(
    msg: &Columns<PR, CODE>,
    k: usize,
    work: &mut Scratch2<PR>,
    f: &mut dyn FnMut(usize, &[u32]),
) {
    let (pair_cols, pair_strips) = (pair_cols(PR), pair_strips(PR));
    let (ln, [w0, w1]) = (msg.keys.ln, &mut work.0);
    let (width, np) = (width_of(ln, PR), cols(ln) - KCOLS);
    let (keys_at, half_at) = (pair_cols + np, pair_cols + np + KCOLS);
    assert!(NA * A::W == SW && A::W == C::W && NB * B::W >= KCOLS % SW && NB * B::W <= SW);
    // A last strip that the rows do not fill writes zeros over power columns, which are written after it.
    assert!(PR >= 1 && pair_strips * SW - pair_cols <= np);
    assert!(A::MD.m == Q && B::MD.m == Q && C::MD.m == P2 && w0.ln == ln && w1.ln == ln);
    let len = msg.keys.blocks * SUB * SW;
    assert!(
        w0.s.len() == (pair_strips + STRIPS) * SUB * SW
            && w1.s.len() == pair_strips * SUB * SW
            && w0.blk.len() == BLK * width
            && msg.keys.m.len() == STRIPS * len
            && (msg.pairs.iter()).all(|p| p.ln == ln && p.m.len() == pair_strips * len)
    );
    let x = [A::MD, C::MD].map(|md| md.pow(md.generator, k as u64));
    twist::<A>(x[0], msg.keys.blocks, &mut w0.t);
    twist::<C>(x[1], msg.keys.blocks, &mut w1.t);
    for g in 0..pair_strips {
        front::<A, NA>(&msg.pairs[0], g, w0, g);
        front::<C, NA>(&msg.pairs[1], g, w1, g)
    }
    for g in 0..STRIPS - 1 {
        front::<A, NA>(&msg.keys, g, w0, pair_strips + g)
    }
    front::<B, NB>(&msg.keys, STRIPS - 1, w0, pair_strips + STRIPS - 1);
    for m in 0..SUB / BLK {
        for g in 0..STRIPS - 1 {
            back_to::<A, NA>(&mut w0.s, pair_strips + g, &w0.tw, m, &mut w0.blk[keys_at + g * SW..], width)
        }
        let last = STRIPS - 1;
        back_to::<B, NB>(&mut w0.s, pair_strips + last, &w0.tw, m, &mut w0.blk[keys_at + last * SW..], width);
        for g in 0..pair_strips {
            back_to::<A, NA>(&mut w0.s, g, &w0.tw, m, &mut w0.blk[g * SW..], width);
            back_to::<C, NA>(&mut w1.s, g, &w1.tw, m, &mut w0.blk[half_at + g * SW..], width)
        }
        powers::<A>(x[0], ln, m, &w0.pw, &mut w0.blk, width, pair_cols);
        powers::<C>(x[1], ln, m, &w1.pw, &mut w0.blk, width, half_at + pair_cols);
        f(m * BLK, &w0.blk);
    }
}
/// `t[i]` = x^i R, for i below 2^13 blocks.
#[inline(always)]
fn twist<V: V32>(x: u32, blocks: usize, t: &mut [u32]) {
    let md = V::MD;
    let (xr, mut first, mut y) = (md.to_mont(x), [0u32; SW], md.r1);
    for f in first.iter_mut().take(V::W) {
        *f = y;
        y = md.canon(md.mont(y, xr));
    }
    let (step, mut v) = (V::splat(y), V::load(&first, 0));
    for j in (0..SUB).step_by(V::W) {
        v.store(t, j);
        v = v.mont_s(step).canon();
    }
    for b in 1..blocks {
        let cb = V::splat(md.to_mont(md.pow(x, (b * SUB) as u64)));
        for j in (0..SUB).step_by(V::W) {
            V::load(t, j).mont_s(cb).canon().store(t, b * SUB + j);
        }
    }
}
/// Folds and twists strip g of msg into a buffer, and runs layers 1 to 4.
#[inline(always)]
fn front<V: V32, const N: usize>(msg: &Msg, g: usize, work: &mut Work, into: usize) {
    let p = msg.blocks * SUB;
    let (s, m) = (&mut work.s[into * SUB * SW..][..SUB * SW], &msg.m[g * p * SW..][..p * SW]);
    for j in 0..SUB {
        let mut acc = [V::acc_zero(); N];
        for b in 0..msg.blocks {
            let (row, tj) = (&m[(b * SUB + j) * SW..][..SW], V::splat(work.t[b * SUB + j]));
            for (v, a) in acc.iter_mut().enumerate() {
                *a = V::acc_mac(*a, V::load(row, v * V::W), tj);
            }
        }
        let row = &mut s[j * SW..][..SW];
        for (v, a) in acc.into_iter().enumerate() {
            V::acc_redc(a).store(row, v * V::W);
        }
    }
    radix4::<V, N>(s, 1, &work.tw);
    radix4::<V, N>(s, 3, &work.tw);
}
/// Layers 5 to 13 on run m of strip g, with the least values written to out.
#[inline(always)]
fn back_to<V: V32, const N: usize>(
    strips: &mut [u32],
    g: usize,
    tw: &[u32],
    m: usize,
    out: &mut [u32],
    cols: usize,
) {
    let s = &mut strips[(g * SUB + m * BLK) * SW..][..BLK * SW];
    for layer in [5, 7, 9, 11] {
        radix4::<V, N>(s, layer, tw);
    }
    let sb = V::splat(V::MD.bound(SUB_LOG - 1 - LAZY) as u32);
    for (i, two) in s.as_chunks::<{ 2 * SW }>().0.iter().enumerate() {
        for v in 0..N {
            let (a, b) = (V::load(two, v * V::W), V::load(two, SW + v * V::W));
            let o = 2 * i * cols + v * V::W;
            a.add(b).lower().canon().store(out, o);
            a.add(sb).sub(b).lower().canon().store(out, o + cols);
        }
    }
}
/// Two layers of the transform at once, from this layer on.
#[inline(always)]
fn radix4<V: V32, const N: usize>(s: &mut [u32], layer: usize, tw: &[u32]) {
    let (h, low) = (SUB >> layer, layer == LAZY + 1);
    let h2 = h / 2;
    let bnd = if layer <= LAZY { V::MD.bound(layer - 1) } else { V::MD.bound(layer - 1 - LAZY) };
    assert!(layer % 2 == 1 && layer < SUB_LOG && s.len().is_multiple_of(2 * h * SW) && 4 * bnd <= 1 << 32);
    let (b1, b2) = (V::splat(bnd as u32), V::splat(2 * bnd as u32));
    for group in s.chunks_exact_mut(2 * h * SW) {
        let (upper, lower) = group.split_at_mut(h * SW);
        let ((q0, q1), (q2, q3)) = (upper.split_at_mut(h2 * SW), lower.split_at_mut(h2 * SW));
        let rows = (q0.as_chunks_mut::<SW>().0.iter_mut().zip(q1.as_chunks_mut::<SW>().0))
            .zip(q2.as_chunks_mut::<SW>().0.iter_mut().zip(q3.as_chunks_mut::<SW>().0));
        for (j, ((r0, r1), (r2, r3))) in rows.enumerate() {
            let (c0, c1, c2) = (V::splat(tw[h + j]), V::splat(tw[h + j + h2]), V::splat(tw[h2 + j]));
            for v in 0..N {
                let at = v * V::W;
                let (mut x0, mut x1, mut x2, mut x3) =
                    (V::load(r0, at), V::load(r1, at), V::load(r2, at), V::load(r3, at));
                if low {
                    (x0, x1, x2, x3) = (x0.lower(), x1.lower(), x2.lower(), x3.lower());
                }
                let (y0, y2) = (x0.add(x2), x0.add(b1).sub(x2).mont_s(c0));
                let (y1, y3) = (x1.add(x3), x1.add(b1).sub(x3).mont_s(c1));
                y0.add(y1).store(r0, at);
                y0.add(b2).sub(y1).mont_s(c2).store(r1, at);
                y2.add(y3).store(r2, at);
                y2.add(b2).sub(y3).mont_s(c2).store(r3, at);
            }
        }
    }
}

/// The power columns of run m, from column first on. Each product has two factors below twice the prime.
#[inline(always)]
fn powers<V: V32>(x: u32, ln: usize, m: usize, pw: &[u32], blk: &mut [u32], cols: usize, first: usize) {
    let lw = V::W.trailing_zeros() as usize;
    assert!(V::W <= SW && 1 << lw == V::W && pw.len() == SUB && blk.len() == BLK * cols);
    let mut u = [0u32; SW];
    for (i, ui) in u.iter_mut().enumerate().take(V::W) {
        *ui = pw[brv(i, lw) << (SUB_LOG - lw)];
    }
    let mut buf = [0u32; SW];
    let (u, one, r2) = (V::load(&u, 0), V::splat(1), V::splat(V::MD.r2));
    for s in (m * BLK) >> lw..((m + 1) * BLK) >> lw {
        let base = V::MD.mont(x, pw[brv(s, SUB_LOG - lw)]);
        let mut sq = u.mont_s(V::splat(base)).mont_s(r2);
        let (mut done, mut col) = (0, first);
        for (o, count) in pow_groups(ln) {
            while done < o {
                sq = sq.mont(sq);
                done += 1;
            }
            // sq holds P^(2^o) R, so v runs through the powers of P^(2^o).
            let mut v = sq.mont_s(one);
            for _ in 0..count {
                v.canon().store(&mut buf, 0);
                for (i, &bi) in buf.iter().enumerate().take(V::W) {
                    blk[(((s << lw) + i) - m * BLK) * cols + col] = bi;
                }
                v = v.mont(sq);
                col += 1;
            }
        }
    }
}
